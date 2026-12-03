/- # 真理値表で命題論理を証明するタクティクを作る

`P ∨ ¬ P` が成り立つかどうかは、`P` が真の場合と偽の場合を両方調べれば分かります。
この付録では、この手順をそのまま実行する `truth_table` タクティクを作ります。
変数が `n` 個なら候補は `2^n` 通りです。有効な反例が見つかればそこで止め、見つからなければすべての場合の証明を作ります。

扱うのは、文脈に `P Q : Prop` のように宣言した命題変数、`True`、`False`、`¬`、`∧`、`∨`、`→`、`↔` からなる式です。
量化子や等式、`let` で定義した命題は対象外です。`∀ P : Prop, …` の形なら、先に [`intro`](#{root}/Tactic/Intro.md) で変数を文脈に入れます。
-/
import Lean

open Lean Meta Elab Tactic

namespace TruthTableTutorial

/- ## 1. Lean の式から命題論理の式を取り出す

タクティクが受け取るゴールは、表面上の文字列ではなく [`Expr`](#{root}/Type/Expr.md) です。
これを扱いやすくするため、対象とする結合子に一つずつコンストラクタを割り当てます。
変数の同一性には表示名ではなく `FVarId` を使います。これなら同じ名前で表示される変数も区別できます。
-/

private inductive Formula where
  | atom (id : FVarId)
  | top
  | bot
  | neg (p : Formula)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | impl (p q : Formula)
  | iff (p q : Formula)

/-
`P → Q` は `Expr` では `forallE` です。束縛変数を本体が参照しないことを確かめてから、含意として読み取ります。
変数の場合は `P : Prop` であることを確認します。たとえば `n = 0` を独立な変数として扱うと、元の例については反例でない割り当てを出すおそれがあるので、ここでは拒否します。
-/

private partial def readFormula (e : Expr) : MetaM Formula := do
  let e := e.consumeMData
  match_expr e with
  | True => return .top
  | False => return .bot
  | Not p => return .neg (← readFormula p)
  | And p q => return .conj (← readFormula p) (← readFormula q)
  | Or p q => return .disj (← readFormula p) (← readFormula q)
  | Iff p q => return .iff (← readFormula p) (← readFormula q)
  | _ =>
    match e with
    | .forallE _ p q _ =>
      if !q.hasLooseBVars then
        return .impl (← readFormula p) (← readFormula q)
      else
        throwError "truth_table: 量化子や依存する含意は対象外です: {e}"
    | .fvar id =>
      if !(← id.getDecl).isLet && (← inferType e).isProp then
        return .atom id
      else
        throwError "truth_table: 独立な命題変数ではありません: {e}"
    | _ => throwError "truth_table: 対象外の式です: {e}"

/- ## 2. 真理値の割り当てを全探索する

割り当ては `(変数, 真理値)` のリストです。結合子の意味は `Bool` の演算で書けます。
同じ変数の出現はまとめておきます。たとえば `P ∨ ¬ P` の変数は一つですから、調べるのは二通りです。
-/

private abbrev Assignment := List (FVarId × Bool)

private def Formula.atoms : Formula → List FVarId
  | .atom id => [id]
  | .top | .bot => []
  | .neg p => p.atoms
  | .conj p q | .disj p q | .impl p q | .iff p q => p.atoms ++ q.atoms

private def Formula.eval (row : Assignment) : Formula → Bool
  | .atom id => (row.lookup id).getD false
  | .top => true
  | .bot => false
  | .neg p => !p.eval row
  | .conj p q => p.eval row && q.eval row
  | .disj p q => p.eval row || q.eval row
  | .impl p q => !p.eval row || q.eval row
  | .iff p q => p.eval row == q.eval row

/-
変数のリストを先頭から消費し、偽と真を順に試します。葉まで降りたら、仮定がすべて真でゴールが偽の場合だけ反例です。
たとえば仮定に `h : P` があるなら、`P` が偽の行は反例ではありません。
各変数の値を設定してから葉の式を評価するため、`eval` 内の既定値を使うことはありません。
-/

private def counterexample (premises : List Formula) (goal : Formula) :
    List FVarId → Assignment → Option Assignment
  | [], row =>
    if premises.all (·.eval row) && !goal.eval row then some row.reverse
    else none
  | id :: ids, row =>
    match counterexample premises goal ids ((id, false) :: row) with
    | some bad => some bad
    | none => counterexample premises goal ids ((id, true) :: row)

/- ## 3. 探索結果を Lean の証明につなぐ

`Bool` を計算しただけでは、Lean の証明にはなりません。反例がなければ、変数ごとに
[`by_cases`](#{root}/Tactic/ByCases.md) に相当する `MVarId.byCases` を呼びます。
葉には各変数について `P` または `¬ P` という仮定がそろっているので、
[`simp_all`](#{root}/Tactic/SimpAll.md) でゴールと仮定を単純化します。

古典論理を使うのは、この場合分けのところです。たとえば `P ∨ ¬ P` のような、直観主義論理では一般に証明できない命題も扱えます。
-/

private def proveRows (goal : MVarId) : List FVarId → TacticM Unit
  | [] => do
    let saved ← getGoals
    setGoals [goal]
    evalTactic (← `(tactic| simp_all))
    unless (← getUnsolvedGoals).isEmpty do
      throwError "truth_table: 真理値表の行を simp_all で閉じられませんでした"
    setGoals saved
  | id :: ids => do
    let (yes, no) ← goal.byCases (.fvar id)
    proveRows yes.mvarId ids
    proveRows no.mvarId ids

/-
最後に `elab` でタクティクとして登録します。`withMainContext` によりゴールのローカル文脈を参照できます。
`getType` でゴールを、`getLCtx` で文脈を取り出します。文脈のうち命題を型に持つ宣言は、真理値表で満たすべき仮定です。
-/

elab "truth_table" : tactic => withMainContext do
  let goal ← getMainGoal
  let conclusion ← readFormula (← instantiateMVars (← goal.getType))
  let mut premises := []
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (← isProp decl.type) then
      premises := premises ++ [← readFormula (← instantiateMVars decl.type)]
  let ids := (conclusion.atoms ++ premises.flatMap Formula.atoms).eraseDups
  match counterexample premises conclusion ids [] with
  | some row =>
    let entries ← row.mapM fun (id, value) => do
      let atom ← ppExpr (.fvar id)
      return m!"{atom} = {value}"
    let values := if entries.isEmpty then m!"（命題変数なし）"
      else MessageData.joinSep entries (m!", ")
    logInfo m!"反例: {values}"
    evalTactic (← `(tactic| sorry))
  | none =>
    let saved ← getGoals
    proveRows goal ids
    setGoals saved.tail

/- ## 4. 使ってみる

排中律と、文脈に仮定がある場合を試します。成功例に `sorry` は入りません。
-/

example (P : Prop) : P ∨ ¬ P := by
  truth_table

example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  truth_table

example (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  truth_table

/-
逆に、`P ∨ Q → P ∧ Q` は `P` が偽で `Q` が真のときに偽です。
この場合は反例を一つ表示し、教材用に [`sorry`](#{root}/Tactic/Sorry.md) でゴールを閉じます。
これは証明に成功したのではありません。普段使いのタクティクにするなら、反例を報告する分岐を `throwError` に置き換えると、誤って証明済みとして使うのを防げます。
-/

/--
info: 反例: P = false, Q = true
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (P Q : Prop) : P ∨ Q → P ∧ Q := by
  truth_table

/-
発展課題として、`Bool` の値に `未割り当て` を加え、式の値が途中で決まったときには下の枝を省略する探索を書いてみてください。
比較対象として、実用的な命題論理用タクティク [`tauto`](#{root}/Tactic/Tauto.md) もあります。
-/

end TruthTableTutorial
