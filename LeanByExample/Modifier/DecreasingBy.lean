/- # decreasing_by

`decreasing_by` は、再帰関数などの停止性（計算が無限に続くことがなく、値が一意に決まること）を示し、Lean に定義を受け入れさせるために使われます。

## 使用例

たとえば、以下の関数はそのままでは Lean が停止性を示せないためエラーになってしまいます。
-/
namespace Hidden --#
-- エラーになってしまう
/--
error: fail to show termination
-/
#guard_msgs (substring := true) in --#
def Nat.toListNat (n : Nat) : List Nat :=
  if n == 0 then
    []
  else
    Nat.toListNat (n / 10) ++ [(n % 10)]

end Hidden --#
/- `decreasing_by` に続けて停止することの証明を与えれば Lean に受け入れられるようになります。再帰のたびに(無限には減少できない)引数が真に減少することを示せば十分です。 -/

def Nat.toListNat (n : Nat) : List Nat :=
  if n == 0 then
    []
  else
    Nat.toListNat (n / 10) ++ [(n % 10)]
decreasing_by
  -- `n ≠ 0 → n / 10 < n` を示す
  guard_target =ₛ n / 10 < n

  grind

-- 動作テスト
#guard Nat.toListNat 1234 = [1, 2, 3, 4]

/- あるいは、`decreasing_by` を使用しなくても、関数内で `have` などを使って停止性を証明しておいても良いです。 -/
namespace Have --#

def Nat.toListNat (n : Nat) : List Nat :=
  if h : n == 0 then
    []
  else
    have : n / 10 < n := by
      grind
    Nat.toListNat (n / 10) ++ [(n % 10)]

end Have --#
/- ## なぜ再帰の停止性を示すのか？ { #PartialNotAllowed }

通常の再帰関数の定義では、Lean は停止性を確認します。これは、Lean の論理体系の健全性を保つためです。[^recursive]

ただし、停止する保証のない再帰関数も定義できます。[`partial`](#{root}/Modifier/Partial.md) を使うと、関数の型が空でない場合に、定義の本体を証明から展開できない形で実行用の実装を与えられます。[`partial_fixpoint`](#{root}/Modifier/PartialFixpoint.md) を使える場合は、停止性を示さなくても、定義の等式を証明で使えます。

[カリー・ハワード同型対応](#{root}/Type/Prop.md#CH)によれば「帰納法は再帰」なので、停止しない再帰を証明で無制限に使えると、「終了しない帰納法」で任意の命題を証明できてしまいます。
-/

set_option linter.defProp false in --#
-- unsafe を使うと終わらない帰納法が使えるので、何でも証明できる
unsafe def loop_thm (P : Prop) : P :=
  loop_thm P

unsafe example : False := loop_thm False

/-
命題の証明を返す関数でなくても、停止しない再帰を無制限に許し、その結果を安全な証明で使えると矛盾を導けます。例として、以下の「`Option` 値の点列から `some` であるようなものを探す関数」を考えてみましょう。この関数は引数の点列の `f` がいつか `some` になる保証がないので、無限に計算が終わらない可能性があります。
-/
variable {α : Type}

/-- 点列 `f : Nat → Option α` が `some` を返すような最初の `f n` を返す -/
unsafe def search (f : Nat → Option α) (start : Nat) : α :=
  match f start with
  | .some x => x
  | .none => search f (start + 1)

/- ここで問題なのは、この関数 `search` を使うと任意の型の項が構成できてしまうということです。-/

-- `α` は任意なので、どんな型の項でも作れることになる
unsafe def anything : α := search (fun _ => none) 0

/- もしこの `anything` を安全な証明から使えたなら、`Empty` の項から `False` を示せてしまいます。実際には `anything` は `unsafe` なので、安全な証明からは参照できません。 -/

unsafe example : False := by
  have _ : Empty := anything
  contradiction

/-
[^recursive]: ここで紹介している例は Joachim Breitner さんによる [Recursive definitions in Lean](https://lean-lang.org/blog/2024-1-11-recursive-definitions-in-lean/) というブログ記事から引用しています。
-/
