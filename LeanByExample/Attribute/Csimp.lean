/- # csimp

`[csimp]` 属性は、コンパイラに単純化を指示します。

`A = B` という形の定理に付与することでコンパイラに `A` の計算を `B` の計算に置き換えさせることができます。非効率な関数を効率的な実装に置き換えるために使用されます。
-/
import LeanByExample.Lib.InSecond --#

/-- フィボナッチ数列の非効率な実装 -/
def fibonacci (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | n + 2 => fibonacci n + fibonacci (n + 1)

-- １秒以上かかる
--#--
/--
error: It took more than one second for the command to run.
-/
#guard_msgs (error) in
  #in_second #eval fibonacci 35
--#--
#eval fibonacci 35

/-- フィボナッチ数列のより高速な実装 -/
def fib (n : Nat) : Nat :=
  (loop n).1
where
  -- ヘルパー関数
  loop : Nat → Nat × Nat
    | 0 => (0, 1)
    | n + 1 =>
      let p := loop n
      (p.2, p.1 + p.2)

/-- `fib` は `fibonacci` と同じ漸化式を満たす -/
theorem fib_add (n : Nat) : fib (n + 2) = fib n + fib (n + 1) := by rfl

/-- `fibonacci` と `fib` は同じ結果を返す。
`[csimp]` 属性を与えることで、`fibonacci` の計算を `fib` の計算に置き換えることができる。-/
@[csimp]
theorem fib_eq_fibonacci : fibonacci = fib := by
  ext n
  fun_induction fibonacci n
  case case1 => rfl
  case case2 => rfl
  case case3 n ih1 ih2 =>
    rw [fib_add]
    simp [ih1, ih2]

-- 同じ入力で置き換え前と実行時間を比較する
#time #eval fibonacci 35

/- ## 注意: `[csimp]` 属性による公理の隠蔽

`[csimp]` 属性が付与された定理の証明にどんな公理を使用しているかを、[`#print axioms`](#{root}/Diagnostic/Print.md#PrintAxioms) コマンドで追跡することはできません。
-/

def one := 1
def two := 2

/-- 何かの公理 -/
axiom my_axiom : False

@[csimp]
theorem one_eq_two : one = two := by
  exact my_axiom.elim

-- native_decide を使うのに必要
set_option trustEvalAsAxioms true in

theorem false_theorem : 1 = 2 := by
  rw [show 1 = one from rfl]
  native_decide

-- `my_axiom` に依存しているはずだが、`native_decide` により導入された別の公理の陰に隠れて見えなくなっている
/-- info: 'false_theorem' depends on axioms: [false_theorem._native.native_decide.ax_1_1] -/
#guard_msgs in --#
#print axioms false_theorem
