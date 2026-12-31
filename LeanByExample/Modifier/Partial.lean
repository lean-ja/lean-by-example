/- # partial

`partial` は、Lean による再帰関数の停止性チェックを「停止性を証明することなく」抑制するための修飾子です。おそらく部分関数(partial function)に名前の由来があります。部分関数とは、ある入力に対しては停止しないような関数のことです。

Lean では再帰関数も再帰的でない関数と同様に定義できますが、扱いは異なります。再帰的な関数 `f` を定義すると、Lean は `f` がすべての入力に対して必ず有限回の再帰で停止することを証明しようとします。自動的な証明が失敗すると、エラーになってしまいます。[^termination]
-/

-- 停止しない再帰関数なのでエラーになる
#guard_msgs (drop error) in --#
def Error.explode (n : Nat) : Nat :=
  1 + explode n

--#--
/-- info: 'Error.explode' depends on axioms: [sorryAx] -/
#guard_msgs in --#
#print axioms Error.explode
--#--

/-
`partial` を付けると、停止性証明をスキップして定義を通すことができます。
-/

-- 停止しない再帰関数だが、定義は通っている
partial def Partial.explode (n : Nat) : Nat :=
  1 + explode n

/-
ただし `partial` を使用すると、代償としてその関数について何かを証明することはできなくなります。
-/

/-- partial が付けられていない再帰関数 -/
def Total.sum (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => (n + 1) + sum n

example : Total.sum 4 = 10 := by rfl

/-- partial が付けられている再帰関数 -/
partial def Partial.sum (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => (n + 1) + sum n

set_option warn.sorry false in --#
example : Partial.sum 4 = 10 := by
  -- 証明ができなくなっている
  fail_if_success rfl
  sorry

/- ## partial はいつ使えるのか

どんな再帰関数 `f : A → B` でも `partial` を使えば定義を通せるようになるわけではありません。
関数型 `A → B` が空でないことがそもそも保証されていない場合、`f : A → B` の存在を認めただけで矛盾が起きるので `partial` は使えません。
-/

variable {α : Type} in

/--
error: failed to compile 'partial' definition `findSome`, could not prove that the type
  {α : Type} → (Nat → Option α) → Nat → α
is nonempty.
-/
#guard_msgs (substring := true) in --#
partial def findSome (as : Nat → Option α) (start : Nat) : α :=
  match as start with
  | some x => x
  | none => findSome as (start + 1)

/-
## unsafe との比較

[`unsafe`](./Unsafe.md) を使っても停止性証明をスキップできます。しかし `unsafe` を使用した場合は健全性 [^soundness] を守るルールを好き放題破れるので、矛盾が導かれる可能性があります。
-/

/-- 矛盾をはらんだ再帰等式を持つ再帰関数 -/
unsafe def Unsafe.explode (n : Nat) : Nat :=
  1 + explode n

open Unsafe in

/-- 矛盾 -/
unsafe example : False := by
  have h : explode = fun n => 1 + explode n := rfl
  have : ∃ m : Nat, m = 1 + m :=
    ⟨explode 0, congrFun h 0⟩
  grind

/-
一方で `partial` を使ったからといって健全性は破れず、矛盾は証明できないままです。
`partial` を使っても定義が認められるだけで再帰等式は認められないことが関係しています。
-/

open Partial in
set_option warn.sorry false in --#

example (n : Nat) : explode n = 1 + explode n := by
  -- 証明できない
  fail_if_success rfl
  fail_if_success solve
  | cbv
  fail_if_success grind

  -- そもそも定義に展開できない
  fail_if_success unfold explode

  sorry



/- ## 舞台裏

なお、`partial` とマークされた定義を元に新たに関数を定義するとき、再度 `partial` とマークする必要はありません。 -/

/-- 階乗っぽいが停止しない関数 -/
partial def forever (x : Int) : Int :=
  if x = 0 then 1
  else x * forever (x - 1)

-- more 関数も停止しないが、partial は不要である
def more := @forever

/- これは意外に思えます。`partial` とマークされた関数は停止性が保証されていないので、それを使用した関数も停止性を保証できなくなるはずだからです。なぜこうなるのかというと、`partial` はそもそも「停止性が保証されていない」ことを表すものではなく、[`opaque`](#{root}/Declarative/Opaque.md) コマンドと同様に「名前が定義に展開できない」ことを表すものだからです。-/

-- 実際に #print してみると、`opaque` と表示される
/-- info: opaque forever : Int → Int -/
#guard_msgs in --#
#print forever

/-- 正しい階乗関数 -/
def factorial (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | x + 1 => (x + 1) * factorial x

-- 正しい階乗関数と比較してみると、
-- 正しい方は `opaque` ではなく、中身が表示されることがわかる
/--
info: def factorial : Nat → Nat :=
fun x => Nat.brecOn x factorial._f
-/
#guard_msgs in --#
#print factorial

/-
ある関数・定数が `partial` な関数に依存しているかチェックしたい場合は、`#print opaques` コマンドを使用することでできます。

{{#include ./Partial/PrintOpaques.md}}
-/

/- ## 例外的な挙動

再帰的でない関数を `partial` とマークしても何も起こりません。-/

partial def square (x : Int) := x * x

-- 簡約が実行される
/-- info: Int.ofNat 1024 -/
#guard_msgs in --#
#reduce square 32

/-
[^termination]: そもそもなぜ停止性を証明しようとするのかについては[停止性を気にするのはなぜか？](#{root}/Modifier/DecreasingBy.md#termination)を参照のこと。
[^soundness]: 健全性とは、矛盾を証明できないという論理体系の性質を指します。
-/
