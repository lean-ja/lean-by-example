/- # partial

`partial` は、Lean による再帰関数の停止性チェックを「停止性を証明することなく」抑制するための修飾子です。おそらく部分関数(partial function)に名前の由来があります。部分関数とは、ある入力に対しては停止しないような関数のことです。

Lean では再帰関数も再帰的でない関数と同様に定義できますが、扱いは異なります。再帰的な関数 `f` を定義すると、Lean は `f` がすべての入力に対して必ず有限回の再帰で停止することを証明しようとします。自動的な証明が失敗すると、エラーになってしまいます。（そもそもなぜ停止性を証明しようとするのかについては[停止性を気にするのはなぜか？](#{root}/Modifier/DecreasingBy.md#termination)を参照のこと。）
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
`partial` を付けると、その関数の性質を証明の中で使えなくなることと引き換えに、停止性証明をスキップすることができます。
-/

-- 停止しない再帰関数だが、定義は通っている
partial def explode (n : Nat) : Nat :=
  1 + explode n

-- 名前を定義に展開できないので、証明で使えない
/-- info: explode -/
#guard_msgs in --#
#reduce explode

/-
[`unsafe`](./Unsafe.md) を使っても停止性証明をスキップできますが、`unsafe` を使用した場合は健全性を守るルールを好き放題破れるので、矛盾が導かれる可能性があります。一方で `partial` を使ったからといって健全性は破れず、矛盾は証明できないままです。
-/


/- ## partial が使えないケース

どんな再帰関数 `f : A → B` でも `partial` を使えば定義を通せるようになるわけではありません。
関数型 `A → B` が空でないことがそもそも保証されていない場合、`f : A → B` の存在を認めただけで矛盾が起きるので `partial` は使えません。
逆に言うと、`partial` を使用しても `False` を示すことはできません。

`False` を導いてしまいかねない定義を通すには、[`unsafe`](./Unsafe.md) を使用すると良いでしょう。
-/

variable {α : Type} in

-- エラーになってしまう
--#--
/--
error: failed to compile 'partial' definition `findSome`, could not prove that the type
  {α : Type} → (Nat → Option α) → Nat → α
is nonempty.

This process uses multiple strategies:
- It looks for a parameter that matches the return type.
- It tries synthesizing 'Inhabited' and 'Nonempty' instances for the return type, while making every parameter into a local 'Inhabited' instance.
- It tries unfolding the return type.

If the return type is defined using the 'structure' or 'inductive' command, you can try adding a 'deriving Nonempty' clause to it.
-/
#guard_msgs (error) in
--#--
partial def findSome (as : Nat → Option α) (start : Nat) : α :=
  match as start with
  | some x => x
  | none => findSome as (start + 1)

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
