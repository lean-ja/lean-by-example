/- # HashSet

`Std.HashSet` は、「重複のない集まり」を表すデータ構造です。
`{ .. }` という記法で具体的に `HashSet` の項を定義することができます。-/
import Lean

open Std

/-- info: Std.HashSet.ofList [1, 2, 3] -/
#guard_msgs in --#
#eval ({1, 2, 3, 1, 1} : HashSet Nat)

/-
> [!NOTE]
>
> `HashSet` は `{ a₁, a₂, ... }` という構文で定義することができるのですが、この記法は `HashSet` 専用のものではなくて型クラスで定義されているものなので、期待されている型が `HashSet` だとわかっていなければ人間にとっても Lean にとっても解釈に紛れが発生します。そのため、`HashSet` を `#eval` したときは `HashSet.ofList` を使った表記が選ばれます。

`insert` 関数で要素を挿入することができますが、同じ要素を複数回挿入しても１つしか保持されません。
-/

/-- info: Std.HashSet.ofList [1] -/
#guard_msgs in --#
#eval show (HashSet Nat) from Id.run do
  -- 空の `HashSet` を作成
  let mut s : HashSet Nat := {}
  -- `1` を２回挿入
  s := s.insert 1
  s := s.insert 1
  s

/- ## HashSet 同士の比較

2 つの `s t : HashSet` があるとき、「`s` と `t` のすべての構成要素が等しい」というのは、`s = t` ではなくて `s ~m t` または `HashSet.Equiv s t` で表現されます。

`s = t` は「内部実装まで含めて完全に等しい」という意味になってしまうことに注意してください。
-/

open HashSet

example : (HashSet.ofList [1, 2]) ~m (HashSet.ofList [2, 1]) := by
  refine Equiv.of_forall_mem_iff ?_
  grind

/- ## 特長

基本的なコレクション型である [`List`](#{root}/Type/List.md) と比較すると、`HashSet` には「要素が存在するか判定するのが高速」という特徴があります。
(要素の挿入や削除も高速ですが、ここでは存在判定に着目します。)

`List` では要素を順にたどって調べる必要があるのでサイズに対して線形時間かかってしまう一方で、`HashSet` は（良いハッシュ関数が与えられているという条件下で、平均的に）定数時間で判定することができます。実際に実験して `List` より高速であることを確かめたのが次のコードです。

{{#include ./HashSet/Contain.md}}
-/

/- ## 舞台裏

なぜ `HashSet` では要素が存在するかの判定が高速なのでしょうか？また `HashSet α` を構築するには `Hashable α` のインスタンス（つまり `α` 上のハッシュ関数）が必要ですが、なぜ必要なのでしょうか？こういった疑問に答えるには、`HashSet` の内部実装を知る必要があります。

実際の Lean 標準ライブラリにおける実装を紹介することはかないませんが、ここでは [`Array`](#{root}/Type/Array.md) を使った **チェイン法(chaining)** と呼ばれる方法による実装コードを紹介します。[^chaining]（これは例示のためのトイ実装ですが、それほど本質は損なわれていません）

{{#include ./HashSet/Chaining.md}}
-/

/- ## 使用例 -/

/- ### 足して 0 になるペアがあるか判定する

整数からなるリスト `l : List Int` が与えられたとします。このとき、`l` の中に足して 0 になるペアが存在するかどうかを判定する問題を考えます。

この問題は `HashSet` を使うと次のように `O(|l|)` 時間で解くことができます。要素が存在するかどうかを判定するのが高速という特徴が生かされていることに注目してください。もし `List` を使っていたら、要素が存在するかどうかの判定に `Ω(|l|)` 時間かかってしまうので、全体で `Ω(|l|²)` 時間かかってしまいます。
-/

def findSumZeroPair (l : List Int) : Bool := Id.run do
  -- 今までに見た要素を保持するための HashSet
  let mut seen : HashSet Int := {}

  for x in l do
    -- x の補数を既に見つけていたら true を返す
    if seen.contains (-x) then
      return true

    -- そうでなければ、単に x を HashSet に追加して次へ
    seen := seen.insert x

  return false

/- ### 文字列の部分文字列を重複を除いて全列挙する

文字列 `s := c₀c₁..cₙ` に対して、`s` に含まれる連続する文字列 `cₖcₖ₊₁..cₗ` を「`s` の部分文字列」といいます。
-/

/-- 部分文字列を取得する -/
def String.substr (s : String) (i j : Nat) : String :=
  (s.drop i)
    |>.take (j - i)
    |>.copy

#guard String.substr "abcde" 1 4 = "bcd"
#guard String.substr "あいうえお" 1 4 = "いうえ"

/-
与えられた `s : String` に対して、`s` のすべての部分文字列を求める関数を考えます。このとき、部分文字列をどう数えるかの流儀が少なくとも２通り考えられます。

* `s` から切り出す位置が異なっていても、文字列として同じならば部分文字列としても同じ
* `s` から切り出す位置が異なっていれば、部分文字列として異なる

前者の解釈を採用して、部分文字列を全列挙する関数の定義を与えましょう。
-/

/-- ある文字列の部分文字列を重複を除いて全列挙する -/
def allSubstrings (s : String) : HashSet String := Id.run do
  let mut result : HashSet String := {}
  for j in [1 : s.length + 1] do
    for i in [0 : j] do
      let sub := s.substr i j
      result := result.insert sub
  return result.insert ""

#guard (allSubstrings "aaa").toList = ["", "aaa", "a", "aa"]

#guard (allSubstrings "abc").toList = ["", "abc", "bc", "c", "a", "ab", "b"]

/-
[^chaining]: チェイン法によるハッシュテーブルの実装については、詳しくは Pat Morin著・堀江、陣内、田中訳「みんなのデータ構造」（ラムダノート）を参考にしてください。
-/
