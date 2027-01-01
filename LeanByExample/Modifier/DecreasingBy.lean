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

/- あるいは、`decreasing_by` を使用しなくても、関数内で `have` などを使って停止性を証明しておいても良いです。

`decreasing_by` の中で示した補題は、その停止性証明の中でしか使えません。再帰呼び出しの直前で `have` を使って補題を示しておけば、その後の関数本体でも利用でき、停止性の自動証明にも利用されます。また、どの再帰呼び出しのために補題を示しているのかがわかりやすくなります。 -/
namespace Have --#

def Nat.toListNat (n : Nat) : List Nat :=
  if h : n == 0 then
    []
  else
    have : n / 10 < n := by
      grind
    Nat.toListNat (n / 10) ++ [(n % 10)]

end Have --#
/- ## 停止性を気にするのはなぜか？ { #termination }

そもそもなぜ Lean では関数の停止性を示す必要があるのでしょうか？それは、Lean の論理体系の健全性を保つためです。

[カリー・ハワード同型対応](#{root}/Type/Prop.md#CH)によれば矛盾は空の型 `Empty` に対応します。
無制限にすべての再帰を許すと、`Empty` の項を作れてしまい、矛盾が導かれます。
Lean がある種の停止しない再帰関数の定義を受け入れないのは、この手の矛盾を避けるためです。
-/

-- unsafe を使うと無制限に再帰が使えて、何でも証明できる
unsafe def loop : Empty := loop

unsafe example : False := by
  let _e : Empty := loop
  grind

/-
ただし、「無制限に全ての再帰を受け入れると矛盾する」のであって、「停止しない再帰関数はすべて矛盾を導く」のではありません。
これについて詳しくは [`partial`](./Partial.md) や [`partial_fixpoint`](./PartialFixpoint.md) のページを参照してください。
-/
