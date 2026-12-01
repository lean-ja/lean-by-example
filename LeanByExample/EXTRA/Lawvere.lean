/- # Lawvere の不動点定理

`r ∘ s = id` を満たす `(r, s)` があるとき不動点コンビネータが作れるという定理が証明できます。
これを Lawvere の不動点定理と呼びます。

> **定理**: Lawvere の不動点定理
>
> 型 `A, X : Type` に対して関数 `r : A → (A → X)` と `s : (A → X) → A` が存在し、`r ∘ s = id` を満たすとする。
> このとき任意の関数 `f : X → X` は不動点を持つ。
-/
import LeanByExample.EXTRA.Cantor --#
section --#

variable {A X : Type}
variable (r : A → (A → X)) (s : (A → X) → A)

/-- 不動点コンビネータ。
任意の関数 f : X → X に対してその不動点を返す -/
def fixPoint : (X → X) → X := fun f =>
  -- 対角評価関数
  let Δ : A → X := fun a => r a a
  Δ (s (f ∘ Δ))

theorem fixPoint_spec (h : r ∘ s = id) (f : X → X) :
    (fixPoint r s) f = f (fixPoint r s f) := by
  let Y := fixPoint r s
  let Δ : A → X := fun a => r a a

  have : Y f = f (Y f) := calc
    _ = Δ (s (f ∘ Δ)) := by rfl -- Y の定義から
    _ = r (s (f ∘ Δ)) (s (f ∘ Δ)) := by rfl -- Δ の定義から
    _ = (r ∘ s) (f ∘ Δ) (s (f ∘ Δ)) := by rfl
    _ = (f ∘ Δ) (s (f ∘ Δ)) := by rw [h]; simp -- 仮定から
    _ = f (Y f) := by rfl -- Y の定義から
  assumption

/-- Lawvere の不動点定理 -/
theorem lawvere_fixpoint (h : r ∘ s = id) :
    ∀ f : X → X, ∃ u : X, f u = u := by
  -- 関数 f が与えられたとする。
  intro (f : X → X)

  exists fixPoint r s f
  rw [← fixPoint_spec r s h f]

end --#
/- ## アイデア

こんな定理、どうすれば思いつくのでしょうか？

実は Cantor の定理の証明にヒントがあります。
Cantor の定理の証明では `{x | x ∉ f x}` という部分集合を考えますが、これは一般化することができます。
つまり `x ∉ f x` ではなくて、任意の `δ : Prop → Prop` に対して `δ (x ∈ f x)` を考えても途中までの議論が問題なくできるのです。
ここから、任意の `δ : Prop → Prop` が不動点を持つという（誤った）結論を導くことができます。
もちろん否定は不動点を持ちませんので、そこから矛盾が出るのです。
-/

open Function

/-- カントールの定理の全射版 -/
recall cantor_surjective (f : X → Set X) : ¬ Surjective f := by
  -- 仮に全射 `f : X → Set X` が存在したとする
  intro surjf

  have hfp : ∀ δ : Prop → Prop, ∃ P, (δ P) ↔ P := by
    -- 任意に δ : Prop → Prop が与えられたとする
    intro (δ : Prop → Prop)

    -- δ を使って部分集合 T を以下のように構成する
    let T : Set X := {x | δ (x ∈ f x)}

    -- `f` は全射だと仮定したので、`T` は `f` の像にあるはず
    -- そこで `f t = T` となる `t : X` を取る
    obtain ⟨t, ht⟩ := surjf T

    -- ここで t ∈ T かどうかを考えると不動点が見つかる
    have : t ∈ T ↔ δ (t ∈ T) := calc
      _ ↔ δ (t ∈ f t) := by rfl
      _ ↔ δ (t ∈ T) := by rw [ht]

    exists t ∈ T
    grind only

  -- δ に Not を代入すると矛盾が導かれる
  have : ∃ P, P ↔ ¬ P := by
    replace hfp := hfp (δ := Not)
    grind only
  grind only

/-
このように考えると、Lawvere の不動点定理も「急に湧いてきた」ようには見えないのではないでしょうか？
-/
