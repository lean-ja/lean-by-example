import Lean

open Std.WP

variable {α : Type} [Hashable α] [DecidableEq α]

/-- リストに重複がないか判定する。
true なら重複がない。false なら重複がある。-/
def nodupDo (l : List α) : Bool := Id.run do
  let mut seen : Std.HashSet α := ∅
  for x in l do
    if x ∈ seen then
      return false
    seen := seen.insert x
  return true

-- `vcgen` は実験的機能だよという警告を消す
set_option experimental.vcgen true in

/-- `nodupDo` の結果は標準ライブラリに用意されている `Nodup` と一致する -/
theorem nodup_correct (l : List α) : nodupDo l ↔ l.Nodup := by
  generalize h : nodupDo l = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  -- ここまでに見た要素をちょうど `seen` が保持し、処理済みの接頭辞 `pref` には重複がない。
  · fun pref _ (seen : Std.HashSet α) =>
      (∀ x, x ∈ seen ↔ x ∈ pref) ∧ pref.Nodup
  all_goals simp_all <;> grind
