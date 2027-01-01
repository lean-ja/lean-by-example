/- # sorry

証明の細部を埋める前にコンパイルが通るようにしたいとき、証明で埋めるべき箇所に `sorry` と書くとコンパイルが通るようになります。ただし、`sorry` を使用しているという旨の警告が出ます。 -/
import Lean --#

-- Fermat の最終定理
def FermatLastTheorem :=
  ∀ x y z n : Nat, n > 2 ∧ x * y * z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

/-- warning: declaration uses `sorry` -/
#guard_msgs (warning) in --#
theorem flt : FermatLastTheorem :=
  sorry

/- ## 警告を消すオプション

`sorry` を使用すると通常は警告が出ますが、問題がない場合は `warn.sorry` オプションをオフにすることで警告を消すことができます。
-/

set_option warn.sorry false in

-- 警告が出ない
example : True := by
  sorry
