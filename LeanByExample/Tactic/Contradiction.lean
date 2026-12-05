/- # contradiction

矛盾からはどんな命題でも証明することができます。これを爆発律(principle of explosion)と呼びますが、`contradiction` は、この爆発律を使ってゴールを閉じるタクティクです。

ローカルコンテキストに `P` と `¬ P` が同時にあるなど、矛盾した状況にあるときにゴールを閉じます。
-/

variable (P Q : Prop)

-- `False`
example (h : False) : P := by contradiction

-- 明らかに偽な等式
example (h : 2 + 2 = 3) : P := by contradiction

-- 明らかに偽な等式
example (x : Nat) (h : x ≠ x) : P := by contradiction

-- 矛盾する仮定
example (hP : P) (hnP : ¬ P) : Q := by contradiction

/- 爆発律を利用するタクティクには他に [`exfalso`](./Exfalso.md) もありますが、あちらはターゲットを `False` に書き換えるだけで、ゴールを閉じるところまでは行いません。-/

/- ## 補足
以下の例では、`contradiction` がいかにも通りそうに見えるのですが、通りません。順序の扱いは `contradiction` の仕事ではないからです。`contradiction` にはあまり強力な前処理は備わっていないので、注意が必要です。
-/

variable (n m : Nat)

example (hl : n ≤ m) (hg : m < n) : False := by
  -- 明らかに矛盾に見えるが、 通らない
  fail_if_success contradiction

  -- 通らない理由は、 `n ≤ m` が `¬ m < n` を意味することを
  -- `contradiction` は知らないから。

  -- 次のようにして教えてあげると…
  have : ¬ m < n := by grind

  -- `contradiction` が通るようになる
  contradiction

/-
代わりに [`grind`](./Grind.md) を使用するとよいでしょう。
-/

example (hl : n ≤ m) (hg : m < n) : False := by
  grind
