/- # show

`show` はこれから示すことを宣言するタクティクです。

`show` は、ターゲットが特定の命題に等しいかどうかチェックします。`show P` と書くと、ターゲットの表示を `P` にします。該当するゴールがなければエラーになります。たとえば、証明中にこれから示すべきことを明示し、コードを読みやすくする目的で使うことができます。
-/
variable (P Q : Prop)

example (hP : P) (hQ : Q) : P ∧ Q := by
  constructor
  · show P
    exact hP
  · show Q
    exact hQ

/- ターゲットを定義的に等しい型に変形するために使用することもできます。-/

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

example : factorial 3 = 6 := by
  -- 定義的に等しいのでターゲットを変形できる
  show 3 * factorial 2 = 6

  -- 定義的に等しいのでターゲットを変形できる
  show 3 * (2 * factorial 1) = 6

  rfl

/- `show` タクティクとよく似た構文を持つものに、[`show .. from`](#{root}/Syntax/Show.md) 構文があります。 -/
