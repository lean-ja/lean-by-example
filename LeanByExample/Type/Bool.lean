/- # Bool

`Bool` は真偽値を表す型です。`true` と `false` の２つの値を持ちます。
-/

#check (true : Bool)
#check (false : Bool)

/- `Bool` の値を得るためには、たとえば [`BEq`](#{root}/TypeClass/BEq.md) のインスタンスがある型の値を `==` で比較します。-/

inductive Foo where
  | bar
  | baz
deriving BEq

example : Bool := Foo.bar == Foo.bar
example : Bool := Foo.bar != Foo.baz

/- 真偽を表すという点で [`Prop`](./Prop.md) と似ていますが、`Bool` は真偽値を計算結果として扱うためによく使われます。ただし、`Bool` の項が常に `true` か `false` に簡約できるとは限らず、[`noncomputable`](#{root}/Modifier/Noncomputable.md) な定義も可能です。-/
