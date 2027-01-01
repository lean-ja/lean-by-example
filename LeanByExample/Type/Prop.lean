/-
# Prop
`Prop` は、命題全体がなす型宇宙です。

命題とは、直観的には「曖昧さなしに真か偽かが定まっているような文章」のことです。たとえば `1 + 1 = 2` は命題です。`1 + 1 = 3` も（偽ではありますが）命題です。
-/

#check (1 + 1 = 2 : Prop)
#check (1 + 1 = 3 : Prop)

/-
## カリー・ハワード同型対応 { #CH }

Lean では、各命題 `P : Prop` は再び型になっています。これは通常の数学では考えないことなので慣れないとわかりにくいのですが、言い換えれば命題 `P` の項というものを考えることができます。

たとえば、`1 + 1 = 2` という命題に対して、その項を構成することができます。
-/

-- `1 + 1 = 2` という型を持つ項を、`rfl` で構成できる
#check (rfl : 1 + 1 = 2)

set_option linter.defProp false in -- #
-- 項に名前を付けた
def one_and_one_eq_two : 1 + 1 = 2 := rfl

/-
実は、いま構成した `1 + 1 = 2` という型の項は `1 + 1 = 2` の証明になっています。実際のところ、命題 `P : Prop` の証明とは、Lean においては項 `h : P` そのものです。このことを強調するために、 **証明項(proof term)** という呼び方をすることもあります。
-/

-- さっき構成した証明項で証明ができる
example : 1 + 1 = 2 := one_and_one_eq_two

/-
このように命題を型として、証明を項として実装できるのは、そもそも直観主義論理と型付きラムダ計算の間に **カリー・ハワード同型対応(correspondence)** が存在するからです。簡単に言えば、論理と計算（プログラム）は出自は全く異なるものの何故か同じ構造を持っており、同じものであると見なせるということです。
-/

/-
## 命題論理
[`Bool`](#{root}/Type/Bool.md) には真と偽に対応する `true` と `false` という項がありますが、`Prop` では真偽は `True` と `False` で表されます。

`P Q : Prop` があるとき、次のようにして新しい命題を得ることができます。

### 論理積 P ∧ Q

論理積 `P ∧ Q` は `P` と `Q` がともに成り立つと主張します。「`P` かつ `Q`」と読みます。`P` と `Q` がともに真であるときに限り真となり、それ以外のときは偽となります。
-/

#guard True ∧ True
#guard (True ∧ False) = False
#guard (False ∧ True) = False
#guard (False ∧ False) = False

/- Lean では `And` という名前の[構造体](#{root}/Declarative/Structure.md)として表現されます。 -/

example (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := And.intro hP hQ

/-
### 論理和 P ∨ Q

論理和 `P ∨ Q` は `P` または `Q` の少なくとも一つが成り立つという主張です。「`P` または `Q`」と読みます。`P` と `Q` がともに偽であるときに限って偽になり、それ以外のときは真となります。
-/

#guard True ∨ True
#guard True ∨ False
#guard False ∨ True
#guard (False ∨ False) = False

/- Lean では `Or` という名前の[帰納型](#{root}/Declarative/Inductive.md)として表現されます。 -/

example (P Q : Prop) (hP : P) : P ∨ Q := Or.inl hP

/-
### 含意 P → Q

含意 `P → Q` は `P` が成り立つならば `Q` が成り立つという主張です。「`P` ならば `Q`」と読みます。`P` が真であるのに `Q` が偽であるときだけ `P → Q` は偽となり、それ以外のときは `P → Q` は真となります。特に 前提 `P` が偽のときは `P → Q` は `Q` に関わらず真となります。`P` を仮定すれば `Q` が成り立つ、という意味であると解釈しても問題ありません。
-/

#guard (True → True)
#guard (True → False) = False
#guard (False → True)
#guard (False → False)

/-
Lean では含意は関数型 `P → Q` として表現されます。これは言い換えれば「`P` の証明項を受け取って `Q` の証明項を返す関数の型」です。含意専用の型を用意せず、関数型を流用することで含意を表現しているのは、Curry Howard 同型対応を利用しているためです。
-/

example (P Q : Prop) (hP : P) : Q → P := fun _ => hP

/-
### 否定 ¬ P

否定 `¬ P` は、`P` が成り立たないという主張です。`P` が偽のとき真になり、`P` が真のとき偽になります。
-/

#guard (¬True) = False
#guard (¬False) = True

/- Lean では `¬ P` は `P → False` として定義されています。 -/

example (P : Prop) : (¬P) = (P → False) := rfl

/-
### 同値 P ↔ Q

同値 `P ↔ Q` は、`P → Q` と `Q → P` がともに成り立つという主張です。読み方は定まっていませんが「`P` と `Q` は同値である」などと読みます。`P` と `Q` の真偽が一致するときに真となり、そうでないとき偽となります。
-/

#guard True ↔ True
#guard (True ↔ False) = False
#guard (False ↔ True) = False
#guard False ↔ False

/- Lean での定義は `P → Q ∧ Q → P` ではありません。`Iff` という専用の構造体が用意されています。 -/

example (P Q : Prop) (hP : P) (hQ : Q) : P ↔ Q := Iff.intro (fun _ => hQ) (fun _ => hP)

/-
## Bool と Prop の違い
どちらも言明に対応するため、[`Bool`](#{root}/Type/Bool.md) と似ているようですが以下のような目立つ相違点があります：

1. `Prop` の項はそれ自身が型であるため、`Prop` は型宇宙であると言われます。`Bool` の項は型ではありません。

1. `Prop` の項は `True` か `False` のどちらであるかを判定するアルゴリズムがあるとは限りません。`Bool` の項は簡約すれば必ず `true` か `false` になります。

## 証明無関係 { #ProofIrrel }

`Prop` と同様に `Type` も型宇宙ですが、`Prop` の宇宙としての振る舞いには `Type` との大きな差異が２点あります。それが今から説明する証明無関係と非可述性です。

### 証明にはデータがない

同じ命題 `P : Prop` の２つの証明項 `h1 h2 : P` は必ず等しくなります。直観的には、これは「命題の証明はその命題が真であるという以上の情報を持たない」ということです。これを **証明無関係(proof irrelevance)** と呼びます。
-/

-- 各命題の証明項はただ一つしかない
theorem my_proof_irrel (P : Prop) (h1 h2 : P) : h1 = h2 := rfl

/-
証明無関係は [`axiom`](#{root}/Declarative/Axiom.md) で導入された公理から従う定理ではなく、Lean の型システムに組み込まれたものであることに注意してください。
-/

/-- info: 'proof_irrel' does not depend on any axioms -/
#guard_msgs in -- #
#print axioms proof_irrel

/-
### No Large Elimination { #NoLargeElim }
証明無関係の重要な帰結のひとつに、「証明から値を取り出すことができるのは、証明の中だけ」というものがあります。この現象は、「`Prop` は large elimination を許可しない」という言葉で表現されます。[^large_elim] 誤解を恐れずに雑にかみ砕いて言えば、型 `T : Sort u` が命題宇宙 `Prop` よりも大きい宇宙に棲んでいる場合（つまり `u > 0` の場合）、少数の例外を除き命題 `P : Prop` から`T` への関数 `P → T` を定義することはできないということです。

たとえば次のように、証明の中であれば証明項を [`cases`](#{root}/Tactic/Cases.md) や [`rcases`](#{root}/Tactic/Rcases.md) で分解して値を取り出すことができます。
-/

-- 同じ存在命題の２通りの証明
-- 2乗すると1になる整数を２通り与えた
theorem foo : ∃ x : Int, x ^ 2 = 1 := by exists 1
theorem bar : ∃ x : Int, x ^ 2 = 1 := by exists -1

set_option linter.defProp false in -- #
def Ok.extract (h : ∃ x : Int, x ^ 2 = 1) : True := by
  -- 仮定にある証明項 `h` を分解して
  -- x を取り出すことができる
  rcases h with ⟨_x, _hx⟩

  trivial

/-
しかし、命題の証明という文脈ではなく関数の定義という文脈（つまり返り値の型が命題ではない状況）にすると一転、分解することができなくなります。これは証明無関係の制約によるものです。直観的に言えば、証明には「その命題が成立する」という情報しかないので、そこからデータを生成することはできないということです。
-/

/--
error: Tactic `cases` failed with a nested error:
Tactic `induction` failed: recursor `Exists.casesOn` can only eliminate into `Prop`

h : ∃ x, x ^ 2 = 1
⊢ Int
-/
#guard_msgs (whitespace := lax) in -- #
def Bad.extract (h : ∃ x : Int, x ^ 2 = 1) : Int := by
  -- 仮定で存在が主張されている `x` を取得して、
  -- 返り値として返すために返り値の型を `Int` に変更するとエラーになる
  obtain ⟨x, hx⟩ := h
  exact x

/- 仮に、上記の例がエラーにならなかったとすると、証明無関係を利用して矛盾を示すことができてしまいます。 -/

-- 仮に `x` を何らかの方法で取り出せたとすると、次のような関数が得られるはず
opaque extract (h : ∃ x : Int, x ^ 2 = 1) : Int

-- そして、次のような条件を満たすはずである
axiom extract_foo : extract foo = 1
axiom extract_bar : extract bar = -1

-- このとき、以下のように矛盾が得られる
example : False := by
  -- 証明無関係により `foo` と `bar` は等しい
  have irr : foo = bar := by rfl

  -- extract が満たすべき条件から、`1 = -1` が導けてしまう
  have : 1 = -1 :=
    calc
      _ = extract foo := by rw [extract_foo]
      _ = extract bar := by rw [irr]
      _ = -1 := by rw [extract_bar]

  -- これは矛盾
  contradiction

/-
### Singleton Elimination
No Large Elimination のルールの例外として、`P : Prop` が以下の全ての条件を満たすとき、任意の型への関数を定義することができます。

* `P` の帰納型としてのコンストラクタは１つしかない。
* `P` のコンストラクタの引数はすべて `Prop` か添え字（インデックス）である。

たとえば以下のコードは singleton elimination の例になっています。
-/

-- 証明項 `h : α = β` からデータ `p α → p β` を生成する関数
def castFunc {α β : Type} (p : Type → Type) (h : α = β) : p α → p β := fun x =>
  match h with
  | rfl => x

/-
`h : α = β` は、`α = β` つまり `Eq α β` の項ですが、`Eq` は以下のように定義されている帰納型であり、コンストラクタの引数がインデックスです。したがって、まさに上記の条件を満たしていることになります。
-/
namespace Hidden -- #

universe u

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

end Hidden -- #
-- #--
/--
info: inductive Eq.{u_1} : {α : Sort u_1} → α → α → Prop
number of parameters: 2
constructors:
Eq.refl : ∀ {α : Sort u_1} (a : α), a = a
-/
#guard_msgs in
#print Eq
-- #--

/-
## 非可述性 { #Impredicativity }

もう一つの重要な `Prop` と `Type` の差異が **非可述性(impredicativity)** です。
非可述性とは、一言で言うと「自分自身を含むような量化を介して、間接的に自己言及ができる」という性質です。

どういうことか説明するために具体例を出しましょう。
偶数の集合 `Even : Set Nat` を定義する最もシンプルな方法は、「`2` で割り切れる数を集める」ことです。
-/

/-- α の部分集合の全体 -/
def Set (α : Type) := α → Prop

/-- 偶数の全体 -/
def Even : Set Nat := fun n => n % 2 = 0

/- ここで `Even` は `0 ∈ Even` と `∀ n, n ∈ Even → n + 2 ∈ Even` を満たします。 -/

/-- x ∈ S という書き方ができるようにする -/
instance : Membership α (Set α) where
  mem := fun S x => S x

@[grind <=]
theorem zero_mem_even : 0 ∈ Even := by
  dsimp [(· ∈ ·), Even]

@[grind ·]
theorem even_cl_add_two (n : Nat) : n ∈ Even → n + 2 ∈ Even := by
  intro h
  dsimp [(· ∈ ·), Even] at *
  grind

/-
逆に部分集合 `S : Set Nat` に対して、`0 ∈ S` かつ `∀ n, n ∈ S → n + 2 ∈ S` を満たすという性質を `EvenLike` と名付けてみます。
-/

/-- 偶数っぽい性質を満たす -/
def EvenLike (S : Set Nat) :=
  0 ∈ S ∧ (∀ n, n ∈ S → n + 2 ∈ S)

/-
ここで `EvenLike` を満たすような部分集合全部の共通部分を考えて `EvenCap` とします。
-/

/-- EvenLike な部分集合の共通部分 -/
def EvenCap : Set Nat := fun n =>
  ∀ S : Set Nat, EvenLike S → n ∈ S

/-
このとき `EvenCap` の定義には `∀ S : Set Nat` という部分集合全体に対する量化が現れます。
ところが `EvenCap` 自身も `Set Nat` に属するので、これはある種の自己言及です。
こういうことが可能なのは、`Prop` が非可述的だからです。

なお、`EvenCap` と `Even` は一致します。
-/

/-- Even は EvenLike を満たす -/
theorem evenLike_even : EvenLike Even := by
  grind [EvenLike]

/-- EvenCap ⊆ Even の包含が成り立つ -/
theorem cap_sub_even (n : Nat) : n ∈ EvenCap → n ∈ Even := by
  intro hn
  exact hn Even evenLike_even

/-- Even ⊆ EvenCap の包含が成り立つ -/
theorem even_sub_cap (n : Nat) : n ∈ Even → n ∈ EvenCap := by
  intro hn S ⟨hzero, hstep⟩
  -- n = 2 * k と書いて、k に関する帰納法で示す
  replace hn : 2 ∣ n := by exact Nat.dvd_of_mod_eq_zero hn
  obtain ⟨k, rfl⟩ := hn
  induction k with grind

/-- EvenCap = Even が成り立つ -/
theorem cap_iff_even (n : Nat) : n ∈ EvenCap ↔ n ∈ Even := by
  refine ⟨cap_sub_even n, even_sub_cap n⟩

/- 以上が非可述性についての直観的な説明です。より形式的には、型宇宙 `U` に対して、`U` が非可述的であるとは `∀ a : U, a` の型が `U` 自身になることをいいます。 -/

-- 命題の宇宙 Prop は非可述的
#check (∀ a : Prop, a : Prop)

-- 型宇宙 Type は非可述的ではなく、可述的
#check (∀ a : Type, a : Type 1)

/-
[^large_elim]: "large elimination" という用語は、The Hitchhiker's Guide to Logical Verification の 12.2.3 節より拝借しました。
-/
