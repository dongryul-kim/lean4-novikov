module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.Descent.Exponent
public import Novikov.Descent.Exponent.Dual
public import Novikov.Descent.Exponent.Restrict
public import Novikov.Descent.Exponent.Ring
public import Novikov.Descent.Exponent.Support
public import Novikov.Series.Exponent

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "Restricting the exponents" =>
%%%
tag := "sec:exponent_restriction"
%%%

We now pass from real exponents to an arbitrary additive submonoid
$`\Gamma\subseteq\mathbb{R}`. Although extension of exponents gives an injective map

$$`A((t^\Gamma))\longrightarrow A((t^{\mathbb{R}})),`

we do not assume that this map is faithfully flat. Instead, we first construct an injective map
from a descent datum to a constant object and then apply the same construction to its dual.
Finite-projective duality supplies a right inverse.

:::defn "def:exponent_extension"
%%%
lean := [
  Novikov.HasExponentSupport,
  Novikov.extendExponents,
  Novikov.restrictExponents,
  Novikov.mem_range_extendExponents_iff,
  Novikov.extendExponentsRingHom,
  Novikov.extendExponents_trans,
  Novikov.restrictExponents_trans,
  Novikov.map_extendExponents,
  Novikov.map_restrictExponents
]
uses := ["def:novikov_series", "thm:novikov_ring"]
%%%
*(Extension and restriction of exponents)*

For variables $`t_1,\ldots,t_n`, extension by zero is the map

$$`\iota_*\colon A((t_1^\Gamma,\dotsc,t_n^\Gamma)) \longrightarrow
A((t_1^{\mathbb{R}},\dotsc,t_n^{\mathbb{R}})).`

Its coefficient at $`d=(d_1,\ldots,d_n)\in\mathbb{R}^n` is the coefficient of the original
series when every $`d_i` lies in $`\Gamma`, and is zero otherwise. It is an injective ring
homomorphism.

A real-exponent series has _$`\Gamma`-support_ if every coordinate of every exponent in its
support lies in $`\Gamma`. The image of $`\iota_*` is exactly the set of series with
$`\Gamma`-support. Restriction of coefficients to $`\Gamma^n` is inverse to extension on this
set. Both constructions work for any inclusion $`\Gamma\subseteq\Delta` of additive
submonoids, respect composition of inclusions, and commute with additive coefficient maps.
:::

:::prop "prop:exponent_base_change"
%%%
lean := [
  Novikov.extendExponents_substitute,
  Novikov.Descent.exponentInclusionCHom,
  Novikov.Descent.exponentInclusionExtendedCHom,
  Novikov.Descent.exponentBaseChangeFunctor,
  Novikov.Descent.exponentConstantBaseChangeIso
]
uses := ["def:exponent_extension", "def:novikov_descent_datum", "def:constant_descent_datum"]
%%%
*(Exponent base change)*

Extension by zero commutes with every substitution of variables, in particular with each face
map in the Novikov cosimplicial ring. It therefore defines a base-change functor

$$`(-)_{\mathbb{R}}\colon \mathsf{NovDD}(A,\Gamma)\longrightarrow \mathsf{NovDD}(A,\mathbb{R}).`

For every finite projective $`A`-module $`P`, there is a canonical isomorphism

$$`\bigl(\operatorname{Const}_\Gamma(P)\bigr)_{\mathbb{R}} \cong
\operatorname{Const}_{\mathbb{R}}(P).`
:::

:::proof "prop:exponent_base_change"
Inclusion of exponents preserves sums along the fibers of any map of variables. Thus it
identifies the supported terms contributing to each coefficient before and after extension.
No term can contribute at an exponent outside the image. The level-one, level-two, and
level-three extension homomorphisms therefore form a morphism of
cosimplicial rings. At level zero the map is the identity on $`A`, so abstract constant base
change, followed by cancellation of $`A\otimes_A P`, gives the displayed comparison for
constant objects.
:::

:::lem "lem:real_trivialization_exponent_support"
%%%
lean := [
  Novikov.Descent.realTrivializedSeries,
  Novikov.Descent.realTrivializedSeries_has_exponent_support
]
uses := ["prop:exponent_base_change", "def:constant_descent_datum"]
%%%
*(Support of a real trivialization)*

Let $`M\in\mathsf{NovDD}(A,\Gamma)`, let $`P` be finite projective over $`A`, and suppose that

$$`e\colon M_{\mathbb{R}}\xrightarrow{\sim} \operatorname{Const}_{\mathbb{R}}(P)`

is an isomorphism. Identify the underlying module of the constant object with the module of
$`P`-valued real Novikov series. For $`m\in M`, let $`y_m` be the series corresponding to
$`e(1\otimes m)`. Then

$$`\operatorname{supp}(y_m)\subseteq\Gamma.`
:::

:::proof "lem:real_trivialization_exponent_support"
Realize the two pullbacks of $`M` as two-variable, $`P`-valued real Novikov series. On a pure
tensor, the first realization has the form

$$`a\otimes m\longmapsto \iota_*(a)\,\operatorname{sub}_1(y_m).`

Here $`\iota_*(a)` has support in $`\Gamma\times\Gamma`, while $`\operatorname{sub}_1(y_m)` has
support in $`\mathbb{R}\times\{0\}`. Consequently every element in the image of the first
realization is supported in $`\mathbb{R}\times\Gamma`.

The descent isomorphism identifies the second realization of $`1\otimes m` with an element in
this first image. The second realization substitutes $`y_m` into the second coordinate.
Evaluating its coefficient at $`(0,d)` therefore shows that every nonzero coefficient of $`y_m`
has $`d\in\Gamma`.
:::

:::prop "prop:restricted_real_trivialization"
%%%
lean := [
  Novikov.Descent.restrictedTrivializedSeries,
  Novikov.Descent.restrictRealTrivialization,
  Novikov.Descent.restrictRealTrivialization_injective,
  Novikov.Descent.restrictRealTrivialization_baseChange
]
uses := ["lem:real_trivialization_exponent_support", "prop:exponent_base_change"]
%%%
*(Restricting a real trivialization)*

Under the hypotheses of {bpref "lem:real_trivialization_exponent_support"}[], coefficient
restriction defines a morphism of descent data

$$`g\colon M\longrightarrow\operatorname{Const}_\Gamma(P).`

This morphism is injective. After extension to real exponents and the canonical comparison for
constant objects, it recovers $`e`.
:::

:::proof "prop:restricted_real_trivialization"
Define $`g(m)` by restricting the coefficients of $`y_m` to $`\Gamma` and then using the
standard identification of $`P`-valued Novikov series with the underlying module of
$`\operatorname{Const}_\Gamma(P)`. The preceding lemma says that extending this restricted
series recovers $`y_m`.

Restriction of an arbitrary real series need not be $`A((t^\Gamma))`-linear when $`\Gamma` is
only a submonoid. Linearity of $`g` is instead proved after applying the injective extension
map, where it reduces to linearity of $`e`. The same strategy proves compatibility with the
descent isomorphisms: after real exponent base change the desired square is the square for
$`e`, and equality is reflected back through the level-two extension map using finite
projectivity. Finally, if $`g(m)=g(n)`, extension gives $`e(1\otimes m)=e(1\otimes n)`.
Injectivity of $`m\mapsto1\otimes m` for a finite projective module over an injective ring map
gives $`m=n`.
:::

:::prop "prop:restricted_real_trivialization_iso"
%%%
lean := [
  Novikov.Descent.novikovConstantDualIso,
  Novikov.Descent.realDualTrivialization,
  Novikov.Descent.restrictRealDualTrivialization,
  Novikov.Descent.fromRestrictedDual,
  Novikov.Descent.restrictRealTrivialization_comp_fromRestrictedDual,
  Novikov.Descent.restrictRealTrivialization_bijective,
  Novikov.Descent.restrictRealTrivializationIso
]
uses := ["prop:restricted_real_trivialization", "def:constant_descent_datum"]
%%%
*(Duality makes the restricted map invertible)*

The morphism $`g` of {bpref "prop:restricted_real_trivialization"}[] is an isomorphism:

$$`M\xrightarrow{\sim}\operatorname{Const}_\Gamma(P).`
:::

:::proof "prop:restricted_real_trivialization_iso"
Finite projectivity identifies a module with its double dual and gives a canonical comparison

$$`c\colon\operatorname{Const}_\Gamma(P^\vee)
\xrightarrow{\sim}\operatorname{Const}_\Gamma(P)^\vee.`

Base change of duals is canonically the dual of base change. Applying these comparisons to the
dual of $`e`, and then applying {bpref "prop:restricted_real_trivialization"}[], produces an
injective morphism

$$`h\colon M^\vee\longrightarrow \operatorname{Const}_\Gamma(P^\vee).`

The primal and dual constructions are compatible. After extending exponents this follows from
the naturality of the base-change/dual comparison and the fact that $`g_{\mathbb{R}}` is $`e`.
Reflecting the equality back to $`\Gamma` gives

$$`h\circ g^\vee=c^{-1}.`

Dualize $`h`, compose with $`c` and the double-dual evaluations, and obtain

$$`q\colon\operatorname{Const}_\Gamma(P)\longrightarrow M.`

Pairing $`g(q(p))` with an arbitrary element of $`\operatorname{Const}_\Gamma(P)^\vee` and
using the displayed identity shows that

$$`g\circ q=\operatorname{id}.`

Thus $`g` is surjective; it was already injective by
{bpref "prop:restricted_real_trivialization"}[]. Its underlying linear map is therefore a
linear equivalence, and the descent compatibility packages it as the claimed isomorphism.
:::

:::thm "thm:novikov_descent_equivalence"
%%%
lean := [
  Novikov.Descent.vectToNovikovDescent_essSurj,
  Novikov.Descent.vectToNovikovDescent_isEquivalence,
  Novikov.Descent.vectToNovikovDescentEquivalence
]
uses := [
  "thm:novikov_descent_equivalence_real",
  "prop:restricted_real_trivialization_iso",
  "prop:vect_to_novikov_descent_fully_faithful"
]
%%%
*(Theorem 4.9: the main Novikov descent theorem)*

Let $`A` be a commutative ring and let $`\Gamma\subseteq\mathbb{R}` be an additive submonoid.
The constant-descent functor

$$`\mathsf{Vect}(A)\longrightarrow\mathsf{NovDD}(A,\Gamma)`

is an equivalence of categories.
:::

:::proof "thm:novikov_descent_equivalence"
Let $`M\in\mathsf{NovDD}(A,\Gamma)`. Extend its exponents to obtain $`M_{\mathbb{R}}`. The
real-exponent theorem gives a finite projective $`A`-module $`P` and an isomorphism

$$`M_{\mathbb{R}}\cong\operatorname{Const}_{\mathbb{R}}(P).`

{bpref "prop:restricted_real_trivialization_iso"}[] restricts this to an isomorphism
$`M\cong\operatorname{Const}_\Gamma(P)`, proving essential surjectivity. Full faithfulness is
{bpref "prop:vect_to_novikov_descent_fully_faithful"}[].
:::
