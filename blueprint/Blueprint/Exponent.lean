module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.Descent.Abstract.BaseChange.FixedSections
public import Novikov.Descent.Exponent
public import Novikov.Descent.Exponent.FullFaithful
public import Novikov.Descent.Exponent.Ring
public import Novikov.Descent.Transition
public import Novikov.Series.Exponent

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "Restricting the exponents" =>
%%%
tag := "sec:exponent_restriction"
%%%

To pass from real exponents to an additive submonoid $`\Gamma\subseteq\mathbb{R}`, we show
that enlarging the exponent monoid does not change the morphisms between descent data.
The transition equation used for products has a simpler consequence here: a fixed section
cannot acquire new exponents. No faithful flatness hypothesis is needed.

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

For additive submonoids $`\Gamma\subseteq\Delta\subseteq\mathbb{R}`, extension by zero is the map

$$`\iota_*\colon A((t_1^\Gamma,\dotsc,t_n^\Gamma)) \longrightarrow
A((t_1^\Delta,\dotsc,t_n^\Delta)).`

Its coefficient at $`d=(d_1,\ldots,d_n)\in\Delta^n` is the coefficient of the original
series when every $`d_i` lies in $`\Gamma`, and is zero otherwise. It is an injective ring
homomorphism. Its image consists exactly of the series with _$`\Gamma`-support_, meaning
that every coordinate of every exponent in the support lies in $`\Gamma`.

Restriction of coefficients to $`\Gamma^n` is inverse to extension on this image. Both
constructions respect composition of inclusions and commute with additive coefficient maps.
:::

:::prop "prop:exponent_base_change"
%%%
lean := [
  Novikov.extendExponents_substitute,
  Novikov.Descent.exponentInclusionCHom,
  Novikov.Descent.exponentInclusionExtendedCHom,
  Novikov.Descent.exponentBaseChangeFunctor,
  Novikov.Descent.exponentConstantBaseChangeNatIso,
  Novikov.Descent.exponentConstantBaseChangeIso
]
uses := ["def:exponent_extension", "def:novikov_descent_datum", "def:constant_descent_datum"]
%%%
*(Exponent base change)*

Extension by zero commutes with substitution of variables and hence defines a functor

$$`(-)_\Delta\colon \mathsf{NovDD}(A,\Gamma)\longrightarrow \mathsf{NovDD}(A,\Delta).`

For every finite projective $`A`-module $`P`, there is an isomorphism, natural in $`P`,

$$`\bigl(\operatorname{Const}_\Gamma(P)\bigr)_\Delta \cong \operatorname{Const}_\Delta(P).`
:::

:::proof "prop:exponent_base_change"
Inclusion of exponents preserves sums along the fibers of any map of variables. Thus it
identifies the supported terms contributing to each coefficient before and after extension.
No term can contribute at an exponent outside the image. The three extension homomorphisms
therefore form a morphism of cosimplicial rings. At level zero the map is the identity on
$`A`, so base change of constants followed by cancellation of $`A\otimes_A P` gives the
comparison.
:::

:::lem "lem:exponent_fixed_sections"
%%%
lean := [
  Novikov.Descent.exists_transition_exponent,
  Novikov.Descent.hasExponentSupport_of_transition,
  Novikov.Descent.Abstract.DescentDatum.bijective_baseChangeFixedSections_of_transition,
  Novikov.Descent.bijective_baseChangeFixedSections_exponentInclusion,
  Novikov.Descent.exponentFixedSectionsEquiv
]
uses := ["prop:exponent_base_change", "def:novikov_multiplication", "def:novikov_substitute"]
%%%
*(Extension of exponents preserves fixed sections)*

For $`M\in\mathsf{NovDD}(A,\Gamma)`, the map
$`M^{\mathrm{fix}}\to(M_\Delta)^{\mathrm{fix}}` is bijective.
:::

:::proof "lem:exponent_fixed_sections"
Choose a finite dual system $`(b_j,\ell_j)` for the underlying module of $`M`, so
$`m=\sum_j\ell_j(m)b_j`. For a fixed section $`x` of $`M_\Delta`, write
$`g_j=\ell_{j,\Delta}(x)`. Apply the first pullback of $`\ell_{j,\Delta}` to
$`1\otimes x=\varphi_\Delta^{-1}(1\otimes x)` and expand the right side in the generators:

$$`\pi_1^\ast(g_j)=\sum_k\iota_*(a_{jk})\,\pi_2^\ast(g_k),\qquad
a_{jk}=(\pi_1^\ast\ell_j)\bigl(\varphi^{-1}(1\otimes b_k)\bigr).`

If the coefficient of $`g_j` at $`d` is nonzero, some product on the right contributes at
$`(d,0)`. The second factor has first exponent zero. The first factor must therefore have a
term with first exponent $`d`, so $`d\in\Gamma`. This works even if $`\Gamma` is not a group.

Restrict the $`g_j` to $`\Gamma` and reconstruct a section using the $`b_j`. Its extension
is $`x`. Extension by zero is injective at levels one and two, and tensoring with a
projective module preserves injectivity. At level two this reflects the fixed-section
equation; at level one it gives uniqueness.
:::

:::prop "prop:exponent_fully_faithful"
%%%
lean := [
  Novikov.Descent.exponentBaseChangeFunctor.homEquiv,
  Novikov.Descent.exponentBaseChangeFunctor.homEquiv_apply,
  Novikov.Descent.exponentBaseChangeFunctor.fullyFaithful
]
uses := ["lem:exponent_fixed_sections", "def:descent_datum"]
%%%
*(Full faithfulness of exponent extension)*

The functor $`(-)_\Delta` is fully faithful. In particular an isomorphism after exponent
extension lifts uniquely to an isomorphism before extension.
:::

:::proof "prop:exponent_fully_faithful"
Morphisms $`M\to N` are fixed sections of the internal Hom, which commutes with base change
by finite projectivity. Apply {bpref "lem:exponent_fixed_sections"}[] to this internal Hom.
For an isomorphism, lift both directions; faithfulness reflects the inverse identities.
:::

:::thm "thm:novikov_descent_equivalence"
%%%
lean := [
  Novikov.Descent.vectToNovikovDescent_essSurj,
  Novikov.Descent.vectToNovikovDescent_isEquivalence,
  Novikov.Descent.vectToNovikovDescentEquivalence,
  Novikov.Descent.exponentBaseChangeFunctor_isEquivalence
]
uses := [
  "thm:novikov_descent_equivalence_real",
  "prop:exponent_fully_faithful",
  "prop:vect_to_novikov_descent_fully_faithful"
]
%%%
*(Theorem 4.9: the main Novikov descent theorem)*

Let $`A` be a commutative ring and let $`\Gamma\subseteq\mathbb{R}` be an additive submonoid.
The constant-descent functor

$$`\mathsf{Vect}(A)\longrightarrow\mathsf{NovDD}(A,\Gamma)`

is an equivalence of categories. Consequently extension along any inclusion
$`\Gamma\subseteq\Delta` is also an equivalence.
:::

:::proof "thm:novikov_descent_equivalence"
Let $`M\in\mathsf{NovDD}(A,\Gamma)`. The real-exponent theorem and the comparison of
constants give a finite projective $`A`-module $`P` and isomorphisms

$$`M_{\mathbb{R}}\cong\operatorname{Const}_{\mathbb{R}}(P)\cong
\bigl(\operatorname{Const}_\Gamma(P)\bigr)_{\mathbb{R}}.`

By {bpref "prop:exponent_fully_faithful"}[] the composite lifts to an isomorphism
$`M\cong\operatorname{Const}_\Gamma(P)`, proving essential surjectivity. Full faithfulness is
{bpref "prop:vect_to_novikov_descent_fully_faithful"}[]. Finally, exponent extension carries
one constant-descent equivalence to the other by {bpref "prop:exponent_base_change"}[].
:::
