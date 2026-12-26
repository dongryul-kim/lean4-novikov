module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.Descent.CoefficientMap
public import Novikov.Descent.Normalization
public import Novikov.Descent.Normalization.EndBaseChange
public import Novikov.Descent.SquareZero
public import Novikov.Descent.SquareZeroDeformation
public import Novikov.RingTheory.ModuleLifting
public import Novikov.Series.Restrict
public import Novikov.Series.Ring
public import Novikov.Series.SquareZero

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "Square-zero deformation" =>
%%%
tag := "sec:square_zero_deformation"
%%%

Let $`A` be a commutative ring, let $`I\subseteq A` be an ideal with $`I^2=0`, and put
$`B=A/I`. In this section we prove that a real Novikov descent datum over $`A` is constant
whenever its reduction to $`B` is constant. The argument has two inputs: deformation theory for
finite projective modules and an additive Čech calculation for Novikov series.

# Square-zero algebra for finite projective modules

:::lem "lem:square_zero_base_change"
%%%
lean := [
  Novikov.RingTheory.reductionMap,
  Novikov.RingTheory.reductionMap_surjective,
  Novikov.RingTheory.reductionMap_ker,
  Novikov.RingTheory.baseChangeMap_eq_zero_iff,
  Novikov.RingTheory.comp_eq_zero_of_baseChangeMap_eq_zero
]
uses := []
%%%
*(Maps vanishing after square-zero base change)*

Let $`q\colon A\twoheadrightarrow B` be a surjective homomorphism with $`K=\ker(q)`.
For every $`A`-module $`M`, the reduction map

$$`M\longrightarrow B\otimes_A M,\qquad m\longmapsto 1\otimes m,`

is surjective and has kernel $`KM`. If $`K^2=0` and the $`A`-linear maps $`v\colon L\to M`
and $`u\colon M\to N` both become zero after base change to $`B`, then $`u\circ v=0`.
:::

:::proof "lem:square_zero_base_change"
Surjectivity follows by writing a pure tensor $`b\otimes m` as $`1\otimes am` after choosing
$`a\in A` with $`q(a)=b`. Tensoring $`K\to A\to B\to 0` with $`M` gives an exact sequence

$$`K\otimes_A M\longrightarrow M\longrightarrow B\otimes_A M\longrightarrow 0.`

The first map has image $`KM`, which proves the kernel statement.

If $`u` becomes zero, its image is contained in $`KN`; similarly, the image of $`v` is
contained in $`KM`. Hence the image of $`u\circ v` is contained in $`K^2N=0`.
:::

:::lem "lem:vect_square_zero_deform"
%%%
lean := [
  Novikov.RingTheory.baseChangeMap_surjective_of_projective,
  Novikov.RingTheory.isNilpotent_of_baseChangeMap_eq_zero,
  Novikov.RingTheory.bijective_of_baseChangeMap_bijective,
  Novikov.RingTheory.exists_linearEquiv_lift_of_isNilpotent_ker,
  Novikov.LinearAlgebra.FiniteProjectiveModule.exists_lift_of_isNilpotent_ker,
  Novikov.RingTheory.exists_linearEquiv_lift_of_quotient_sq,
  Novikov.LinearAlgebra.FiniteProjectiveModule.exists_lift_of_quotient_sq
]
uses := ["lem:square_zero_base_change"]
%%%
*(Lemma 4.6: finite projectives over a square-zero thickening)*

Let $`I\subseteq A` satisfy $`I^2=0`.

1. If $`M` and $`N` are projective $`A`-modules, every $`A/I`-linear isomorphism

   $$`(A/I)\otimes_A M\xrightarrow{\sim}(A/I)\otimes_A N`

   lifts to an $`A`-linear isomorphism $`M\xrightarrow{\sim}N` whose base change is the given map.

2. Every finite projective $`A/I`-module $`\overline M` is isomorphic to $`(A/I)\otimes_A M`
   for some finite projective $`A`-module $`M`.

More generally, both assertions hold for any surjection $`A\twoheadrightarrow B` with
nilpotent kernel.
:::

:::proof "lem:vect_square_zero_deform"
For (1), projectivity lifts the given map and its inverse to maps $`f\colon M\to N` and
$`g\colon N\to M`. Set

$$`a=gf-1_M,\qquad b=fg-1_N.`

Both $`a` and $`b` vanish after base change. If $`K` is the kernel of the surjection, the
image calculation in {bpref "lem:square_zero_base_change"}[] gives $`a(M)\subseteq KM`.
By linearity $`a^n(M)\subseteq K^nM`, and likewise for $`b`. Thus both endomorphisms are
nilpotent, so $`gf=1_M+a` and $`fg=1_N+b` are units. The first implies that $`f` is
injective and the second that it is surjective.

For (2), present $`\overline M` as the image of an idempotent endomorphism of the reduction
of a finite free module $`F`. Projectivity of $`F` makes the reduction homomorphism on
endomorphism rings surjective. Every element of its kernel is nilpotent by the same
image calculation, so the idempotent lifts to an idempotent of
$`\operatorname{End}_A(F)`. Its image is finite projective, and reducing the splitting
identifies its reduction with $`\overline M`.
:::

# Additive Novikov Čech cocycles

:::lem "lem:novikov_square_zero_coefficients"
%%%
lean := [Novikov.mapRingHom_surjective, Novikov.mapRingHom_ker_sq]
uses := ["def:novikov_series", "thm:novikov_ring"]
%%%
*(Square-zero coefficient maps for Novikov rings)*

Let $`q\colon A\twoheadrightarrow B` be surjective with square-zero kernel. For every finite
set of variables, the coefficientwise homomorphism

$$`A((t_1^{\mathbb{R}},\ldots,t_r^{\mathbb{R}})) \longrightarrow
B((t_1^{\mathbb{R}},\ldots,t_r^{\mathbb{R}}))`

is surjective and has square-zero kernel.
:::

:::proof "lem:novikov_square_zero_coefficients"
Lift each nonzero coefficient of a series over $`B` to $`A`; using zero away from the original
support preserves the Novikov finiteness condition. Thus the coefficientwise map is surjective.
A series in its kernel has every coefficient in $`\ker(q)`. Every coefficient of a product of
two such series is a finite sum of products of elements of $`\ker(q)`, and therefore vanishes.
:::

:::lem "lem:additive_novikov_cech_coboundary"
%%%
lean := [
  Novikov.restrictFirstAxis,
  Novikov.restrictFirstAxis_apply,
  Novikov.Descent.additive_cocycle_eq_coboundary
]
uses := ["def:novikov_substitute", "thm:novikov_substitute_functorial"]
%%%
*(Additive Novikov Čech cocycles are coboundaries)*

Let $`H` be an abelian group, $`\Gamma` an additive submonoid of $`\mathbb{R}`, and
$`x\in H((t^\Gamma,u^\Gamma))` a series satisfying

$$`\pi_{13}^\ast x=\pi_{23}^\ast x+\pi_{12}^\ast x.`

Define the first-axis restriction $`y\in H((t^\Gamma))` by $`y_d=x_{(d,0)}`. Then

$$`x=\pi_1^\ast y-\pi_2^\ast y.`
:::

:::proof "lem:additive_novikov_cech_coboundary"
Take the coefficient at $`(a,b,0)` in the cocycle equation. The last term is $`x_{(a,b)}`
and the other two terms read off the first-axis restriction:

$$`\mathbf{1}_{b=0}y_a=\mathbf{1}_{a=0}y_b+x_{(a,b)}.`

Rearranging gives the desired identity at every $`(a,b)`, including the origin.
:::

:::lem "lem:endomorphism_novikov_cech_coboundary"
%%%
lean := [
  Novikov.Descent.normalizedEndSeriesEquiv,
  Novikov.Descent.normalizedEndSeriesEquiv_substitute,
  Novikov.Descent.normalizedEndSeriesEquiv_coefficientEndBaseChange,
  Novikov.Descent.firstAxisEnd,
  Novikov.Descent.eq_sub_firstAxisEnd_of_is_add_cocycle,
  Novikov.Descent.coefficientEndBaseChange_firstAxisEnd
]
uses := ["lem:additive_novikov_cech_coboundary", "thm:novikov_base_change"]
%%%
*(Endomorphism-valued additive cocycles)*

Let $`P` be a finite projective $`A`-module and let $`C_r(P)` denote its scalar extension to
the $`r`-variable real Novikov ring. If

$$`\delta\in\operatorname{End}(C_2(P)),\qquad
\pi_{13}^\ast\delta=\pi_{23}^\ast\delta+\pi_{12}^\ast\delta,`

then there exists $`\eta\in\operatorname{End}(C_1(P))` such that

$$`\delta=\pi_1^\ast\eta-\pi_2^\ast\eta.`

If coefficient extension along $`q\colon A\to B` sends $`\delta` to zero, then $`\eta` may be
chosen to become zero after the same coefficient extension.
:::

:::proof "lem:endomorphism_novikov_cech_coboundary"
Finite projectivity gives compatible identifications

$$`\operatorname{End}_{R_r}(R_r\otimes_A P) \cong R_r\otimes_A\operatorname{End}_A(P) \cong
\operatorname{End}_A(P)((t_1^{\mathbb{R}},\ldots,t_r^{\mathbb{R}})).`

Under these identifications, normalized pullback along a face is the corresponding
substitution. Apply {bpref "lem:additive_novikov_cech_coboundary"}[] with
$`H=\operatorname{End}_A(P)` to obtain $`\eta`. The construction is first-axis restriction,
which commutes with coefficient maps; hence if $`\delta` becomes zero, the chosen $`\eta` does
as well.
:::

# Lifting a constant descent datum

:::lem "lem:normalized_constant_descent"
%%%
lean := [
  Novikov.Descent.normalizedPhi,
  Novikov.Descent.normalizedPhi_constant,
  Novikov.Descent.normalizedPhi_cocycle,
  Novikov.Descent.vectToNovikovDescentBaseChangeIso
]
uses := ["def:novikov_descent_datum", "def:constant_descent_functor", "thm:novikov_base_change"]
%%%
*(Normalization of a constant underlying module)*

Let $`P` be a finite projective $`A`-module. The two pullbacks of the underlying module of
$`\operatorname{Const}(P)` admit canonical identifications with

$$`C_2(P)=A((t^{\mathbb{R}},u^{\mathbb{R}}))\otimes_A P.`

Under these identifications, a descent isomorphism becomes an endomorphism $`\psi` of
$`C_2(P)`; the constant descent isomorphism becomes the identity, and the multiplicative
cocycle condition becomes

$$`\pi_{23}^\ast\psi\circ\pi_{12}^\ast\psi=\pi_{13}^\ast\psi.`

These identifications are compatible with extension of the coefficient ring.
:::

:::proof "lem:normalized_constant_descent"
The identifications are the associativity and cancellation isomorphisms for the iterated tensor
products defining constant descent. Conjugating by them sends the constant descent map to the
identity. Their level-three associativity tetrahedra identify all three pullbacks coherently,
so conjugation transports the original cocycle equation to the displayed equation. The same
tensor associativity maps commute with coefficient extension, which gives the final assertion.
:::

:::lem "lem:novikov_descent_square_zero"
%%%
lean := [Novikov.Descent.novikovDescent_squareZero]
uses := [
  "lem:vect_square_zero_deform",
  "lem:square_zero_base_change",
  "lem:novikov_square_zero_coefficients",
  "lem:endomorphism_novikov_cech_coboundary",
  "lem:normalized_constant_descent"
]
%%%
*(Lemma 4.7: square-zero deformation of Novikov descent)*

Let $`A` be a commutative ring and let $`I\subseteq A` satisfy $`I^2=0`. Let $`M` be a real
Novikov descent datum over $`A`. If its base change to $`A/I` is isomorphic to a constant
descent datum, then $`M` is itself isomorphic to a constant descent datum over $`A`.
:::

:::proof "lem:novikov_descent_square_zero"
Put $`B=A/I`. By hypothesis there are a finite projective $`B`-module $`\overline P` and an
isomorphism

$$`\operatorname{Const}(\overline P)\xrightarrow{\sim}M_B.`

{bpref "lem:vect_square_zero_deform"}[] lifts $`\overline P` to a finite projective $`A`-module
$`P`. Compatibility of constant descent with coefficient extension then gives an isomorphism

$$`M_B\xrightarrow{\sim}\operatorname{Const}(P)_B.`

At level one, {bpref "lem:novikov_square_zero_coefficients"}[] says that the map of Novikov
rings is again a surjective square-zero extension. Applying
{bpref "lem:vect_square_zero_deform"}[] lifts the underlying linear isomorphism to

$$`\theta\colon M\xrightarrow{\sim}\operatorname{Const}(P)`

on the underlying modules. Transport the descent datum along $`\theta` and normalize its
descent isomorphism as in {bpref "lem:normalized_constant_descent"}[]; call the resulting
endomorphism $`\psi`. Its reduction is the identity. Set $`\delta=\psi-1`.

The normalized multiplicative cocycle reads

$$`(1+\pi_{23}^\ast\delta)(1+\pi_{12}^\ast\delta) =1+\pi_{13}^\ast\delta.`

Both face pullbacks of $`\delta` become zero over $`B`. Their composite is therefore zero by
{bpref "lem:square_zero_base_change"}[], now at level three. Expanding the preceding equation
gives the additive cocycle

$$`\pi_{13}^\ast\delta =\pi_{23}^\ast\delta+\pi_{12}^\ast\delta.`

{bpref "lem:endomorphism_novikov_cech_coboundary"}[] supplies
$`\eta\in\operatorname{End}(C_1(P))`, still zero after reduction, with

$$`\delta=\pi_1^\ast\eta-\pi_2^\ast\eta.`

Again by {bpref "lem:square_zero_base_change"}[], $`\eta^2=0` and
$`\pi_2^\ast\eta\circ\delta=0`. Hence $`\xi=1+\eta` is invertible with inverse $`1-\eta`, and

$$`\pi_2^\ast(\xi)\circ\psi=(1+\pi_2^\ast\eta)(1+\delta)
=1+\pi_2^\ast\eta+\delta=1+\pi_1^\ast\eta=\pi_1^\ast(\xi).`

Undoing the normalized tensor identifications says precisely that $`\xi` is an isomorphism from
the transported datum to $`\operatorname{Const}(P)`. Composing it with the transport
isomorphism and taking the inverse yields $`\operatorname{Const}(P)\xrightarrow{\sim}M`.
:::
