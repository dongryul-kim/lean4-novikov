module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.Descent.Abstract.BaseChange.FixedSections
public import Novikov.Descent.Abstract.BaseChange.Functor
public import Novikov.Descent.Abstract.BaseChange.InternalHom
public import Novikov.Descent.Constancy
public import Novikov.Descent.Product
public import Novikov.Descent.Product.Basic
public import Novikov.Descent.Product.Field
public import Novikov.Descent.Product.FixedSections
public import Novikov.Descent.Product.FullFaithful
public import Novikov.Descent.Product.Support
public import Novikov.LinearAlgebra.ProdModule.Basic
public import Novikov.LinearAlgebra.Projective.Coordinates
public import Novikov.Series.Product

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "The case of a product of algebraically closed fields" =>
%%%
tag := "sec:product_algebraically_closed"
%%%

Let $`A=\prod_{i\in I}K_i`, where for now the $`K_i` are arbitrary commutative rings.
Fix an additive submonoid $`\Gamma\subseteq\mathbb{R}`. For $`r\geq 1`, write

$$`R_A^{(r)}=A((t_1^\Gamma,\ldots,t_r^\Gamma)), \qquad
R_i^{(r)}=K_i((t_1^\Gamma,\ldots,t_r^\Gamma)).`

The projections $`A\to K_i` induce a map

$$`\jmath_r\colon R_A^{(r)}\longrightarrow\prod_{i\in I}R_i^{(r)}`

and send a descent datum $`M` over $`A` to its fibers $`M_i`. For infinite $`I`, a family of
series on the fibers need not lift to a series over $`A`. We will see that fixed sections
always lift, and hence so do morphisms. Only the last step, assembling the coefficient
modules of constant fibers, requires fields.

# Uniform support from one transition equation

:::lem "lem:product_coefficientwise_range"
%%%
lean := [
  Novikov.coeffwisePiRingHom_injective,
  Novikov.mem_range_coeffwisePiRingHom_iff
]
uses := ["def:novikov_series"]
%%%
*(The coefficientwise image criterion)*

The map $`\jmath_r` is injective. A family $`(x_i)\in\prod_i R_i^{(r)}` lies in its image if
and only if $`\bigcup_i\operatorname{supp}(x_i)` is Novikov-finite.
:::

:::proof "lem:product_coefficientwise_range"
The only possible lift has coefficient $`(x_i(d))_{i\in I}\in A` at each exponent $`d`.
Its support is exactly the union of the supports, so this specifies a series if and only if
that union satisfies the Novikov finiteness condition.
:::

:::lem "lem:product_coordinate_lifting"
%%%
lean := [Novikov.Descent.mem_range_coeffwisePiRingHom_of_transition]
uses := [
  "def:novikov_multiplication",
  "thm:novikov_ring",
  "def:novikov_substitute",
  "lem:product_coefficientwise_range"
]
%%%
*(Lifting a vector of series)*

Let $`J` be finite and $`a=(a_{jk})_{j,k\in J}` a matrix over $`R_A^{(2)}`. Suppose vectors
$`g_i\in (R_i^{(1)})^J` satisfy

$$`\pi_1^\ast(g_{ij})=\sum_k a_{jk,i}\,\pi_2^\ast(g_{ik}),`

where $`a_{jk,i}` denotes the projection of $`a_{jk}`. Then for each $`j` the family
$`(g_{ij})_i` lies in the image of $`\jmath_1`. No invertibility of $`a` is required.
:::

:::proof "lem:product_coordinate_lifting"
Let $`T` be the union of the supports of the entries of $`a`, and $`U_i` the union of the
supports of the entries of $`g_i`. Each is a finite union of Novikov-finite sets. For every
$`x\in U_i`, the coefficient at $`(x,0)` on the left is nonzero in some row. Some summand on
the right must contribute to it. Thus there is $`y\in U_i` with $`(x,-y)\in T`.
In particular, $`-y\in\Gamma` follows from the equation, not from closure under negation.

Choose a lower bound $`C` for the weight $`2p_1+p_2` on $`T`. For a nonempty $`U_i` take
$`x=\min U_i`. The same relation gives $`C\leq 2x-y\leq x`, so $`C` bounds all $`U_i` below.
Now if $`x\in U_i` satisfies $`x<B`, then its witness $`p=(x,-y)\in T` satisfies

$$`p_1+p_2=x-y<B-C.`

Only finitely many points of $`T` have this property, so their first coordinates give only
finitely many possible $`x` across all fibers. Apply {bpref "lem:product_coefficientwise_range"}[].
:::

# Fixed sections and morphisms

:::lem "lem:product_fixed_sections"
%%%
lean := [
  Novikov.LinearAlgebra.exists_sum_dual_smul,
  Novikov.LinearAlgebra.eq_sum_baseChangeDual_smul,
  Novikov.LinearAlgebra.eq_of_forall_baseChangeUnit_eq,
  Novikov.Descent.Abstract.DescentDatum.baseChangeFixedSections,
  Novikov.Descent.Abstract.DescentDatum.mem_fixedSections_iff_forall_baseChange,
  Novikov.Descent.Abstract.DescentDatum.bijective_pi_baseChangeFixedSections_of_transition,
  Novikov.Descent.fiberFunctor,
  Novikov.Descent.mem_fixedSections_iff_forall_fiber,
  Novikov.Descent.fixedSectionsPi_bijective,
  Novikov.Descent.fixedSectionsPiEquiv
]
uses := [
  "def:novikov_descent_datum",
  "lem:product_coefficientwise_range",
  "lem:product_coordinate_lifting"
]
%%%
*(Fixed sections commute with products)*

For every $`M\in\mathsf{NovDD}(A,\Gamma)`, restriction induces an isomorphism

$$`M^{\mathrm{fix}}\xrightarrow{\sim}\prod_i M_i^{\mathrm{fix}}.`
:::

:::proof "lem:product_fixed_sections"
The coefficient projections jointly detect equality in any projective module: apply linear
functionals, which separate points, and use {bpref "lem:product_coefficientwise_range"}[].
This proves injectivity for $`M`. Applied to $`\pi_2^\ast M`, it also shows that a section of
$`M` is fixed if it is fixed on all fibers.

Split a finite free presentation of $`M` to obtain generators $`b_j` and linear functionals
$`\ell_j` with $`m=\sum_j\ell_j(m)b_j`. This formula persists after any scalar extension.
Given fixed sections $`x_i\in M_i`, let $`g_{ij}=\ell_{j,i}(x_i)`. Apply the first-face
pullback of $`\ell_{j,i}` to the fixed-section equation
$`1\otimes x_i=\varphi_i^{-1}(1\otimes x_i)`, expanding the right side in the generators.
This is the equation of {bpref "lem:product_coordinate_lifting"}[] with the single matrix

$$`a_{jk}=(\pi_1^\ast\ell_j)\bigl(\varphi^{-1}(1\otimes b_k)\bigr).`

Lift each coordinate family to $`g_j\in R_A^{(1)}`. Then $`\sum_j g_j b_j` has fibers
$`x_i` by the reconstruction formula, and is fixed by the first paragraph.
:::

:::thm "thm:product_fiber_fully_faithful"
%%%
lean := [
  Novikov.Descent.Abstract.CosimplicialRing.Hom.baseChangeInternalHomIso,
  Novikov.Descent.piFiberFunctor,
  Novikov.Descent.piFiberFunctor.homEquiv,
  Novikov.Descent.piFiberFunctor.homEquiv_apply,
  Novikov.Descent.piFiberFunctor.fullyFaithful
]
uses := ["def:descent_datum", "lem:product_fixed_sections"]
%%%
*(Full faithfulness of restriction to the factors)*

The functor $`M\mapsto(M_i)_i` is fully faithful. In particular any family of fiberwise
isomorphisms between two descent data lifts to a unique isomorphism.
:::

:::proof "thm:product_fiber_fully_faithful"
Morphisms $`M\to N` are fixed sections of $`\underline{\operatorname{Hom}}(M,N)` by
{bpref "def:descent_datum"}[]. Since $`M` is finite projective, internal Hom commutes with
base change. Thus {bpref "lem:product_fixed_sections"}[] identifies restriction with

$$`\operatorname{Hom}(M,N)\xrightarrow{\sim}\prod_i\operatorname{Hom}(M_i,N_i).`

The lifts of a family of isomorphisms and of its inverses are inverse by faithfulness.
:::

# Assembling constant fibers over fields

:::lem "lem:product_fiber_constants"
%%%
lean := [
  Novikov.Descent.NovikovDescentDatum.IsConstant.fixedSectionsModule,
  Novikov.Descent.NovikovDescentDatum.IsConstant.fixedSectionsIso,
  Novikov.Descent.exists_fiber_finrank_bound,
  Novikov.LinearAlgebra.FiniteProjectiveModule.piOfUniformFinrank,
  Novikov.LinearAlgebra.FiniteProjectiveModule.piOfUniformFinrankEvalIso,
  Novikov.Descent.fiberFunctorConstantIso
]
uses := [
  "def:constant_descent_functor",
  "thm:constant_descent_fully_faithful",
  "lem:novikov_equalizer",
  "thm:novikov_ring"
]
%%%
*(Uniform product of fiber constants)*

Suppose the $`K_i` are fields and every $`M_i` is constant. Then $`P_i=M_i^{\mathrm{fix}}`
are finite-dimensional $`K_i`-vector spaces of uniformly bounded dimension, and evaluation
gives $`\operatorname{Const}(P_i)\cong M_i`. Their product $`P=\prod_i P_i` is finite
projective over $`A` and $`\operatorname{Const}(P)_i\cong\operatorname{Const}(P_i)`.
:::

:::proof "lem:product_fiber_constants"
For constant data the fixed sections recover the coefficient module, by
{bpref "thm:constant_descent_fully_faithful"}[] and {bpref "lem:novikov_equalizer"}[].
This identifies evaluation with the canonical trivialization.

A surjection $`(R_A^{(1)})^N\twoheadrightarrow M` remains surjective on every fiber.
The module $`M_i\cong R_i^{(1)}\otimes_{K_i}P_i` is free of rank $`\dim_{K_i}P_i`.
The ring $`R_i^{(1)}` is nonzero and commutative, so this rank is at most $`N` (reduce the
surjection modulo a maximal ideal). Taking the product of split injections
$`P_i\hookrightarrow K_i^N` exhibits $`P` as a direct summand of $`A^N`.
Extending scalars along $`A\to K_i` selects the summand cut out by the $`i`-th coordinate
idempotent, hence recovers $`P_i`. The constant functor commutes with this base change.
:::

:::thm "thm:product_descent_is_constant"
%%%
lean := [
  Novikov.Descent.constantPiIso,
  Novikov.Descent.isConstant_of_isConstant_fiber,
  Novikov.Descent.isConstant_iff_forall_fiber,
  Novikov.Descent.isConstant_pi_of_isAlgClosed
]
uses := [
  "thm:product_fiber_fully_faithful",
  "lem:product_fiber_constants",
  "thm:novikov_descent_equivalence_algclosed"
]
%%%
*(Constancy on the factors)*

Over a product of fields a datum is constant if and only if all its fibers are constant.
In particular, for $`\Gamma=\mathbb{R}`, every datum over a product of algebraically closed
fields is constant.
:::

:::proof "thm:product_descent_is_constant"
Base change preserves constancy. Conversely, take $`P` as in
{bpref "lem:product_fiber_constants"}[]. Compose the isomorphisms

$$`\operatorname{Const}(P)_i\xrightarrow{\sim}\operatorname{Const}(P_i)
\xrightarrow{\sim} M_i.`

By {bpref "thm:product_fiber_fully_faithful"}[] this family lifts to an isomorphism
$`\operatorname{Const}(P)\cong M`. For algebraically closed fields and real exponents the
hypothesis holds by
{bpref "thm:novikov_descent_equivalence_algclosed"}[].
:::

:::thm "thm:novikov_descent_equivalence_prod_algclosed"
%%%
lean := [
  Novikov.Descent.vectToNovikovDescent_isEquivalence_pi,
  Novikov.Descent.vectToNovikovDescentEquivalencePi
]
uses := ["prop:vect_to_novikov_descent_fully_faithful", "thm:product_descent_is_constant"]
%%%
*(Proposition 4.4: Novikov descent over products of algebraically closed fields)*

Let $`A=\prod_{i\in I}K_i` be an arbitrary product of algebraically closed fields. Then the
constant-descent functor

$$`\mathsf{Vect}(A)\longrightarrow\mathsf{NovDD}(A,\mathbb{R})`

is an equivalence of categories.
:::

:::proof "thm:novikov_descent_equivalence_prod_algclosed"
Full faithfulness is {bpref "prop:vect_to_novikov_descent_fully_faithful"}[]. Essential
surjectivity is {bpref "thm:product_descent_is_constant"}[].
:::
