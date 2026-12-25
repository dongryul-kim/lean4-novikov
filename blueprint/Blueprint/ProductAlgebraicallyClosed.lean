module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.Descent.Abstract.Dual
public import Novikov.Descent.Abstract.DoubleDual
public import Novikov.Descent.Abstract.DualBaseChange
public import Novikov.Descent.ProdAlgClosed
public import Novikov.Descent.Product.Dual
public import Novikov.Descent.Product.EssentialSurj
public import Novikov.Descent.Product.Fiber
public import Novikov.Descent.Product.FiberCoordinateTransitions
public import Novikov.Descent.Product.FiberwiseComparison
public import Novikov.Descent.Product.FromConstant
public import Novikov.Descent.Product.Inverse
public import Novikov.Descent.Product.Ring
public import Novikov.Descent.Product.SupportCombinatorics
public import Novikov.Descent.Product.SupportEstimate
public import Novikov.Descent.Product.ToConstant
public import Novikov.LinearAlgebra.ProdModule.Basic
public import Novikov.Series.Product

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "The case of a product of algebraically closed fields" =>
%%%
tag := "sec:product_algebraically_closed"
%%%

Let $`I` be an arbitrary index set, let $`(K_i)_{i\in I}` be algebraically closed fields, and
put

$$`A=\prod_{i\in I}K_i.`

For $`r\geq 1`, write

$$`R_A^{(r)}=A((t_1^{\mathbb{R}},\ldots,t_r^{\mathbb{R}})), \qquad
R_i^{(r)}=K_i((t_1^{\mathbb{R}},\ldots,t_r^{\mathbb{R}})).`

Applying the projection $`A\to K_i` coefficientwise gives an injective ring homomorphism

$$`\jmath_r\colon R_A^{(r)}\longrightarrow\prod_{i\in I}R_i^{(r)}.`

When $`I` is infinite this map is generally not surjective: a family of fiberwise Novikov
series need not satisfy one uniform Novikov finiteness condition. Overcoming precisely this
obstruction is the main point of the section.

# Fiberwise trivializations and the product module

:::lem "lem:product_fiber_constants"
%%%
lean := [
  Novikov.Descent.coeffwiseRealCHom,
  Novikov.Descent.fiberDescentDatum,
  Novikov.Descent.fiberConstModule,
  Novikov.Descent.fiberConstIso,
  Novikov.Descent.fiberConstModule_finrank_le,
  Novikov.LinearAlgebra.FiniteProjectiveModule.piOfUniformFinrank,
  Novikov.Descent.productConstModule
]
uses := [
  "def:novikov_descent_datum",
  "def:constant_descent_functor",
  "thm:novikov_field",
  "thm:novikov_descent_equivalence_algclosed"
]
%%%
*(Uniform product of fiber constants)*

Let $`M` be a real Novikov descent datum over $`A`. Its base change $`M_i` to $`K_i` is
constant: there are finite-dimensional $`K_i`-vector spaces $`P_i` and isomorphisms

$$`\varepsilon_i\colon \operatorname{Const}(P_i)\xrightarrow{\sim}M_i.`

The $`P_i` may be chosen with a common dimension bound. Consequently

$$`P=\prod_{i\in I}P_i`

is a finite projective $`A`-module.
:::

:::proof "lem:product_fiber_constants"
Base change along the coefficient projection $`A\to K_i`, at every level of the Novikov
cosimplicial ring, gives $`M_i`. {bpref "thm:novikov_descent_equivalence_algclosed"}[] supplies
$`P_i` and $`\varepsilon_i`.

Choose a surjection $`(R_A^{(1)})^N\twoheadrightarrow M`. Its base change to $`R_i^{(1)}` is
still surjective. Since $`R_i^{(1)}` is a field and $`M_i\cong R_i^{(1)}\otimes_{K_i}P_i`, it
follows that $`\dim_{K_i}P_i\leq N` for every $`i`. Choose split injections
$`P_i\hookrightarrow K_i^N`. Taking their product gives a split $`A`-linear injection
$`P\hookrightarrow A^N`, so $`P` is a direct summand of a finite free $`A`-module and hence is
finite projective.
:::

# Uniform support and coefficientwise lifting

For a family $`x=(x_i)\in\prod_iR_i^{(r)}`, set

$$`\operatorname{Supp}(x)=\bigcup_{i\in I}\operatorname{supp}(x_i) \subseteq\mathbb{R}^r.`

Thus $`x` has _uniformly Novikov-finite support_ if for every positive weight vector
$`w\in\mathbb{R}_{>0}^r` and every $`C\in\mathbb{R}`, the set

$$`\left\{d\in\operatorname{Supp}(x)\ \middle|\; \sum_{a=1}^r w_a d_a<C\right\}`

is finite. For $`r=1`, this says that the union of the fiber supports is finite below every
cutoff.

Fix the choices in {bpref "lem:product_fiber_constants"}[], together with split injections
$`P_i\hookrightarrow K_i^N`. For $`m\in M`, let $`g_{m,c,i}\in R_i^{(1)}` be the $`c`-th
coordinate of the image of $`m` under

$$`M\longrightarrow M_i\xrightarrow{\varepsilon_i^{-1}} R_i^{(1)}\otimes_{K_i}P_i\longrightarrow
(R_i^{(1)})^N.`

:::lem "lem:product_coefficientwise_range"
%%%
lean := [
  Novikov.coeffwisePiRingHom_injective,
  Novikov.Descent.coeffwiseSupportUnion,
  Novikov.Descent.InCoeffwiseRange,
  Novikov.Descent.inCoeffwiseRange_iff_hasNovikovFiniteness_supportUnion
]
uses := ["def:novikov_series"]
%%%
*(The coefficientwise image criterion)*

The coefficientwise map $`\jmath_r\colon R_A^{(r)}\to\prod_iR_i^{(r)}` is injective. A family
$`x\in\prod_iR_i^{(r)}` lies in its image if and only if $`\operatorname{Supp}(x)` is uniformly
Novikov-finite.
:::

:::proof "lem:product_coefficientwise_range"
Injectivity is coefficientwise, because $`A\to\prod_iK_i` is injective. A family $`(x_i)` is in
the image exactly when the coefficient function

$$`d\longmapsto (x_i(d))_{i\in I}\in A`

defines a Novikov series. This function has support $`\operatorname{Supp}(x)`, so its Novikov
finiteness condition is precisely uniform Novikov finiteness of the family.
:::

:::lem "lem:product_coordinate_lifting"
%%%
lean := [
  Novikov.Descent.generatorForwardCoordinateEquality,
  Novikov.Descent.generatorInverseCoordinateEquality,
  Novikov.Descent.TrivializedCoordinatesInCoeffwiseRange,
  Novikov.Descent.trivializedCoordinatesInCoeffwiseRange
]
uses := [
  "def:novikov_multiplication",
  "thm:novikov_ring",
  "def:novikov_substitute",
  "def:novikov_descent_datum",
  "lem:product_fiber_constants",
  "lem:product_coefficientwise_range"
]
%%%
*(Uniform support of trivialized coordinates)*

For every $`m\in M` and every coordinate $`c`, the family $`(g_{m,c,i})_{i\in I}` has uniformly
Novikov-finite support. Equivalently, it has a unique lift in $`R_A^{(1)}`.
:::

:::proof "lem:product_coordinate_lifting"
Choose generators $`m_1,\ldots,m_N` of $`M`. The descent isomorphism and its inverse provide
matrices $`(a_{jk})` and $`(b_{jk})` over $`R_A^{(2)}`. After passing to the $`i`-th fiber and
taking the $`c`-th trivialized coordinate, they give the two relations

$$`\pi_1^\ast g_{m_j,c,i} =\sum_k a_{jk,i}\,\pi_2^\ast g_{m_k,c,i}, \qquad \pi_2^\ast g_{m_j,c,i}
=\sum_k b_{jk,i}\,\pi_1^\ast g_{m_k,c,i}.`

Since the family $`(a_{jk})` is finite, Novikov finiteness gives a common $`C\in\mathbb{R}`
such that

$$`2p_1+p_2\geq C`

on the support of every $`a_{jk}` and hence on every fiber support. Fix $`i` and $`c`. If all
the $`g_{m_j,c,i}` vanish there is nothing to prove; otherwise, let $`D` be the least exponent
occurring among them. The first transition relation, evaluated at an occurrence of $`D`, gives
a support point $`p` and another occurring exponent $`y` with $`p_1=D` and $`p_2+y=0`. Since
$`y\geq D`,

$$`C\leq 2p_1+p_2=2D-y\leq D.`

Thus the supports of all generator coordinates, in every fiber, have the same lower bound $`C`.

Now let $`y\leq B` occur in a generator coordinate. The inverse transition relation supplies
$`p` in the support of some $`b_{jk}` and an occurring exponent $`x\geq C` with

$$`p_1+x=0,\qquad p_2=y.`

Hence $`p_1+p_2\leq B-C`. The finite family $`(b_{jk})` has only finitely many support points
below this weighted cutoff, so only finitely many such values $`y` occur across all fibers. The
union of the supports is therefore finite below every $`B`.
{bpref "lem:product_coefficientwise_range"}[] gives unique lifts for all generator coordinates.

Finally, an arbitrary $`m` is a finite sum $`\sum_j r_jm_j` with $`r_j\in R_A^{(1)}`. Finite
sums and multiplication by the coefficientwise images of the $`r_j` preserve the range of
$`\jmath_1`, proving the claim for every $`m`.
:::

:::lem "lem:product_to_constant"
%%%
lean := [
  Novikov.Descent.trivializedCoordLift,
  Novikov.Descent.toConstantLinearMap,
  Novikov.Descent.toConstant,
  Novikov.Descent.toConstant_injective,
  Novikov.Descent.productConstFiberBaseChangeLinearEquiv_toConstant_toLinearMap
]
uses := [
  "def:descent_datum",
  "def:constant_descent_functor",
  "lem:product_fiber_constants",
  "lem:product_coordinate_lifting"
]
%%%
*(The forward comparison)*

The lifted coordinates define an injective morphism of descent data

$$`f_M\colon M\longrightarrow\operatorname{Const}(P).`

After base change to $`K_i` and the natural identification of the $`i`-th fiber of
$`\operatorname{Const}(P)` with $`\operatorname{Const}(P_i)`, this morphism is
$`\varepsilon_i^{-1}`.
:::

:::proof "lem:product_to_constant"
Let $`z_c(m)\in R_A^{(1)}` be the unique lift of $`(g_{m,c,i})_i` from
{bpref "lem:product_coordinate_lifting"}[]. Uniqueness and coefficientwise calculation show
that $`m\mapsto(z_c(m))_c` is $`R_A^{(1)}`-linear. The split embeddings $`P_i\hookrightarrow
K_i^N` define a coordinate projector onto $`P\subseteq A^N`. Every fiberwise coordinate vector
is fixed by the corresponding fiber projector, so injectivity of $`\jmath_1` shows that
$`(z_c(m))_c` is fixed by the product projector. It therefore represents an element of
$`R_A^{(1)}\otimes_AP`, defining $`f_M`.

The forward transition relation in the preceding proof says precisely that $`f_M` commutes with
the descent isomorphisms on the chosen generators. By linearity and generation it commutes
everywhere, so it is a descent-datum morphism. Its fiber is $`\varepsilon_i^{-1}` by
construction. Finally, base change along the injective coefficientwise map remains injective on
the finite projective module underlying $`M`, and after that base change $`f_M` is the product
of the fiber trivializations. Hence $`f_M` itself is injective.
:::

# The inverse map and the equivalence

:::lem "lem:product_from_constant"
%%%
lean := [
  Novikov.Descent.Abstract.DescentDatum.dual,
  Novikov.Descent.Abstract.DescentDatum.doubleDualIso,
  Novikov.Descent.fiberDescentDatumDualIso,
  Novikov.Descent.productConstModuleDualFiberIsoOf,
  Novikov.Descent.productConstModuleFiberDualsDualIsoProduct,
  Novikov.Descent.fromConstantModule,
  Novikov.Descent.fromConstant,
  Novikov.Descent.fromConstant_fiber_inv
]
uses := [
  "def:descent_datum",
  "def:constant_descent_functor",
  "prop:vect_to_novikov_descent_fully_faithful",
  "lem:product_fiber_constants",
  "lem:product_to_constant"
]
%%%
*(The reverse comparison by duality)*

There is a morphism of descent data

$$`g_M\colon\operatorname{Const}(P)\longrightarrow M`

whose $`i`-th fiber is $`\varepsilon_i` under the natural identification of the fiber of
$`\operatorname{Const}(P)` with $`\operatorname{Const}(P_i)`.
:::

:::proof "lem:product_from_constant"
Apply {bpref "lem:product_to_constant"}[] to the dual datum $`M^\vee` and dualize the resulting
map. Base change commutes with descent duals, so the chosen constant module for the $`i`-th
fiber of $`M^\vee` is identified with $`P_i^\vee`; full faithfulness of constant descent makes
this identification compatible with the chosen fiber trivializations. Uniform boundedness gives

$$`\left(\prod_iP_i^\vee\right)^\vee\cong\prod_iP_i=P.`

Together with the double-dual isomorphism $`M\cong M^{\vee\vee}`, the dualized map therefore
has the displayed source and target; call it $`g_M`.

To identify its $`i`-th fiber, pair both it and $`\varepsilon_i` with an arbitrary functional
on $`P_i`. Under the dual/base-change identifications, a pure functional $`q\in P_i^\vee`
paired with $`p\in P_i` evaluates on both sides as $`q(p)`. Linearity extends the equality to
all base-change tensors, and finite projectivity makes the pairing nondegenerate. Thus the two
fiber maps agree. This is the fiberwise inverse characterization of $`g_M`.
:::

:::thm "thm:product_descent_is_constant"
%%%
lean := [
  Novikov.Descent.hom_ext_of_fiber_baseChange_toLinearMap_eq,
  Novikov.Descent.fromConstant_toConstant,
  Novikov.Descent.toConstant_fromConstant,
  Novikov.Descent.toConstantIso
]
uses := [
  "lem:product_fiber_constants",
  "lem:product_coordinate_lifting",
  "lem:product_to_constant",
  "lem:product_from_constant"
]
%%%
*(Product descent data are constant)*

Every real Novikov descent datum $`M` over a product of algebraically closed fields is
isomorphic to the constant datum on the finite projective $`A`-module $`P` of
{bpref "lem:product_fiber_constants"}[].
:::

:::proof "thm:product_descent_is_constant"
{bpref "lem:product_to_constant"}[] and {bpref "lem:product_from_constant"}[] identify the
fibers of $`f_M` and $`g_M` as $`\varepsilon_i^{-1}` and $`\varepsilon_i`. Hence $`f_M\circ
g_M` is the identity after every fiber base change. Morphisms between product descent data are
detected on all fibers, because the coefficientwise maps are injective and the underlying
modules are finite projective. Therefore

$$`f_M\circ g_M=\mathrm{id}_{\operatorname{Const}(P)}.`

Since $`f_M` is injective, composing this identity with $`f_M` also gives $`g_M\circ
f_M=\mathrm{id}_M`. Thus $`f_M` and $`g_M` define the required isomorphism.
:::

:::thm "thm:novikov_descent_equivalence_prod_algclosed"
%%%
lean := [
  Novikov.Descent.vectToNovikovDescent_isEquivalence_prod_algClosed,
  Novikov.Descent.vectToNovikovDescentEquivalenceProdAlgClosed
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
surjectivity is {bpref "thm:product_descent_is_constant"}[]: every datum is isomorphic to the
constant datum on the finite projective module $`P`.
:::
