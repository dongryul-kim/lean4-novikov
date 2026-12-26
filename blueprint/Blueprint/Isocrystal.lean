module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.Isocrystal.Abstract.Category
public import Novikov.Isocrystal.Abstract.Dual
public import Novikov.Isocrystal.Basic
public import Novikov.Isocrystal.Constant
public import Novikov.Isocrystal.Field
public import Novikov.Isocrystal.Field.Contraction
public import Novikov.Isocrystal.Field.Eigenvector
public import Novikov.Isocrystal.Injective
public import Novikov.Isocrystal.Lattice
public import Novikov.Series.Frobenius
public import Novikov.Series.Frobenius.Coordinate
public import Novikov.Series.Frobenius.Submodule
public import Novikov.Series.Frobenius.Substitute

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "Novikov isocrystals" =>
%%%
tag := "sec:novikov_isocrystals"
%%%

In this section we define Novikov isocrystals and prove some basic facts about them. Throughout
the discussion, we fix a real number $`\lambda > 1`.

# Novikov isocrystals

:::defn "def:coordinate_frobenius"
%%%
lean := [Novikov.coordinateFrobeniusRingHom]
uses := ["def:novikov_series", "thm:novikov_ring"]
%%%
*(Coordinate Frobenius)*

Let $`R` be a commutative ring, $`\iota` a finite index set, and $`j\in\iota` a coordinate. The
_coordinate Frobenius_ $`F_j \colon R((t_\iota^{\mathbb{R}})) \to R((t_\iota^{\mathbb{R}}))` is
the $`R`-algebra endomorphism of the multivariable Novikov ring that scales the $`j`-th
exponent by $`\lambda`: it sends $`t^d \mapsto t^{d'}` where $`d'_j = \lambda d_j` and $`d'_i =
d_i` for $`i \neq j`. It is a ring homomorphism, and an isomorphism whose inverse is the
coordinate Frobenius for $`1/\lambda`.
:::

:::lem "lem:coordinate_frobenius_substitute"
%%%
lean := [
  Novikov.coordinateFrobenius_comp_substitute_of_not_mem,
  Novikov.coordinateFrobenius_comp_substitute_of_injective
]
uses := ["def:coordinate_frobenius", "thm:novikov_substitute_functorial"]
%%%
*(Coordinate Frobenius and substitution)*

Let $`f\colon I\to J` be a map of finite variable sets and $`f_*` the corresponding
substitution on Novikov series with real exponents. For any $`\lambda>0`:

1. If $`j\notin f(I)`, then $`F_j\circ f_*=f_*`.
2. If $`f` is injective, then $`F_{f(i)}\circ f_*=f_*\circ F_i` for every $`i\in I`.
:::

:::proof "lem:coordinate_frobenius_substitute"
Substitution sends an exponent vector $`d` to the vector with $`j`-th coordinate
$`\sum_{k:\,f(k)=j}d_k`. An omitted coordinate is therefore zero and scaling it has no
effect. If $`f` is injective, the sum at $`f(i)` is just $`d_i`, so scaling that coordinate
has the same effect as scaling $`d_i` before substitution. In both cases the same terms
contribute to each coefficient on the two sides.
:::

:::lem "lem:coordinate_frobenius_fixed"
%%%
lean := [
  Novikov.coordinateFrobenius_fixed_vanish,
  Novikov.coordinateFrobenius_eq_self_iff_mem_range_substitute
]
uses := ["lem:coordinate_frobenius_substitute", "def:novikov_series"]
%%%
*(Fixed points of coordinate Frobenius)*

Suppose $`\lambda>1` and $`f\colon I\to J` is injective with image $`J\setminus\{j\}`.
A series is fixed by $`F_j` if and only if it lies in the image of $`f_*`.
:::

:::proof "lem:coordinate_frobenius_fixed"
The image is fixed by {bpref "lem:coordinate_frobenius_substitute"}[]. Conversely, in a
fixed series any nonzero coefficient at $`d` with $`d_j\ne 0` would recur at all vectors
obtained by replacing $`d_j` by $`\lambda^{-n}d_j` for $`n\ge 0`. These are distinct and
bounded in every positive weight, contradicting Novikov finiteness. Thus the support lies
in $`d_j=0`. Restricting to those exponents gives a series in the variables indexed by
$`I`: extend any positive weight on $`I` by weight one at $`j` to check finiteness.
Substitution recovers the original series.
:::

:::defn "def:frobenius"
%%%
lean := [Novikov.frobenius]
uses := ["def:novikov_series", "def:coordinate_frobenius"]
%%%
*(One-variable Frobenius)*

For an abelian group $`A`, the Frobenius endomorphism $`F \colon A((t^{\mathbb{R}})) \to
A((t^{\mathbb{R}}))` sends each $`a t^d` to $`a t^{\lambda d}`. It is the
one-variable case ($`\iota = \ast`) of the coordinate Frobenius of
{bpref "def:coordinate_frobenius"}[].
:::

:::thm "thm:frobenius_properties"
%%%
lean := [
  Novikov.frobeniusRingHom,
  Novikov.frobenius_continuous,
  Novikov.frobenius_iterate_eq,
  Novikov.RealNovikovSeries.minExponent_frobenius,
  Novikov.RealNovikovSeries.leadingCoeff_frobenius,
  Novikov.RealNovikovSeries.frobenius_truncLT,
  Novikov.frobenius_iterate_tendsto_zero,
  Novikov.frobenius_iterate_tendsto_const
]
uses := ["def:frobenius", "thm:novikov_ring", "lem:novikov_leading_terms", "thm:novikov_topology"]
%%%
*(The Frobenius is a continuous ring homomorphism)*

When $`A` is a ring, Frobenius is a continuous ring homomorphism. It multiplies the least
exponent and the truncation cutoff by $`\lambda` and preserves the leading coefficient.
For a series $`s` with nonnegative exponents, $`F^k(s)` converges to its constant term.
:::

:::proof "thm:frobenius_properties"
Scaling exponents commutes with their addition, so Frobenius preserves convolution. Moreover,
it sends the filtration subgroup $`F_D` into $`F_{\lambda D}`; this proves continuity with
respect to the standard neighborhood basis. Scaling preserves the order of the exponents,
which gives the leading term and truncation formulas. After subtracting the constant term,
$`s` belongs to $`F_\varepsilon` for some $`\varepsilon>0`. Its iterates then belong to
$`F_{\lambda^k\varepsilon}` and tend to zero.
:::

:::defn "def:novikov_isocrystal"
%%%
lean := [Novikov.NovikovIsocrystal]
uses := ["def:frobenius", "thm:novikov_ring", "thm:frobenius_properties"]
%%%
*(Definition 3.1: Novikov isocrystals)*

Let $`A` be a commutative ring. A _Novikov isocrystal_ over $`A` consists of

* a finite projective $`A((t^{\mathbb{R}}))`-module $`M`, and
* a $`F`-semilinear isomorphism $`F_M \colon M \to M`.
:::

:::lem "lem:novikov_isocrystal_category"
%%%
lean := [
  Novikov.NovikovIsocrystal.Hom,
  Novikov.Isocrystal.Abstract.SemilinearModule.instCategory,
  Novikov.Isocrystal.Abstract.SemilinearModule.instPreadditive,
  Novikov.NovikovIsocrystal.internalHom,
  Novikov.Isocrystal.Abstract.SemilinearModule.homAddEquivFixedSections,
  Novikov.Isocrystal.Abstract.SemilinearModule.doubleDualNatIso,
  Novikov.Isocrystal.Abstract.SemilinearModule.dualEquivalence
]
uses := ["def:novikov_isocrystal"]
%%%
*(The category of Novikov isocrystals)*

Novikov isocrystals over $`A` form a preadditive category with internal Hom. The morphisms
from $`M` to $`N` form the additive group of fixed sections of their internal Hom.
Linear duality gives an equivalence with the opposite category.
:::

:::proof "lem:novikov_isocrystal_category"
Given two isocrystals $`M` and $`N`, the module $`\operatorname{Hom}_{A((t^{\mathbb{R}}))}(M,
N)` is finite projective. Its Frobenius sends $`f` to $`F_N\circ f\circ F_M^{-1}`. Thus
$`f` is fixed exactly when $`F_N\circ f=f\circ F_M`, the compatibility required of a morphism.

Taking the scalar isocrystal as the target gives the dual $`M^\vee`. The conjugation formula
makes evaluation $`M\to M^{\vee\vee}` Frobenius-equivariant. This map is natural in $`M` and
is an isomorphism by finite projectivity, so duality is its own contravariant inverse.
:::

:::lem "lem:constant_isocrystal_internal_hom"
%%%
lean := [
  Novikov.NovikovIsocrystal.constantInternalHomIso,
  Novikov.NovikovIsocrystal.IsConstant.internalHom,
  Novikov.NovikovIsocrystal.constantDualIso,
  Novikov.NovikovIsocrystal.isConstant_dual_iff
]
uses := ["lem:novikov_isocrystal_category"]
%%%
*(Internal Hom and duality for constant isocrystals)*

Write $`R=A((t^{\mathbb{R}}))` and $`C(P)=R\otimes_A P` with Frobenius acting on the first
factor. An isocrystal is _constant_ if it is isomorphic to some $`C(P)` for a finite projective
$`A`-module $`P`. There is a canonical isomorphism

$$`C(\operatorname{Hom}_A(P,Q)) \cong \underline{\operatorname{Hom}}(C(P),C(Q)).`

Thus constant isocrystals are closed under internal Hom. Moreover, an isocrystal $`M` is
constant if and only if $`M^\vee` is constant.
:::

:::proof "lem:constant_isocrystal_internal_hom"
The map sends $`r\otimes f` to $`s\otimes p\mapsto rs\otimes f(p)`. It is an isomorphism
because $`P` is finite projective, and it intertwines Frobenius by the conjugation formula.
Taking $`Q=A` shows that the dual of a constant isocrystal is constant. Conversely, if
$`M^\vee` is constant, so is its dual, which is isomorphic to $`M` by
{bpref "lem:novikov_isocrystal_category"}[].
:::

:::thm "thm:vect_to_isoc_full_faith"
%%%
lean := [
  Novikov.NovikovIsocrystal.constantFixedSectionsEquiv,
  Novikov.NovikovIsocrystal.constantFunctor.fullyFaithful
]
uses := ["lem:novikov_isocrystal_category", "lem:constant_isocrystal_internal_hom"]
%%%
*(Proposition 3.3: full faithfulness of constant isocrystals)*

The functor $`\mathsf{Vect}(A)\to\mathsf{NovIsoc}(A)` sending a finite projective $`A`-module
$`M` to its constant isocrystal $`A((t^{\mathbb{R}}))\otimes_A M` is fully faithful. The map
$`m\mapsto 1\otimes m` identifies $`M` with the Frobenius-fixed submodule of this isocrystal.
:::

:::proof "thm:vect_to_isoc_full_faith"
The fixed subring of $`A((t^{\mathbb{R}}))` is $`A`: invariance of a series $`h` gives
$`h_d=h_{d/\lambda}` for every $`d`. A nonzero coefficient at $`d\ne 0` would force the
infinite orbit $`d,d/\lambda,d/\lambda^2,\ldots` into the support, contradicting Novikov
finiteness. Tensoring this equalizer with the finite projective, hence flat, module $`M`
preserves exactness and injectivity. The fixed tensors are therefore exactly $`1\otimes m`
for a unique $`m\in M`.

By {bpref "lem:novikov_isocrystal_category"}[], morphisms of constant isocrystals are fixed
sections of their internal Hom. By {bpref "lem:constant_isocrystal_internal_hom"}[], this
internal Hom is the constant extension of $`\operatorname{Hom}_A(M,N)`. Applying the preceding
identification to that module recovers each morphism uniquely as the scalar extension of an
$`A`-linear map.
:::

# Some lemmas

:::lem "lem:contraction_fixed_point"
%%%
lean := [
  Novikov.contractionOperator,
  Novikov.contractionOperator_estimate,
  Novikov.contractionOperator_fixed
]
uses := ["def:frobenius", "def:novikov_filtration", "thm:novikov_topology", "thm:novikov_field"]
%%%
*(A fixed point for the contraction operator)*

Let $`K` be a field, let $`a_0,\ldots,a_{n-1}\in K((t^{\mathbb{R}}))` lie in the zero
filtration, and let $`c\in K^\times`. Define

$$`g(x)=\sum_{i=0}^{n-1} c^{-(n-i)}F^{n-i}(x)F^{n-1-i}(a_i).`

If $`g(1)` lies in the zero filtration and has constant coefficient $`1`, then there is a
series $`b` such that $`g(b)=b` and $`b_0=1`.
:::

:::proof "lem:contraction_fixed_point"
The key estimate is

$$`x-y\in F_D,\quad D\geq0 \qquad\Longrightarrow\qquad g(x)-g(y)\in F_{\lambda D}.`

Each summand follows from the facts that $`F^k(F_D)\subseteq F_{\lambda^kD}`, that $`n-i\geq1`,
and that every $`a_i` and constant scalar lies in $`F_0`.

If $`g(1)=1`, take $`b=1`. Otherwise $`g(1)-1` has no terms of degree at most zero, so it
belongs to $`F_\varepsilon` for some $`\varepsilon>0`. Set $`b_j=g^j(1)`. Iterating the
estimate gives

$$`b_{j+1}-b_j\in F_{\lambda^j\varepsilon}.`

Since $`\lambda^j\varepsilon\to+\infty`, the sequence $`(b_j)` is Cauchy and converges by
completeness of the Novikov ring. The same estimate shows that $`g` is continuous, so the limit
$`b` satisfies $`g(b)=b`. Every $`b_j` has constant coefficient $`1`; convergence in the
filtration eventually identifies the degree-zero coefficients of $`b_j` and $`b`, so $`b_0=1`.
:::

:::lem "lem:fixed_point_gives_frobenius_eigenvector"
%%%
lean := [
  Novikov.bSeq,
  Novikov.bSeq_last_eq_contractionOperator,
  Novikov.exists_frobenius_eigenvector_of_fixed_point
]
uses := ["def:novikov_isocrystal", "lem:contraction_fixed_point"]
%%%
*(A contraction fixed point gives an eigenvector)*

Let $`M` be a Novikov isocrystal over an algebraically closed field $`K`. Suppose that
$`m\ne0`, that $`n\geq1`, and that $`m,F_Mm,\ldots,F_M^{n-1}m` are linearly independent with

$$`F_M^nm=\sum_{i=0}^{n-1}a_iF_M^im.`

Let $`c\in K^\times`, let $`g` be the contraction operator formed from the $`a_i` and $`c`, and
suppose that a nonzero series $`b` satisfies $`g(b)=b`. Then $`M` has a nonzero vector $`m'`
satisfying $`F_M(m')=c\,m'`.
:::

:::proof "lem:fixed_point_gives_frobenius_eigenvector"
Define a sequence of coefficient series by

$$`\beta_0=c^{-1}F(b)a_0, \qquad \beta_{k+1}=c^{-1}\bigl(F(\beta_k)+F(b)a_{k+1}\bigr).`

Expanding the recurrence shows that its last term is the contraction: $`\beta_{n-1}=g(b)=b`.
Hence

$$`m'=\sum_{i=0}^{n-1}\beta_iF_M^im`

is nonzero, because the iterates $`F_M^im` are linearly independent and the last coefficient is
$`b\ne0`. Apply $`F_M`, use semilinearity, substitute the relation for $`F_M^nm`, and use the
recurrence for the $`\beta_i`; all terms telescope to give $`F_M(m')=c\,m'`.
:::

:::thm "thm:frobenius_eigenvector"
%%%
lean := [Novikov.NovikovIsocrystal.exists_eigenvector]
uses := [
  "def:novikov_isocrystal",
  "thm:novikov_field",
  "lem:contraction_fixed_point",
  "lem:fixed_point_gives_frobenius_eigenvector"
]
%%%
*(Existence of a Frobenius eigenvector)*

Let $`K` be an algebraically closed field and $`M` a nonzero Novikov isocrystal over $`K`. Then
there exists a nonzero $`m \in M` and $`c \in K^\times` such that $`F_M(m) = c \cdot m`.
:::

:::proof "thm:frobenius_eigenvector"
Pick $`m_0\ne0` and choose the minimal $`n\geq1` for which the Frobenius iterates satisfy a
relation

$$`F_M^nm_0=\sum_{i=0}^{n-1}a_iF_M^im_0;`

the preceding iterates are linearly independent. Scale $`m_0` by a monomial $`t^r` so that the
resulting coefficients $`a'_i` lie in the zero filtration and at least one constant coefficient
$`\bar a_i` is nonzero. The polynomial $`p(X)=\sum_{i=0}^{n-1}\bar a_i X^{n-i}` is
nonconstant, so algebraic closedness supplies $`u` with $`p(u)=1`. Since $`p(0)=0`, we
can take $`c=u^{-1}\in K^\times`, giving

$$`c^n=\sum_{i=0}^{n-1}\bar a_i c^i.`

Form the contraction operator from the $`a'_i` and $`c`. Direct evaluation shows that $`g(1)`
lies in the zero filtration; the displayed polynomial identity says exactly that its constant
coefficient is $`1`. {bpref "lem:contraction_fixed_point"}[] therefore gives a fixed point $`b`
with $`b_0=1`, in particular $`b\ne0`. The scaled Frobenius iterates remain linearly
independent and satisfy the relation with coefficients $`a'_i`.
{bpref "lem:fixed_point_gives_frobenius_eigenvector"}[] now produces the required eigenvector.
:::

:::lem "lem:frobenius_limit"
%%%
lean := [Novikov.FrobeniusLimitHyp.eq_submoduleSeries]
uses := [
  "def:novikov_series",
  "def:frobenius",
  "def:novikov_filtration",
  "thm:novikov_topology",
  "thm:novikov_module"
]
%%%
*(Lemma 3.6: Frobenius-stable submodules are coefficientwise)*

Let $`A` be a commutative ring, $`M` an $`A`-module, and $`S \subseteq M((t^{\mathbb{R}}))` a
closed $`A`-submodule stable under $`F` and under multiplication by every monomial $`t^d`. Then
$`S = S_0((t^{\mathbb{R}}))` where $`S_0 = \{ m \in M \mid \text{the constant series } m \in S
\}`.
:::

:::proof "lem:frobenius_limit"
First isolate the coefficients of an element $`s\in S`. If $`d` is the least exponent in the
support of $`s`, then

$$`F^k(t^{-d}s)\longrightarrow s_d`

in the Novikov filtration topology: the exponent-zero term stays fixed and every other exponent
is multiplied by $`\lambda^k`. Stability under shifts and Frobenius, followed by closedness,
therefore puts the constant series $`s_d` in $`S`.

If some coefficient of $`s` did not give a constant series in $`S`, Novikov finiteness would
give a least such exponent $`d`. Every earlier coefficient gives a constant series in $`S`,
so shift-stability puts each of the finitely many earlier monomials in $`S`. Subtracting their
sum leaves a series in $`S` with least exponent $`d` and coefficient $`s_d`, contradicting the
least-exponent case. This proves $`S\subseteq S_0((t^{\mathbb{R}}))`.

Conversely, every finite monomial truncation of a series in $`S_0((t^{\mathbb{R}}))` lies in
$`S` by shift-stability. These truncations converge to the original series, so closedness gives
the reverse inclusion.
:::

:::thm "prop:injective_descent_of_constancy"
%%%
lean := [
  Novikov.NovikovIsocrystal.isConstant_of_isClosedEmbedding,
  Novikov.NovikovIsocrystal.IsConstant.of_baseChange
]
uses := [
  "def:novikov_isocrystal",
  "lem:frobenius_limit",
  "def:novikov_filtration",
  "thm:novikov_topology",
  "def:module_topology",
  "thm:module_topology_properties",
  "thm:projective_novikov_series",
  "thm:novikov_base_change",
  "def:frobenius",
  "thm:frobenius_properties",
  "thm:novikov_ring",
  "thm:novikov_module"
]
%%%
*(Proposition 3.7: injective descent of constancy)*

Let $`f \colon A \to B` be an injective ring homomorphism and $`M` a Novikov isocrystal over
$`A`. If the base change $`M_B=M\otimes_{A((t^{\mathbb{R}}))}B((t^{\mathbb{R}}))` is isomorphic
to a constant isocrystal over $`B`, then $`M` is itself isomorphic to a constant isocrystal
over $`A`.
:::

:::proof "prop:injective_descent_of_constancy"
Put $`R_A=A((t^{\mathbb{R}}))` and $`R_B=B((t^{\mathbb{R}}))`. The map $`R_A\to R_B` is
coefficientwise injective. Since the underlying $`R_A`-module of $`M` is finite projective, it
is a direct summand of a finite free module; the one-tensor map

$$`M\longrightarrow R_B\otimes_{R_A}M, \qquad m\longmapsto1\otimes m,`

is therefore a direct summand of the coordinatewise injection $`R_A^n\to R_B^n` and is
injective. This argument does not require $`R_B` to be flat over $`R_A`.

Through the assumed constant trivialization, this embeds $`M` in $`N_0((t^{\mathbb{R}}))`. The
coefficient map $`R_A\to R_B` is also a closed embedding for the filtration topologies. Finite
projectivity promotes the one-tensor map to a closed embedding for the module
topologies; the constant trivialization is a homeomorphism for those topologies. Thus the image
of $`M` is a closed $`A`-submodule, stable under Frobenius and every monomial shift.
{bpref "lem:frobenius_limit"}[] identifies it with $`M_0((t^{\mathbb{R}}))` for an
$`A`-submodule $`M_0\subseteq N_0`.

The resulting isomorphism $`M\cong M_0((t^{\mathbb{R}}))` makes the latter finite projective
over $`R_A`. Its module topology and its filtration topology are both induced by the same
embedding into $`N_0((t^{\mathbb{R}}))`, so they agree.
{bpref "thm:projective_novikov_series"}[] now shows that $`M_0` is finite projective over $`A`.
Frobenius acts coefficientwise under the isomorphism, so it identifies $`M` with the constant
isocrystal on $`M_0`.
:::

:::thm "prop:lattice_isocrystal"
%%%
lean := [Novikov.NovikovIsocrystal.Lattice.isConstant]
uses := [
  "def:novikov_isocrystal",
  "prop:novikov_power_series_units",
  "lem:frobenius_limit",
  "def:novikov_filtration",
  "thm:novikov_topology",
  "def:module_topology",
  "thm:module_topology_properties",
  "lem:projective_of_novikov_series",
  "lem:novikov_exact",
  "thm:novikov_base_change",
  "def:frobenius",
  "thm:frobenius_properties",
  "thm:novikov_ring",
  "thm:novikov_module"
]
%%%
*(Proposition 3.8: a contracting lattice makes an isocrystal constant)*

Let $`P \subseteq A((t^{\mathbb{R}}))` be the filtration-zero subring and let $`M` be a Novikov
isocrystal over a commutative ring $`A`. Suppose that $`L \subseteq M` is a finitely generated
$`P`-submodule whose $`A((t^{\mathbb{R}}))`-span is $`M`. If for every $`m \in L` there is some
$`\varepsilon>0` such that

$$`F_M(m)-m \in t^\varepsilon L,`

then $`M` is isomorphic to a constant Novikov isocrystal.
:::

:::proof "prop:lattice_isocrystal"
A split finite-free presentation of $`M` shows that the shifts $`t^dL`, $`d\in\mathbb{R}`, form
a neighborhood basis of zero for the module topology. Frobenius sends differences in $`t^dL`
into $`t^{\lambda d}L`. Consequently, the Frobenius orbit of every lattice element converges to
a fixed element congruent to it modulo the ideal of positive-degree power series. By
{bpref "prop:novikov_power_series_units"}[], this ideal lies in the Jacobson radical of $`P`,
so Nakayama's lemma corrects a finite generating family of $`L` to a finite Frobenius-fixed
generating family.

The corrected generators define a Frobenius-compatible surjection
$`(A^n)((t^{\mathbb{R}}))\twoheadrightarrow M`. Its kernel is closed and stable under Frobenius
and every monomial shift, so {bpref "lem:frobenius_limit"}[] identifies it with
$`K_0((t^{\mathbb{R}}))` for an $`A`-submodule $`K_0\subseteq A^n`.

Set $`N_0=A^n/K_0`. By {bpref "lem:novikov_exact"}[], $`N_0((t^{\mathbb{R}}))` is isomorphic
to $`M`, compatibly with Frobenius. Thus its series module is projective, and
{bpref "lem:projective_of_novikov_series"}[] makes $`N_0` projective over $`A`. It is already
finitely generated as a quotient of $`A^n`. By {bpref "thm:novikov_base_change"}[], the
identification is therefore an isomorphism from the constant isocrystal on $`N_0` to $`M`.
:::
