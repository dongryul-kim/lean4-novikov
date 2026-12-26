module

public import Verso
public import VersoManual
public import VersoBlueprint
public import Blueprint.Statements
public import Novikov.Descent.Abstract.Basic
public import Novikov.Descent.Abstract.Category
public import Novikov.Descent.Abstract.CosimplicialRing
public import Novikov.Descent.Abstract.Constant
public import Novikov.Descent.Abstract.Effectiveness
public import Novikov.Descent.Abstract.FullFaithful
public import Novikov.Descent.Abstract.InternalHom
public import Novikov.Descent.Abstract.Recovery
public import Novikov.Descent.Abstract.RightAction
public import Novikov.Descent.Abstract.StructureSheaf
public import Novikov.Descent.Basic
public import Novikov.Descent.Constant
public import Novikov.Descent.FullFaithful
public import Novikov.Descent.Isocrystal
public import Novikov.Descent.Isocrystal.DescendedFrobenius
public import Novikov.Descent.Isocrystal.FaceEqualizer
public import Novikov.Descent.Isocrystal.FaceFrobenius
public import Novikov.Descent.Isocrystal.PullbackFrobenius
public import Novikov.Descent.Recovery.Diagram
public import Novikov.Descent.Recovery.RingEqualizer

open Verso.Genre
open Verso.Genre.Manual
open Informal

open Blueprint

#doc (Manual) "Novikov descent" =>
%%%
tag := "sec:novikov_descent"
%%%

We now define Novikov descent data and prove that the constant-descent functor is fully
faithful. For real exponents we then construct a fully faithful comparison from descent data to
Novikov isocrystals. Essential surjectivity of the constant-descent functor is established in
the subsequent sections.

# Abstract descent data

:::defn "def:cosimplicial_ring"
%%%
lean := [Novikov.Descent.Abstract.CosimplicialRing]
uses := []
%%%
*(Cosimplicial rings)*

A _cosimplicial ring_ (truncated to levels $`1`–$`3`) consists of three commutative rings
$`R_1, R_2, R_3` with face maps $`\pi_1^\ast, \pi_2^\ast \colon R_1 \to R_2` and
$`\pi_{12}^\ast, \pi_{13}^\ast, \pi_{23}^\ast \colon R_2 \to R_3`, whose six composites
$`R_1\to R_3` are identified in pairs by the three cosimplicial identities

$$`\pi_{13}^\ast\pi_1^\ast=\pi_{12}^\ast\pi_1^\ast,\qquad
\pi_{12}^\ast\pi_2^\ast=\pi_{23}^\ast\pi_1^\ast,\qquad
\pi_{13}^\ast\pi_2^\ast=\pi_{23}^\ast\pi_2^\ast.`

We denote these three common composites by

$$`\rho_1^\ast=\pi_{13}^\ast\pi_1^\ast=\pi_{12}^\ast\pi_1^\ast, \quad
\rho_2^\ast=\pi_{12}^\ast\pi_2^\ast=\pi_{23}^\ast\pi_1^\ast, \quad
\rho_3^\ast=\pi_{13}^\ast\pi_2^\ast=\pi_{23}^\ast\pi_2^\ast.`

For a ring homomorphism $`\pi^\ast \colon R \to S`, we write $`\pi^\ast M = S \otimes_{R,
\pi^\ast} M` for the base change of an $`R`-module $`M`.
:::

:::defn "def:descent_datum"
%%%
lean := [
  Novikov.Descent.Abstract.DescentDatum,
  Novikov.Descent.Abstract.DescentDatum.Hom,
  Novikov.Descent.Abstract.DescentDatum.instCategory,
  Novikov.Descent.Abstract.DescentDatum.internalHom,
  Novikov.Descent.Abstract.DescentDatum.fixedSections,
  Novikov.Descent.Abstract.DescentDatum.forgetDescent,
  Novikov.Descent.Abstract.DescentDatum.fixedSectionsFunctor,
  Novikov.Descent.Abstract.DescentDatum.homAddEquivFixedSections
]
uses := ["def:cosimplicial_ring"]
%%%
*(Abstract descent data)*

A _descent datum_ over a cosimplicial ring $`C` is a finite projective $`R_1`-module $`M` with
an $`R_2`-linear isomorphism $`\varphi \colon \pi_1^\ast M \xrightarrow{\sim} \pi_2^\ast M`
satisfying the cocycle condition $`\pi_{23}^\ast\varphi \circ \pi_{12}^\ast\varphi =
\pi_{13}^\ast\varphi`. Morphisms are $`R_1`-linear maps commuting with $`\varphi` after base
change; they form a category with an internal Hom.

The _fixed sections_ of $`M` are the elements $`m` satisfying
$`\varphi(1\otimes m)=1\otimes m`. They form an additive subgroup of $`M`.
A linear map $`M\to N` is a morphism of descent data exactly when it is a fixed section of
$`\underline{\operatorname{Hom}}(M,N)`.
:::

:::lem "lem:structure_sheaf_fixed_sections"
%%%
lean := [
  Novikov.Descent.Abstract.structureSheaf,
  Novikov.Descent.Abstract.structureSheaf_delta_one,
  Novikov.Descent.Abstract.DescentDatum.homStructureSheafEquivFixedSections,
  Novikov.Descent.Abstract.DescentDatum.homStructureSheafEquivFixedSections_naturality
]
uses := ["def:descent_datum"]
%%%
*(The structure sheaf represents fixed sections)*

Let $`\mathcal O` be $`R_1` with the canonical identification of both pullbacks with $`R_2`.
Evaluation at $`1` identifies morphisms $`\mathcal O\to M` with fixed sections of $`M`,
naturally in $`M`.
:::

:::proof "lem:structure_sheaf_fixed_sections"
The two pullbacks of $`1` agree, so its image under a morphism is fixed. Conversely a fixed
section $`m` gives the linear map $`r\mapsto rm`. The descent square for this map holds on the
generator $`1\otimes 1` and hence everywhere. Postcomposition acts on the section by the
underlying linear map.
:::

:::defn "def:extended_cosimplicial_ring"
%%%
lean := [Novikov.Descent.Abstract.ExtendedCosimplicialRing]
uses := ["def:cosimplicial_ring"]
%%%
*(Extended cosimplicial rings)*

An _extended cosimplicial ring_ adds a ring $`R_0` and $`\pi_0^\ast \colon R_0 \to R_1` with
$`\pi_1^\ast\pi_0^\ast = \pi_2^\ast\pi_0^\ast`.
:::

:::defn "def:constant_descent_datum"
%%%
lean := [Novikov.Descent.Abstract.DescentDatum.constant]
uses := ["def:extended_cosimplicial_ring", "def:descent_datum"]
%%%
*(Constant descent data)*

For a finite projective $`R_0`-module $`M`, the _constant descent datum_
$`\operatorname{Const}(M)` has underlying $`R_1`-module $`R_1 \otimes_{R_0} M`, with $`\varphi`
the composition of associativity isomorphisms $`\pi_1^\ast(R_1 \otimes_{R_0} M) \cong R_2
\otimes_{R_0} M \cong \pi_2^\ast(R_1 \otimes_{R_0} M)` via $`\pi_1^\ast\pi_0^\ast =
\pi_2^\ast\pi_0^\ast`.
:::

:::defn "def:constant_descent_functor"
%%%
lean := [
  Novikov.Descent.Abstract.DescentDatum.constantFunctor,
  Novikov.Descent.Abstract.DescentDatum.constantInternalHomIso,
  Novikov.Descent.Abstract.DescentDatum.constantInternalHomNatIso
]
uses := ["def:constant_descent_datum"]
%%%
*(The constant descent functor)*

This defines a functor $`\operatorname{Const} \colon \mathsf{Vect}(R_0) \to \mathsf{Desc}(E)`.
It preserves internal Hom: $`\underline{\operatorname{Hom}}(\operatorname{Const}(M),
\operatorname{Const}(N)) \cong \operatorname{Const}(\operatorname{Hom}_{R_0}(M, N))`.
:::

:::lem "lem:constant_descent_fixed_sections"
%%%
lean := [
  Novikov.Descent.Abstract.DescentDatum.fixedSectionsSubmodule,
  Novikov.Descent.Abstract.DescentDatum.fixedSectionsModuleFunctor,
  Novikov.Descent.Abstract.DescentDatum.homOfFixedSections,
  Novikov.Descent.Abstract.DescentDatum.homEquivFixedSections,
  Novikov.Descent.Abstract.DescentDatum.homEquivFixedSections_naturality_left,
  Novikov.Descent.Abstract.DescentDatum.homEquivFixedSections_naturality_right,
  Novikov.Descent.Abstract.DescentDatum.fixedSectionsEval
]
uses := ["def:constant_descent_functor", "lem:structure_sheaf_fixed_sections"]
%%%
*(Maps from constant descent data)*

Let $`X` be a descent datum and $`P` a finite projective $`R_0`-module. Writing $`X^{\mathrm{fix}}`
for the fixed sections, there is a natural isomorphism

$$`\operatorname{Hom}_{\mathsf{Desc}(E)}(\operatorname{Const}(P),X)
\cong \operatorname{Hom}_{R_0}(P,X^{\mathrm{fix}}).`

When $`X^{\mathrm{fix}}` is finite projective, its identity map corresponds to the evaluation
map $`\operatorname{Const}(X^{\mathrm{fix}})\to X`.
:::

:::proof "lem:constant_descent_fixed_sections"
The two faces agree on $`R_0`, so fixed sections form an $`R_0`-module. Each $`1\otimes p`
is fixed in $`\operatorname{Const}(P)` and thus defines a map from $`\mathcal O` by
{bpref "lem:structure_sheaf_fixed_sections"}[]. Composing with a descent morphism $`g` to $`X`
gives the fixed section $`g(1\otimes p)`, which depends $`R_0`-linearly on $`p`. Conversely, a
linear map $`f` into fixed sections extends uniquely by $`r\otimes p\mapsto r f(p)`. To check
compatibility with descent, it suffices to test $`1\otimes(1\otimes p)` in the first pullback,
where it is precisely the fixed-section condition on $`f(p)`. Precomposition acts on $`p`
and postcomposition acts on $`f(p)`, proving naturality in both variables.
:::

:::thm "thm:constant_descent_fully_faithful"
%%%
lean := [
  Novikov.Descent.Abstract.equalizerRingHom,
  Novikov.Descent.Abstract.DescentDatum.constantFixedSectionsEquiv,
  Novikov.Descent.Abstract.DescentDatum.constantHomEquiv,
  Novikov.Descent.Abstract.DescentDatum.constantFunctor.fullyFaithful
]
uses := ["lem:constant_descent_fixed_sections"]
%%%
*(Abstract constant descent is fully faithful)*

If the natural map $`R_0 \to \operatorname{eq}(\pi_1^\ast, \pi_2^\ast)` is bijective, then
$`\operatorname{Const}` is fully faithful.
:::

:::proof "thm:constant_descent_fully_faithful"
The equalizer hypothesis says that

$$`0\longrightarrow R_0\longrightarrow R_1 \xrightarrow{\,\pi_1^\ast-\pi_2^\ast\,}R_2`

is exact at $`R_0` and $`R_1`. Tensoring with any finite projective, hence flat, module $`P`
preserves this exactness. The kernel at $`R_1\otimes_{R_0}P` is precisely the module of fixed
sections of $`\operatorname{Const}(P)`, so $`p\mapsto 1\otimes p` identifies $`P` with it.

Apply {bpref "lem:constant_descent_fixed_sections"}[] to $`X=\operatorname{Const}(N)` and
use the identification above for $`P=N`. A morphism from $`\operatorname{Const}(M)` to
$`\operatorname{Const}(N)` is therefore the base change of a unique linear map $`M\to N`.
:::

# Novikov descent data

:::defn "def:novikov_descent_datum"
%%%
lean := [
  Novikov.Descent.novikovCosimplicialRing,
  Novikov.Descent.novikovExtendedCosimplicialRing,
  Novikov.Descent.NovikovDescentDatum
]
uses := [
  "def:cosimplicial_ring",
  "def:novikov_series",
  "def:novikov_substitute",
  "thm:novikov_ring",
  "thm:novikov_substitute_functorial"
]
%%%
*(Definition 2.9: Novikov descent data)*

Let $`A` be a commutative ring and $`\Gamma \subseteq \mathbb{R}` an additive submonoid. The
_Novikov cosimplicial ring_ has $`R_1 = A((t^\Gamma))`, $`R_2 = A((t^\Gamma, u^\Gamma))`, $`R_3
= A((t^\Gamma, u^\Gamma, v^\Gamma))`, with face maps given by the substitutions

$$`\pi_1^\ast(t)=t,\qquad \pi_2^\ast(t)=u,`

and

$$`\pi_{12}^\ast(t,u)=(t,u),\qquad \pi_{13}^\ast(t,u)=(t,v),\qquad \pi_{23}^\ast(t,u)=(u,v).`

The extended version sets $`R_0=A` and takes $`\pi_0^\ast\colon A\to A((t^\Gamma))` to be the
inclusion as constant series. A _Novikov descent datum_ is a descent datum over this
cosimplicial ring.
:::

:::lem "lem:novikov_equalizer"
%%%
lean := [
  Novikov.Descent.novikovCosimplicialRing_equalizer,
  Novikov.Descent.novikovExtendedCosimplicialRing_equalizer_bijective
]
uses := ["def:novikov_descent_datum"]
%%%
*(The Novikov equalizer)*

The equalizer of $`\pi_1^\ast, \pi_2^\ast \colon A((t^\Gamma)) \to A((t^\Gamma, u^\Gamma))` is
exactly the constant series $`A`. Hence $`A \to \operatorname{eq}(\pi_1^\ast, \pi_2^\ast)` is
bijective.
:::

:::proof "lem:novikov_equalizer"
If $`f(t) \in A((t^\Gamma))` satisfies $`f(t) = f(u)` in $`A((t^\Gamma, u^\Gamma))`, evaluate
at the exponent $`(d, 0)`: the left side gives the $`d`-coefficient of $`f`, while the right
side gives the $`d`-coefficient of the series whose only variable is $`u`, hence $`0` for $`d
\neq 0`. Thus all coefficients of $`f` vanish except possibly the constant term, so $`f \in A`.
:::

:::prop "prop:vect_to_novikov_descent_fully_faithful"
%%%
lean := [Novikov.Descent.vectToNovikovDescentFullyFaithful]
uses := [
  "def:novikov_descent_datum",
  "thm:constant_descent_fully_faithful",
  "lem:novikov_equalizer"
]
%%%
*(Proposition 2.12: full faithfulness of constant Novikov descent)*

The constant-descent functor $`\mathsf{Vect}(A) \to \mathsf{NovDD}(A, \Gamma)` is fully
faithful.
:::

:::proof "prop:vect_to_novikov_descent_fully_faithful"
The equalizer hypothesis of {bpref "thm:constant_descent_fully_faithful"}[] is satisfied by
{bpref "lem:novikov_equalizer"}[].
:::

# Isocrystal from a descent datum

We first prove a splitting for any exponent monoid $`\Gamma`. We then take
$`\Gamma=\mathbb{R}` and $`\lambda>1` to construct a functor
$`\mathsf{NovDD}(A) \to \mathsf{NovIsoc}(A)` for every commutative ring $`A`.

:::lem "lem:pi2_module_equalizer"
%%%
lean := [
  Novikov.Descent.Abstract.CosimplicialRing.SplitSecondFace.equalizer,
  Novikov.Descent.novikovSplitSecondFace,
  Novikov.Descent.mem_range_secondFaceUnit_iff,
  Novikov.Descent.realEffectiveSecondFace,
  Novikov.Descent.realEffectiveSecondFaceEqualizer
]
uses := ["def:novikov_descent_datum", "thm:novikov_substitute_functorial"]
%%%
*(The second-face module equalizer)*

For any $`A((t^\Gamma))`-module $`M`, the diagram

$$`M \xrightarrow{\pi_2^\ast} \pi_2^\ast M
\overset{\pi_{13}^\ast}{\underset{\pi_{23}^\ast}{\rightrightarrows}} \rho_3^\ast M`

is an equalizer: every $`x \in \pi_2^\ast M` with $`\pi_{13}^\ast x = \pi_{23}^\ast x` equals
$`1 \otimes m` for a unique $`m \in M`.
:::

:::proof "lem:pi2_module_equalizer"
Let $`r\colon R_2\to R_1` substitute $`(t,t)` and $`s\colon R_3\to R_2` substitute
$`(t,u,u)`. By {bpref "thm:novikov_substitute_functorial"}[],

$$`r\pi_2^\ast=1,\qquad s\pi_{13}^\ast=1,\qquad s\pi_{23}^\ast=\pi_2^\ast r.`

These identities persist after tensoring with $`M`. Thus $`r` splits the unit, and applying
$`s` to the equalizer condition gives $`x=1\otimes r(x)`. Conversely both extensions of
$`1\otimes m` are $`1\otimes m`. No flatness is needed.
:::

:::defn "def:face_frobenius"
%%%
lean := [
  Novikov.Descent.F2,
  Novikov.Descent.F3,
  Novikov.Descent.F2Equiv_fixes_π₁,
  Novikov.Descent.F2Equiv_intertwines_π₂,
  Novikov.Descent.F3Equiv_fixes_π₁₂,
  Novikov.Descent.F3Equiv_intertwines_π₁₃,
  Novikov.Descent.F3Equiv_intertwines_π₂₃
]
uses := [
  "def:novikov_descent_datum",
  "def:coordinate_frobenius",
  "def:frobenius",
  "lem:coordinate_frobenius_substitute"
]
%%%
*(Face Frobenius maps)*

Let $`F_2` and $`F_3` be the coordinate Frobenius automorphisms of $`R_2` and $`R_3`
that scale the last variable, sending $`u\mapsto u^\lambda` and $`v\mapsto v^\lambda`,
respectively, and fixing the other variables. By {bpref "lem:coordinate_frobenius_substitute"}[],
the faces omitting the last variable satisfy

$$`F_2\circ\pi_1^\ast=\pi_1^\ast,\qquad F_3\circ\pi_{12}^\ast=\pi_{12}^\ast.`

The remaining faces carry the last variable to the last variable, so

$$`F_2\circ\pi_2^\ast=\pi_2^\ast\circ F,\qquad
F_3\circ\pi_{i3}^\ast=\pi_{i3}^\ast\circ F_2\quad(i=1,2).`
:::

:::defn "def:face_frobenius_action"
%%%
lean := [Novikov.Descent.FM2, Novikov.Descent.FM3]
uses := ["def:face_frobenius", "def:descent_datum"]
%%%
*(Frobenius actions on face pullbacks)*

For $`(M, \varphi) \in \mathsf{NovDD}(A)`, the $`F_2`-semilinear bijection $`F_{M,2} = \varphi
\circ (\mathrm{id}_M \otimes F_2) \circ \varphi^{-1}` on $`\pi_2^\ast M`, and the
$`F_3`-semilinear bijection $`F_{M,3} = \pi_{13}^\ast\varphi \circ (\mathrm{id}_M \otimes F_3)
\circ (\pi_{13}^\ast\varphi)^{-1}` on $`\rho_3^\ast M`.
:::

:::lem "lem:fm3_cocycle"
%%%
lean := [
  Novikov.Descent.Abstract.CosimplicialRing.RightAction.action₃₁₃_eq_action₃₂₃,
  Novikov.Descent.FM3_apply
]
uses := ["def:face_frobenius_action", "def:descent_datum"]
%%%
*(Cocycle invariance of the three-variable Frobenius)*

$`F_{M,3}` admits the equivalent description via $`\pi_{23}^\ast\varphi` in place of
$`\pi_{13}^\ast\varphi`.
:::

:::proof "lem:fm3_cocycle"
Rewrite $`\pi_{13}^\ast\varphi = \pi_{23}^\ast\varphi \circ \pi_{12}^\ast\varphi` by the
cocycle condition and slide $`\mathrm{id}_M \otimes F_3` across $`\pi_{12}^\ast\varphi`, using
that $`F_3` fixes $`\pi_{12}^\ast`.
:::

:::thm "thm:descent_frobenius"
%%%
lean := [
  Novikov.Descent.Abstract.CosimplicialRing.EffectiveSecondFaceEqualizer.equiv,
  Novikov.Descent.Abstract.CosimplicialRing.RightAction.action₂_mem_equalizer_iff,
  Novikov.Descent.Abstract.CosimplicialRing.RightAction.descendedAction,
  Novikov.Descent.descentFrobenius
]
uses := ["lem:pi2_module_equalizer", "def:face_frobenius_action", "lem:fm3_cocycle"]
%%%
*(The descended Frobenius)*

Write $`\iota_2(m)=1\otimes m`. The face maps intertwine $`F_{M,2}` and $`F_{M,3}`, so there is
a unique map $`F_M` making the diagram

$$`\begin{array}{ccccc} M & \xrightarrow{\iota_2} & \pi_2^\ast M &
\overset{\pi_{13}^\ast}{\underset{\pi_{23}^\ast}{\rightrightarrows}} & \rho_3^\ast M \\
{\scriptstyle F_M}\!\downarrow && {\scriptstyle F_{M,2}}\!\downarrow && {\scriptstyle
F_{M,3}}\!\downarrow \\ M & \xrightarrow{\iota_2} & \pi_2^\ast M &
\overset{\pi_{13}^\ast}{\underset{\pi_{23}^\ast}{\rightrightarrows}} & \rho_3^\ast M
\end{array}`

commute. This map is an $`F`-semilinear bijection $`F_M\colon M\to M`.
:::

:::proof "thm:descent_frobenius"
The two face images of $`F_{M,2}(x)` are obtained by applying $`F_{M,3}` to those of $`x`.
Since $`F_{M,3}` is injective, the new images agree exactly when the original ones do.
Thus $`F_{M,2}` restricts to a bijection of the equalizer. Transporting it along the bijection
of {bpref "lem:pi2_module_equalizer"}[] gives the unique bijection $`F_M` satisfying

$$`F_{M,2}(1\otimes m)=1\otimes F_M(m).`

Additivity and $`F`-semilinearity follow by applying the injective one-tensor map to the
corresponding identities.
:::

:::thm "thm:descent_to_isocrystal"
%%%
lean := [Novikov.Descent.descentToIsocrystal]
uses := [
  "thm:descent_frobenius",
  "lem:pi2_module_equalizer",
  "def:novikov_isocrystal",
  "lem:novikov_isocrystal_category"
]
%%%
*(The descent-to-isocrystal functor)*

The assignment $`(M, \varphi) \mapsto (M, F_M)` defines a functor $`\mathsf{NovDD}(A) \to
\mathsf{NovIsoc}(A)`.
:::

:::proof "thm:descent_to_isocrystal"
Objects go to $`(M, F_M)` via {bpref "thm:descent_frobenius"}[]; a morphism goes to its
underlying $`A((t^{\mathbb{R}}))`-linear map, which commutes with $`F_M` by uniqueness in
{bpref "lem:pi2_module_equalizer"}[]. Identities and composites are preserved because the
underlying maps are.
:::

:::prop "prop:descent_isoc_constant_compat"
%%%
lean := [
  Novikov.Descent.descentToIsocrystalCompVectToNovikovDescentIso,
  Novikov.Descent.descentToIsocrystalVectToNovikovDescentObjIso
]
uses := [
  "thm:descent_to_isocrystal",
  "def:constant_descent_functor",
  "thm:vect_to_isoc_full_faith"
]
%%%
*(Constant descent gives constant isocrystals)*

For a finite projective $`A`-module $`P`, the isocrystal associated to the constant Novikov
descent datum on $`P` ({bpref "thm:descent_to_isocrystal"}[]) is naturally isomorphic to the
constant Novikov isocrystal on $`P`.
:::

:::proof "prop:descent_isoc_constant_compat"
Objectwise both functors give $`A((t^{\mathbb{R}})) \otimes_A P`, on which the descended
Frobenius $`F_M = F \otimes \mathrm{id}` is the Frobenius of the constant isocrystal on $`P`;
the comparison map is thus an isomorphism. (The base-change and global $`A`-algebra structures
on $`A((t^{\mathbb{R}}))` are only propositionally equal, but that suffices to identify the two
tensors.) Naturality holds on pure tensors.
:::

# Full faithfulness of the descent-to-isocrystal functor

:::lem "lem:recovery_diagram"
%%%
lean := [
  Novikov.Descent.F2_eq_self_iff_mem_range_π₁,
  Novikov.Descent.F3_eq_self_iff_mem_range_π₁₂,
  Novikov.Descent.recoveryDiagram,
  Novikov.Descent.RecoveryDiagram
]
uses := [
  "def:novikov_descent_datum",
  "def:face_frobenius_action",
  "lem:fm3_cocycle",
  "lem:coordinate_frobenius_fixed"
]
%%%
*(Lemma 4.1: recovering descent data from Frobenius)*

For a real Novikov descent datum $`(M,\varphi)`, put

$$`j_M=\varphi\circ\pi_1^\ast\colon M\to\pi_2^\ast M, \qquad
k_M=\pi_{23}^\ast\varphi\circ\pi_{12}^\ast \colon\pi_2^\ast M\to\rho_3^\ast M.`

Then the diagram

$$`\begin{array}{ccccc} M & \xrightarrow{j_M} & \pi_2^\ast M &
\overset{\mathrm{id}}{\underset{F_{M,2}}{\rightrightarrows}} & \pi_2^\ast M \\ {\scriptstyle
j_M}\!\downarrow && {\scriptstyle\pi_{13}^\ast}\!\downarrow &&
{\scriptstyle\pi_{13}^\ast}\!\downarrow \\ \pi_2^\ast M & \xrightarrow{k_M} & \rho_3^\ast M &
\overset{\mathrm{id}}{\underset{F_{M,3}}{\rightrightarrows}} & \rho_3^\ast M \end{array}`

commutes, and both rows are equalizers. Equivalently, every $`F_{M,2}`-fixed element is
$`j_M(m)` for a unique $`m\in M`, and every $`F_{M,3}`-fixed element is $`k_M(x)` for a unique
$`x\in\pi_2^\ast M`.
:::

:::proof "lem:recovery_diagram"
The left square is the cocycle condition. The square involving the identity maps is immediate,
and the other right square is the compatibility of $`F_{M,2}` and $`F_{M,3}` from
{bpref "lem:fm3_cocycle"}[].

By {bpref "lem:coordinate_frobenius_fixed"}[], the fixed rings of $`F_2` and $`F_3` are the
images of $`\pi_1^\ast` and $`\pi_{12}^\ast`, respectively. Both inclusions split by merging
the last two variables. Tensoring over $`R_1` with the flat module $`M` preserves both
equalizers. Conjugating by $`\varphi` in the top row and by $`\pi_{23}^\ast\varphi` in the
bottom row gives the two equalizers in the diagram.
:::

:::lem "lem:isocrystal_maps_preserve_descent"
%%%
lean := [
  Novikov.Descent.Abstract.DescentDatum.recoverBottomMap_naturality_of_mem_range_delta,
  Novikov.Descent.Abstract.DescentDatum.commute_φ_of_mem_range_delta,
  Novikov.Descent.Abstract.CosimplicialRing.RightAction.commute_φ_of_commute_descendedAction,
  Novikov.Descent.commute_φ_of_commute_frobenius
]
uses := ["lem:recovery_diagram", "thm:descent_frobenius"]
%%%
*(Isocrystal morphisms preserve descent data)*

Let $`(M, \varphi_M), (N, \varphi_N) \in \mathsf{NovDD}(A)` and let $`f \colon M \to N` be
$`A((t^{\mathbb{R}}))`-linear with $`f \circ F_M = F_N \circ f`. Then $`\pi_2^\ast f \circ
\varphi_M = \varphi_N \circ \pi_1^\ast f`, i.e. $`f` is a descent-datum morphism.
:::

:::proof "lem:isocrystal_maps_preserve_descent"
Write $`j_M,k_M` and $`j_N,k_N` for the two equalizer inclusions in
{bpref "lem:recovery_diagram"}[], and write $`B_2(f)` and $`B_3(f)` for scalar extension of
$`f` to levels two and three. Frobenius compatibility of $`f` implies that $`B_2(f)j_M(m)` is
fixed by $`F_{N,2}`. On such fixed points $`k_N` agrees with $`\pi_{13}^\ast`, by the top
equalizer and the left square. Hence

$$`k_N B_2(f)j_M=\pi_{13}^\ast B_2(f)j_M=B_3(f)\pi_{13}^\ast j_M=B_3(f)k_Mj_M.`

Since $`j_M(M)` generates $`\pi_2^\ast M`, the two $`\pi_{12}`-semilinear maps
$`k_N B_2(f)` and $`B_3(f)k_M` agree everywhere. For each $`m`, choose a
preimage $`n` of $`B_2(f)j_M(m)` under $`j_N`. Applying the equality to $`1\otimes m` gives

$$`k_N(1\otimes f(m))=\pi_{23}^\ast B_2(f)j_M(m)=\pi_{23}^\ast j_N(n)=k_N(1\otimes n).`

Both $`k_N` and the one-tensor map along $`\pi_2^\ast` are injective. Thus $`n=f(m)`.
Expanding $`j_N(f(m))=B_2(f)j_M(m)` gives

$$`\pi_2^\ast f\circ\varphi_M =\varphi_N\circ\pi_1^\ast f,`

first on pure tensors and then everywhere by linearity.
:::

:::prop "prop:descent_to_isoc_fully_faithful"
%%%
lean := [
  Novikov.Descent.Abstract.CosimplicialRing.RightAction.fullyFaithful,
  Novikov.Descent.descentToIsocrystalFullyFaithful
]
uses := ["thm:descent_to_isocrystal", "lem:isocrystal_maps_preserve_descent"]
%%%
*(Proposition 4.2: full faithfulness of descent to isocrystals)*

For every commutative ring $`A`, the functor $`\mathsf{NovDD}(A) \to \mathsf{NovIsoc}(A)` of
{bpref "thm:descent_to_isocrystal"}[] is fully faithful.
:::

:::proof "prop:descent_to_isoc_fully_faithful"
Faithfulness is immediate: the functor sends a morphism to its underlying
$`A((t^{\mathbb{R}}))`-linear map. For fullness, an isocrystal morphism
$`\operatorname{descentToIsoc}(M) \to \operatorname{descentToIsoc}(N)` is an
$`A((t^{\mathbb{R}}))`-linear $`f \colon M \to N` commuting with the descended Frobenius maps;
{bpref "lem:isocrystal_maps_preserve_descent"}[] upgrades it to a descent-datum morphism, which the
functor sends back to $`f`.
:::
