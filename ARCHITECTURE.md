# Mathematical architecture of Novikov descent

The [proof outline](README.md#proof-outline) follows the mathematics. This review focuses on
which hypotheses each proof needs, so that it can be reused without importing the rest of the
argument. The [Mathlib candidates](#candidates-for-mathlib) are proposals, not dependencies.

## Where the general arguments end

| Question | General result | Novikov-specific input |
| --- | --- | --- |
| Why is the constant descent functor fully faithful? | [`DescentDatum.constantFunctor.fullyFaithful`](Novikov/Descent/Abstract/FullFaithful.lean) | [The two substitutions have equalizer `A`](Novikov/Descent/Basic.lean). |
| Why does the action descend? | [`RightAction.descendedAction`](Novikov/Descent/Abstract/RightAction.lean) | [Face identities](Novikov/Descent/Isocrystal/FaceFrobenius.lean) and [the second-face equalizer](Novikov/Descent/Isocrystal/FaceEqualizer.lean). |
| Why does normalization preserve the cocycle? | [Composition of scalar-extension comparisons](Novikov/LinearAlgebra/BaseChange/Coherence.lean) and conjugation | [Substitutions preserve constants](Novikov/Descent/Normalization.lean). No Frobenius or topology is needed. |
| Why does a stable submodule come from coefficients? | [Closed embeddings under finite-projective base change](Novikov/Topology/ModuleTopology.lean) supply closedness | [Frobenius convergence, shifts and the least exponent argument](Novikov/Series/Frobenius/Submodule.lean). |

The [second-face hypotheses](Novikov/Descent/Abstract/Effectiveness.lean) are separate.
`EffectiveSecondFace.of_retraction` gives injectivity for every module, whereas
`EffectiveSecondFaceEqualizer.of_ringEqualizer` tensors the ring equalizer with a flat module.
The action on this equalizer transports to the carrier via `EffectiveSecondFaceEqualizer.equiv`.
The [recovery equivalences](Novikov/Descent/Recovery/FixedPoints.lean) are
additive: Frobenius-fixed points need not be modules over the whole scalar ring.

The [abstract descent category](Novikov/Descent/Abstract/Category.lean) uses three levels of
rings and explicit face identities. Mathlib's `CategoryTheory.Sites.Descent` instead starts
from a family of arrows and a pseudofunctor. Replacing the former with the latter would
require a comparison theorem, not just a change of notation. In particular, don't assume
that the exponent-extension map is faithfully flat.

## Shared arguments and module boundaries

**Fixed tensors.** The coefficients are the [Frobenius-fixed series](Novikov/Series/Frobenius.lean).
Tensoring that equalizer with a flat module preserves exactness, so a fixed tensor is of the
form `1 ⊗ p`. The [concrete](Novikov/Isocrystal/Constant.lean) constant functor specializes
[abstract full faithfulness](Novikov/Isocrystal/Abstract/ConstantFullFaithful.lean) using the
[real fixed-ring theorem](Novikov/Isocrystal/Constant.lean).
The proof recovers the coefficient module as the fixed sections of its constant extension,
then applies this to the module of linear maps. The internal Hom comparison and
[`homAddEquivFixedSections`](Novikov/Isocrystal/Abstract/Dual.lean) turn the result into an
additive equivalence on morphisms. Its inverse is the preimage map for full faithfulness.
[`rTensor_fixed_iff`](Novikov/LinearAlgebra/BaseChange/Flat.lean) handles arbitrary incoming
linear maps, including the bottom row of the [recovery diagram](Novikov/Descent/Recovery/Diagram.lean).
Its algebra-map specialization `module_frobenius_equalizer_oneTmul` handles the top row. Use
`NovikovIsocrystal.exists_one_tmul_of_frobenius_eq` for flat modules and
`NovikovIsocrystal.constant.exists_one_tmul_of_frobenius_eq` for a constant isocrystal.

**Recovery.** The [face extensions](Novikov/Descent/Abstract/Pullback.lean)
`C.π₁₂Star`, `C.π₁₃Star` and `C.π₂₃Star` are instances of the semilinear map
[`baseChangeAlongHom`](Novikov/LinearAlgebra/BaseChange/AlongHom.lean). Ring retractions give
injectivity without flatness. [Abstract recovery](Novikov/Descent/Abstract/Recovery.lean)
uses `M.ext_of_delta` to show that preserving the range of `delta` implies commutativity of
the bottom square. Injectivity then identifies the preimage of a single fixed point.
[Full faithfulness](Novikov/Descent/FullFaithful.lean) specializes `RightAction.fullyFaithful`
using `existsUnique_delta_eq_of_fixed` (only existence is needed) and `recoverBottomMap_injective`.
The [coefficient comparison](Novikov/Descent/CoefficientBaseChange.lean) is the inverse of
`Hom.descendedActionBaseChangeNatIso` for the coordinate Frobenius.

**Hom and duality.** For finite projective `M`, Mathlib's `dualTensorHomEquiv` identifies
`Hom(M, N)` with `Mᵛ ⊗ N`. The [Hom instances](Novikov/LinearAlgebra/Projective/Hom.lean)
therefore need only finiteness of `N` for finiteness, and only projectivity of `N` for
projectivity. The base-change equivalence needs neither. For arbitrary modules over
commutative semirings, the [forward map](Novikov/LinearAlgebra/LinearMap.lean) is already
natural in both arguments and preserves evaluation. Only the equivalence uses finite
projectivity of the source. This distinction also applies to
[semilinear conjugation](Novikov/LinearAlgebra/Semilinear/Coherence.lean).
Both modules still have to be finite projective to form **objects** of the descent category.
The [internal Hom bifunctor](Novikov/Descent/Abstract/InternalHom.lean) acts by precomposition
and postcomposition. Its [base-change comparison](Novikov/Descent/Abstract/BaseChange/InternalHom.lean)
is natural in both variables. [Duality](Novikov/Descent/Abstract/Dual.lean) takes internal Hom
into the structure sheaf. Evaluation identifies the double dual with the original datum and
exhibits `dualEquivalence`. The [dual comparison](Novikov/Descent/Abstract/BaseChange/Dual.lean)
combines the internal Hom and structure sheaf comparisons.

For [semilinear modules](Novikov/Isocrystal/Abstract/Dual.lean), evaluation gives the natural
isomorphism `doubleDualNatIso` and the unit and counit of `dualEquivalence`.
[Scalar extension](Novikov/Isocrystal/Abstract/DualBaseChange.lean) commutes with internal Hom
and duality via `baseChangeInternalHomNatIso` and `baseChangeDualNatIso`. For
[constant isocrystals](Novikov/Isocrystal/Constant.lean), `constantDualIso` specializes
`constantInternalHomIso` to the coefficient ring and identifies its extension with the
scalar isocrystal.

**Constant descent and base change.** The [universal property](Novikov/Descent/Abstract/FullFaithful.lean)
identifies maps out of `DescentDatum.constant E P.M` with coefficient-linear maps from `P.M`
into fixed sections, without an equalizer assumption. The equalizer hypothesis recovers the
fixed sections of a constant object, giving full faithfulness. The comparison is natural in
both arguments; the target of `fixedSectionsModuleFunctor` is `ModuleCat`, since fixed sections
of arbitrary data need not be finite projective. The constant functor also preserves internal Hom
and duals by `constantInternalHomNatIso` and `constantDualNatIso`.

On `1 ⊗ (1 ⊗ (1 ⊗ p))`, the comparison square
says that the canonical generator is invariant on both sides. This follows from
`DescentDatum.constant_delta_unit` and `DescentDatum.delta_baseChange_unit`.
[The comparison](Novikov/Descent/Abstract/BaseChange/Constant.lean) applies
`baseChange_ext₃` to pass from this calculation to equality of linear maps.

**Constant modules.** `algebraMapNovikov.toAlgebra` and coefficientwise multiplication give
the same ring map but not definitionally identical scalar actions.
[`constantSemilinearModuleOfAlgebra`](Novikov/Isocrystal/Abstract/Constant.lean) takes the
chosen action as an instance. In particular, the concrete functor computes on ordinary tensors
without casts. When comparing objects built using different actions, the equivalence
[`baseChangeAlongAlgebraMapEquiv`](Novikov/LinearAlgebra/BaseChange/Assoc.lean) cancels an identity
extension to go from the explicit action to the ambient action. Both directions preserve
`r ⊗ p`. [Normalization](Novikov/Descent/Normalization.lean),
[exponent restriction](Novikov/Descent/Exponent/Restrict.lean) and the
[descent comparison](Novikov/Descent/Constant.lean) use the forward map. The latter uses the
[semilinear identity](Novikov/LinearAlgebra/Semilinear/Coherence.lean): an automorphism fixing the
coefficient ring acts on the first tensor factor. To compare the two constant semilinear
functors, `constantSemilinearModuleFunctorOfAlgebra_eq` instead uses uniqueness of the algebra
structure with the given ring map. This comparison works over any `ExtendedRingWithAut`.

**Products and scalar extension.** The [tensor comparison](Novikov/LinearAlgebra/ProdModule/Tensor.lean)
for a finite projective `M` identifies `T ⊗ M` with `Hom(Mᵛ, T)` and uses the universal
property of an arbitrary product. The comparison still sends `s ⊗ m` to `i ↦ s i ⊗ m`
by definition. For the separate equivalence `evalTensorPiEquiv` over a product ring,
use `evalTensorPiEquiv_tmul` rather than `rfl`: the universal property of scalar extension
now gives `s • (1 ⊗ p i)` before simplification. Neither result needs a dimension bound.
The [finite-free coordinates](Novikov/LinearAlgebra/ProdModule/Coordinates.lean) do require
one, and use the same splitting on each fiber and on the product.

**One-variable series.** [`OneVar.Basic`](Novikov/Series/OneVar/Basic.lean) provides the
monomials, coefficients, support and least exponents. These work with additive-group
coefficients. [`OneVar`](Novikov/Series/OneVar.lean) supplies the complete nonarchimedean
topology and turns positive support into a uniform positive lower bound. The
[field construction](Novikov/Series/Field.lean) uses Mathlib's summability criterion for
nonarchimedean groups. `Normalization`, `SquareZeroDeformation` and `Nilpotent` do not
depend on `OneVar`.

**Injective descent.** [`IsConstant.of_baseChange`](Novikov/Isocrystal/Injective.lean)
restricts a constant trivialization along the unit of scalar extension. The independent
criterion `isConstant_of_isClosedEmbedding` only needs a Frobenius-equivariant closed
embedding into module-valued series. It applies the [limit argument](Novikov/Series/Frobenius/Submodule.lean)
to the image and recovers finite projectivity of its coefficient module. Before that
conclusion, the series module has the module topology because the two embeddings induce
the same topology. It would be circular to invoke the [finite-projective coefficient
instance](Novikov/Series/Projective.lean) at this step. Over a Hausdorff ring, projectivity
alone suffices for the module topology to be Hausdorff.

**Projectivity of coefficients.** [`module_projective_of_novikovSeries`](Novikov/Series/Projective.lean)
needs neither topology nor finiteness: lift a surjection coefficientwise, split it on series,
then extract the constant coefficient of the section on constant series. The
[lattice criterion](Novikov/Isocrystal/Lattice.lean) applies this directly to the coefficient
quotient, which is already finite. Once injective descent has identified the image with
coefficientwise series, only the finite-generation step still needs topology.

## Candidates for Mathlib

The three declarations below are local proofs using only the [pinned Mathlib](lake-manifest.json).
Each can be proposed independently. The project wrappers need not move with them. If a
result lands upstream, replace the local declaration with its import and rerun the
[linear algebra](test/LinearAlgebraSmoke.lean), [series and isocrystal](test/APISmoke.lean),
[one-variable](test/OneVarSmoke.lean), and
[descent](test/DescentSmoke.lean) smoke tests.

- **Hom and base change.** [`LinearMap.tensorProduct_bijective_of_finite_projective`](Novikov/LinearAlgebra/BaseChange/Hom.lean)
  works over commutative semirings. The pinned
  [`IsBaseChange.linearMapLeftRight`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/RingTheory/TensorProduct/IsBaseChangeHom.lean)
  assumes a finite free source. For the canonical tensor products, restrict an `S`-linear
  map along `m ↦ 1 ⊗ m` using `LinearMap.liftBaseChangeEquiv.symm`. The resulting map is
  [`lTensorHomEquivHomLTensor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/LinearAlgebra/Contraction.lean),
  as both send `s ⊗ f` to `m ↦ s ⊗ f m`. The project keeps the **original** forward map
  `LinearMap.tensorProduct`, so the pure-tensor formula still holds definitionally.
- **Coherence of tensor cancellation.** [`TensorProduct.AlgebraTensorModule.cancelBaseChange_trans`](Novikov/LinearAlgebra/BaseChange/Coherence.lean)
  compares the two orders of cancellation in a tower `A → B → C → D`. Even a noncommutative
  final semiring `D` is allowed. Both inverses insert two units on pure tensors. This belongs
  with [`cancelBaseChange`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/LinearAlgebra/TensorProduct/Tower.lean)
  after `LinearEquiv.baseChange`. The choice of a named composite ring homomorphism stays
  in `baseChangeAssocToAlgebra_trans`.
- **Flat equalizers.** [`Module.Flat.rTensor_exact_mk`](Novikov/LinearAlgebra/BaseChange/Flat.lean)
  takes an exact pair `R → S → T` of linear maps with first map `f`. For flat `M`, the kernel
  of the tensored second map is the image of `m ↦ f 1 ⊗ m`. Precompose
  [`Module.Flat.rTensor_exact`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/RingTheory/Flat/Basic.lean)
  with `TensorProduct.lid.symm` using `LinearEquiv.precomp_exact_iff_exact`. Specializing to
  an algebra map gives `module_equalizer_oneTmul_of_exact`. Exactness gives existence of
  `m`, not uniqueness.

## Choosing an API

Import the module that defines each result. For instance, use `BaseChange.Constant`
for the natural comparison and `StructureSheaf` for the unit. The named face formulas serve
different purposes: `SquareZeroDeformation` uses conjugation, while `Exponent/Support` uses
the pure-tensor formulas.

For Hom base change, use `LinearMap.tensorProduct_lcomp` and `LinearMap.tensorProduct_llcomp`
with Mathlib's bundled composition maps. For finite projective sources, use the corresponding
`homBaseChangeEquiv_lcomp` and `homBaseChangeEquiv_llcomp` on the equivalence. Both descent
and isocrystals use [`dualBaseChangeEquiv`](Novikov/LinearAlgebra/BaseChange/Hom.lean):
it sends `s ⊗ f` to `s • Module.Dual.baseChange S f`, without choosing a basis.
