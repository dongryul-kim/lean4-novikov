# Mathematical architecture of Novikov descent

The [proof outline](README.md#proof-outline) follows the mathematics. This review focuses on
which hypotheses each proof needs, so that it can be reused without importing the rest of the
argument. The [Mathlib candidates](#candidates-for-mathlib) are proposals, not dependencies.

## Where the general arguments end

| Question | General result | Novikov-specific input |
| --- | --- | --- |
| Why is the constant descent functor fully faithful? | [`constantDescentDatumFunctorFullyFaithful`](Novikov/Descent/Abstract/FullFaithful.lean) | [The two substitutions have equalizer `A`](Novikov/Descent/Basic.lean). |
| Why does the action descend? | [`RightAction.descendedAction`](Novikov/Descent/Abstract/RightAction.lean) | [Face identities](Novikov/Descent/Isocrystal/FaceFrobenius.lean) and [the second-face equalizer](Novikov/Descent/Isocrystal/FaceEqualizer.lean). |
| Why does normalization preserve the cocycle? | [Composition of scalar-extension comparisons](Novikov/LinearAlgebra/BaseChange.lean) and conjugation | [Substitutions preserve constants](Novikov/Descent/Normalization.lean). No Frobenius or topology is needed. |
| Why does a stable submodule come from coefficients? | [Closed embeddings under finite-projective base change](Novikov/Topology/CanonicalModule.lean) supply closedness | [Frobenius convergence, shifts and the least exponent argument](Novikov/Isocrystal/Injective/Submodule.lean). |

Keep the injectivity and equalizer hypotheses of `EffectiveSecondFace` and
`EffectiveSecondFaceEqualizer` separate. The former applies to every module; the latter
requires flatness. Likewise, the [recovery equivalences](Novikov/Descent/Recovery/FixedPoints.lean) are
additive: Frobenius-fixed points need not be modules over the whole scalar ring.

The [abstract descent category](Novikov/Descent/Abstract/Descent/Category.lean) uses three levels of
rings and explicit face identities. Mathlib's `CategoryTheory.Sites.Descent` instead starts
from a family of arrows and a pseudofunctor. Replacing the former with the latter would
require a comparison theorem, not just a change of notation. In particular, don't assume
that the exponent-extension map is faithfully flat.

## Shared arguments and module boundaries

**Fixed tensors.** The coefficients are the [Frobenius-fixed series](Novikov/Series/Frobenius.lean).
Tensoring that equalizer with a flat module preserves exactness, so a fixed tensor is of the
form `1 ⊗ p`. The [concrete](Novikov/Isocrystal/Constant.lean) constant functor specializes
[abstract full faithfulness](Novikov/Isocrystal/Abstract/ConstantFullFaithful.lean) using the
[real fixed-ring theorem](Novikov/Isocrystal/Abstract/RealFixedRing.lean).
[`rTensor_fixed_iff`](Novikov/LinearAlgebra/ModuleEqualizer.lean) handles arbitrary incoming
linear maps, including the bottom row of the [recovery diagram](Novikov/Descent/Recovery/Diagram.lean).
Its algebra-map specialization `module_frobenius_equalizer_oneTmul` handles the top row. Use
`frobenius_fixed_points_tensor` for flat modules and
`ConstIsocrystal.exists_one_tmul_of_frobenius_eq` for vectors of a constant isocrystal.

**Recovery.** The [face extensions](Novikov/Descent/Abstract/Descent/Pullback.lean)
`C.π₁₂Star`, `C.π₁₃Star` and `C.π₂₃Star` are instances of the semilinear map
[`baseChangeAlongHom`](Novikov/LinearAlgebra/BaseChange.lean). Ring retractions give
injectivity without flatness. For [full faithfulness](Novikov/Descent/FullFaithful.lean),
`M.ext_of_delta` reduces the bottom square to the generators `M.delta m`.
Injectivity then identifies the preimage of a single fixed point.

**Hom and duality.** For finite projective `M`, Mathlib's `dualTensorHomEquiv` identifies
`Hom(M, N)` with `Mᵛ ⊗ N`. The [Hom instances](Novikov/LinearAlgebra/Projective/HomBaseChange.lean)
therefore need only finiteness of `N` for finiteness, and only projectivity of `N` for
projectivity. The base-change equivalence needs neither. Precomposition requires finite
projectivity of both sources, but not of a module through which the map factors. This
also applies to [conjugation and pullback](Novikov/Descent/Abstract/Descent/Pullback.lean).
Both modules still have to be finite projective to form **objects** of the descent category.
[Functoriality](Novikov/Descent/Abstract/Descent/InternalHomFunctor.lean) defines
precomposition and postcomposition independently of the [base-change comparison](Novikov/Descent/Abstract/InternalHomBaseChange.lean).
[Duality](Novikov/Descent/Abstract/Dual.lean) takes internal Hom into the structure sheaf.
[Reflexivity](Novikov/Descent/Abstract/DoubleDual.lean) and [base change of duals](Novikov/Descent/Abstract/DualBaseChange.lean)
are independent consequences. Both use `homBaseChangeEquiv_baseChange_eval_apply`.

**Constant descent and base change.** On `1 ⊗ (1 ⊗ (1 ⊗ p))`, the comparison square
says that the canonical generator is invariant on both sides. This follows from
`constantDescentDatum_delta_unit` and `DescentDatum.delta_baseChange_unit`.
[The comparison](Novikov/Descent/Abstract/ConstantBaseChange/Comparison.lean) applies
`baseChange_ext₃` to pass from this calculation to equality of linear maps.

**Constant modules.** `algebraMapNovikov.toAlgebra` and coefficientwise multiplication give
the same ring map but not definitionally identical scalar actions.
[`constantSemilinearModuleOfAlgebra`](Novikov/Isocrystal/Abstract/Constant.lean) takes the
chosen action as an instance. In particular, the concrete functor computes on ordinary tensors
without casts. When comparing objects built using different actions, the equivalence
[`baseChangeAlongAlgebraMapEquiv`](Novikov/LinearAlgebra/BaseChange.lean) cancels an identity
extension to go from the explicit action to the ambient action. Both directions preserve
`r ⊗ p`. [Normalization](Novikov/Descent/Normalization.lean),
[exponent restriction](Novikov/Descent/Exponent/Restrict.lean) and the
[descent comparison](Novikov/Descent/Constant.lean) use the forward map. The
[semilinear comparison](Novikov/Isocrystal/Abstract/RealConstant.lean) uses its inverse.
Both Frobenius compatibility proofs specialize the same
[semilinear identity](Novikov/LinearAlgebra/Semilinear.lean): an automorphism fixing the
coefficient ring acts on the first tensor factor.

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
embedding into module-valued series. It applies the [limit argument](Novikov/Isocrystal/Injective/Submodule.lean)
to the image and recovers finite projectivity of its coefficient module.

## Candidates for Mathlib

The three declarations below are local proofs using only the [pinned Mathlib](lake-manifest.json).
Each can be proposed independently. The project wrappers need not move with them. If a
result lands upstream, replace the local declaration with its import and rerun the
[API](test/APISmoke.lean), [one-variable](test/OneVarSmoke.lean), and
[descent](test/DescentSmoke.lean) smoke tests.

- **Hom and base change.** [`LinearMap.tensorProduct_bijective_of_finite_projective`](Novikov/LinearAlgebra/TensorHom.lean)
  works over commutative semirings. The pinned
  [`IsBaseChange.linearMapLeftRight`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/RingTheory/TensorProduct/IsBaseChangeHom.lean)
  assumes a finite free source. For the canonical tensor products, restrict an `S`-linear
  map along `m ↦ 1 ⊗ m` using `LinearMap.liftBaseChangeEquiv.symm`. The resulting map is
  [`lTensorHomEquivHomLTensor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/LinearAlgebra/Contraction.lean),
  as both send `s ⊗ f` to `m ↦ s ⊗ f m`. The project keeps the **original** forward map
  `LinearMap.tensorProduct`, so the pure-tensor formula still holds definitionally.
- **Coherence of tensor cancellation.** [`TensorProduct.AlgebraTensorModule.cancelBaseChange_trans`](Novikov/LinearAlgebra/BaseChange.lean)
  compares the two orders of cancellation in a tower `A → B → C → D`. Even a noncommutative
  final semiring `D` is allowed. Both inverses insert two units on pure tensors. This belongs
  with [`cancelBaseChange`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/LinearAlgebra/TensorProduct/Tower.lean)
  after `LinearEquiv.baseChange`. The choice of a named composite ring homomorphism stays
  in `baseChangeAssocToAlgebra_trans`.
- **Flat equalizers.** [`Module.Flat.rTensor_exact_mk`](Novikov/LinearAlgebra/ModuleEqualizer.lean)
  takes an exact pair `R → S → T` of linear maps with first map `f`. For flat `M`, the kernel
  of the tensored second map is the image of `m ↦ f 1 ⊗ m`. Precompose
  [`Module.Flat.rTensor_exact`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1/Mathlib/RingTheory/Flat/Basic.lean)
  with `TensorProduct.lid.symm` using `LinearEquiv.precomp_exact_iff_exact`. Specializing to
  an algebra map gives `module_equalizer_oneTmul_of_exact`. Exactness gives existence of
  `m`, not uniqueness.

## Choosing an API

Import the module that defines each result. For instance, use `ConstantBaseChange.Naturality`
for the natural comparison and `StructureSheaf` for the unit. The named face formulas serve
different purposes: `SquareZeroDeformation` uses conjugation, while `Exponent/Support` uses
the pure-tensor formulas.

For Hom base change, use `homBaseChangeEquiv_lcomp` and `homBaseChangeEquiv_llcomp` with
Mathlib's bundled composition maps. The `precomp` and `postcomp` versions match goals with
explicit linear maps. All four are in `Novikov.LinearAlgebra.Projective.HomBaseChange`.
