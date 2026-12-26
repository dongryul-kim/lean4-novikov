# Lean 4 formalization of Novikov descent

This repository formalizes the main results of
[Descending finite projective modules from a Novikov ring](https://arxiv.org/abs/2402.17852)
in Lean 4 and [mathlib](https://github.com/leanprover-community/mathlib4).

## Main result

Fix a commutative ring `A` and an additive submonoid `Γ ⊆ ℝ`.

### Novikov series

For a finite set of variables `ι`, a multivariable Novikov series with
coefficients in `A` is a coefficient function

```text
f : (ι → Γ) → A
```

satisfying the Novikov finiteness condition: for every positive weight vector
`s : ι → ℝ` and every cutoff `C : ℝ`, the set

```text
{d ∈ support(f) | ∑ i, s i * d i < C}
```

is finite. In Lean, `Novikov.NovikovSeries Γ ι A` bundles `f.coeff` with the proof
`f.isNovikovFinite_support`. Write `f d` for `f.coeff d`. The definition, support,
and monomials only require `[Zero A]`. Addition is coefficientwise, and multiplication
is convolution. For one, two, and three variables we write the resulting rings as

```text
R₁ = A((t^Γ))
R₂ = A((t^Γ, u^Γ))
R₃ = A((t^Γ, u^Γ, v^Γ)).
```

Substitution of variables defines two face maps `π₁, π₂ : R₁ → R₂`, placing
the one variable in the first or second coordinate, and three face maps
`π₁₂, π₁₃, π₂₃ : R₂ → R₃`, selecting the indicated pair of coordinates.
These maps satisfy the truncated semi-cosimplicial identities and are bundled
as `Novikov.Descent.novikovCosimplicialRing Γ A`.

### Descent data and constant objects

A Novikov descent datum is:

- a finite projective `R₁`-module `M`;
- an `R₂`-linear isomorphism

  ```text
  φ : R₂ ⊗[R₁, π₁] M ≃ₗ[R₂] R₂ ⊗[R₁, π₂] M;
  ```

- the cocycle identity
  `π₂₃* φ ∘ π₁₂* φ = π₁₃* φ` after base change to `R₃`.

A morphism of descent data is an `R₁`-linear map whose two pullbacks commute
with `φ`. Thus the Lean category is the abbreviation

```lean
NovikovDescentDatum Γ A :=
  DescentDatum (novikovCosimplicialRing Γ A)
```

`FiniteProjectiveModule A` is the source category: its objects are finite
projective `A`-modules and its morphisms are `A`-linear maps.

For a finite projective `A`-module `P`, its constant descent datum has
underlying module `R₁ ⊗[A] P`. Both pullbacks are canonically identified with
`R₂ ⊗[A] P`, which supplies the descent isomorphism. This construction is the
functor

```lean
vectToNovikovDescent Γ A :
  FiniteProjectiveModule A ⥤ NovikovDescentDatum Γ A
```

### The theorem

The main result is Theorem 1.1 of the paper, restated and proved there as
Theorem 4.9. It states that this functor is fully faithful and essentially
surjective. Concretely:

- every Novikov descent datum `M` is isomorphic to the constant datum of some
  finite projective `A`-module `P`;
- every morphism between constant data comes from a unique `A`-linear map
  between the corresponding finite projective modules.

The central Lean theorem has the following signature:

```lean
namespace Novikov.Descent

universe u v

variable {S : Type v} [SetLike S ℝ] [AddSubmonoidClass S ℝ]

theorem vectToNovikovDescent_isEquivalence
    (Γ : S) (A : Type u) [CommRing A] :
    (vectToNovikovDescent.{v, u, u} Γ A).IsEquivalence

end Novikov.Descent
```

The `SetLike` and `AddSubmonoidClass` assumptions make the theorem uniform in
the representation of the exponent set. In particular, it applies to
`Γ : AddSubmonoid ℝ`, as well as to additive subgroups such as the full real
exponent group `(⊤ : AddSubgroup ℝ)`.

It is also packaged as the categorical equivalence

```lean
vectToNovikovDescentEquivalence Γ A :
  FiniteProjectiveModule A ≌ NovikovDescentDatum Γ A
```

Both declarations are in
[`Novikov/Descent/Exponent.lean`](Novikov/Descent/Exponent.lean).

### Using the library

The [root smoke test](test/RootSmoke.lean) compiles with just `import Novikov`:

```lean
module

import Novikov

open Novikov.Descent

example (A : Type) [CommRing A] :
    (vectToNovikovDescent.{0, 0, 0} (⊤ : AddSubgroup ℝ) A).IsEquivalence :=
  vectToNovikovDescent_isEquivalence _ _
```

Import `Novikov.Series.Basic` and open `Novikov` to construct a series as `⟨c, hc⟩`
from `c : (ι → Γ) → A` and `hc : IsNovikovSeries c`. The condition means
`IsNovikovFinite (Function.support c)`. Use `NovikovSeries.ext` to compare series
coefficientwise and `NovikovSeries.monomial a d` for the series supported at `d`.

`Novikov.Series.Convolution` defines `f.convolution g α` for a biadditive coefficient
map `α`. `Novikov.Series.Ring` specializes convolution to multiplication, and
`Novikov.Series.Module` adds the convolution action of series on module-valued series.
When the coefficients already carry an action by the same series ring, `•` prefers
that coefficientwise action. Use `f.convolution g (smulAddHom A M)` to request
convolution in the outer variables explicitly.

Import `Novikov.Series.Map` for coefficient maps, `Novikov.Series.Exact` for exactness,
and `Novikov.Series.Functor` for the bundled functors. `Novikov.Series.Module.BaseChange`
proves the base-change property for finitely presented modules. The comparisons with
substitution and coefficient changes are in `Novikov.Series.Module.Compatibility`,
and the Frobenius comparison is in `Novikov.Series.Module.Frobenius`.

In `Novikov.Series.Substitute`, `substitute_convolution` works for any biadditive
coefficient map, even when variables are identified. Use `substituteLinearMap (A := A) φ`
for the semilinear map on module-valued series over `substituteRingHom φ`.

`Novikov.Series.Exponent` takes an inclusion `h : (Γ : Set ℝ) ⊆ Δ` (or `h : Γ ≤ Δ`
for additive submonoids). `extendExponents h` extends by zero, `restrictExponents h`
restricts coefficients, and `extendExponents (exponentsToReal Γ)` extends to all real
exponents. Extension commutes with substitution and coefficient maps.

`Novikov.Series.Product` characterizes the image of `coeffwisePiRingHom` by Novikov
finiteness of the union of the component supports. For a finite product use
`coeffwisePiRingEquiv` for semirings, `novikovPiEquiv` for modules, and
`novikovPiContinuousLinearEquiv` from `Novikov.Series.OneVar.Module` for the filtration topology.

`Novikov.Series.Frobenius.Coordinate` defines Frobenius in a chosen coordinate without
importing the one-variable topology. `Novikov.Series.Frobenius.Substitute` describes how
it interacts with changes of variables. For one variable, import `Novikov.Series.Frobenius`.
Over any semiring, `frobeniusRingEquiv` and its inverse require only `[Fact (Λ > 0)]`.
Given `h : Fact (1 / Λ > 0)`, use `let : Fact (Λ > 0) := ⟨one_div_pos.mp h.out⟩`.
For `Λ > 1`, `frobenius_iterate_tendsto_zero` and `frobenius_iterate_tendsto_const`
in `Novikov.Series.Frobenius` handle positive and nonnegative series, respectively.

For one variable, import `Novikov.Series.OneVar.Basic`. Here `ext d` reduces equality
to equality of coefficients at `d : Γ`. Use `f.support`,
`f.minExponent` and `f.leadingCoeff` without converting exponents to functions on `Unit`.
Given `hd : d ∈ f.support`, `f.minExponent_le hd` proves `f.minExponent ≤ d`.

Over coefficients without zero divisors, `leadingCoeff_mul` computes the leading coefficient
of a product. Use `minExponent_mul` for nonzero factors: the zero series has minimum exponent
zero by convention.

`Novikov.Series.OneVar.Filtration` defines the algebraic filtration. For a nonzero series,
`f.mem_filtration_iff_le_minExponent hf` converts membership into a bound on its minimum
exponent. `Novikov.Series.OneVar` adds the complete nonarchimedean topology.
`Novikov.Series.OneVar.Module` gives joint continuity of biadditive convolution
and `ContinuousSMul` for the series action.
`Novikov.Series.OneVar.Truncation` provides `OneVarNovikovSeries.truncLT D f` (terms strictly
below `D`), `f.tendsto_truncLT`, and `f.hasSum_monomial`. With `Novikov.Series.Field`,
`hf.summable_pow` proves convergence of the geometric series from `hf : f.IsPositive`.

For real exponents, `Novikov.Series.PowerSeries` defines the nonnegative subring.
`RealNovikovPowerSeries.isUnit_iff_constantCoeff` tests units by the constant coefficient,
and `quotientPositiveIdealEquiv` identifies the quotient by the positive ideal with the
coefficient ring. A local coefficient ring gives a local power series ring.

For scalar extension, import `Novikov.LinearAlgebra.BaseChange` and open `Novikov.LinearAlgebra`.
Use `open scoped ChangeOfRings` to write `s ⊗ₜ[R,f] m` for a tensor along `f : R →+* S`.
This works even when two face maps share a source and target. `baseChangeHomEquiv f`
linearizes an `f`-semilinear map. `baseChange_ext f` reduces equality of linear or semilinear
maps to their values on `baseChangeUnit f m`. For successive extensions, import
`Novikov.LinearAlgebra.BaseChange.Assoc` for `baseChangeAssoc`, `baseChange_ext₂` and
`baseChange_ext₃`.

For `g : S →+* T` and `hh : g.comp f = h`, import `Novikov.LinearAlgebra.BaseChange.AlongHom`.
The `g`-semilinear map `baseChangeAlongHom f g hh M` sends `s ⊗ m` to `g s ⊗ m`.
Use `map_smulₛₗ` for scalar multiplication and `simp` for generators.

`Novikov.LinearAlgebra.Semilinear` provides `RingEquivFixes` and `RingEquivIntertwines`
for ring automorphisms; the inverse law follows from `.symm`. Import
`Novikov.LinearAlgebra.Semilinear.BaseChange` to extend semilinear equivalences.

Both `DescentDatum C` and `SemilinearModule D` extend `FiniteProjectiveModule`, over `C.R₁`
and `D.R` respectively. Use `M.toFiniteProjectiveModule` for the bundled module and `M.M` for
its carrier. Base change and internal Hom use the same underlying `baseChange` and `homModule`
constructions. The additive, fully faithful functor `FiniteProjectiveModule.toModuleCat A`
views these modules in Mathlib's `ModuleCat A`.

In `Novikov.Descent.Abstract.Basic`, `M.cocycle` is an equality of linear equivalences;
`M.cocycle_apply x` and `M.cocycle_symm_apply y` evaluate the two identities on sections.
`DescentDatum.isIso_iff_bijective f` detects isomorphisms on the carrier. Use
`DescentDatum.isoToLinearEquiv i` for the underlying linear equivalence of an isomorphism.
For the internal Hom comparison, use `(F.baseChangeInternalHomIso M N).hom` and `.inv`.

For a morphism `f : M ⟶ N`, `f.commute_φ` expresses the descent square using
`baseChangeMap C.π₁` and `baseChangeMap C.π₂`. On generators, `M.delta m` denotes `M.φ (1 ⊗ m)`.
Use `DescentDatum.homOfUnit u h` to construct a morphism from the generator equation
`N.delta (u m) = baseChangeMap C.π₂ u (M.delta m)`. For a morphism `f`, `f.commute_delta`
recovers this equation and `f.map_fixed` transports fixed elements. To compare linear or
semilinear maps out of the second pullback, use `M.ext_of_delta` and check them on `M.delta m`.

`M.fixedSections` is the additive subgroup cut out by `M.delta m = baseChangeUnit C.π₂ m`.
Use `f.mapFixedSections` for the induced map and `DescentDatum.homAddEquivFixedSections M N`
to identify morphisms with fixed sections of the internal Hom. Evaluation at `1` gives
`M.homStructureSheafEquivFixedSections` for maps from `structureSheaf C`.
For an extended cosimplicial ring `E`, `DescentDatum.fixedSectionsModuleFunctor E` sends `M`
to the `E.R₀`-module `M.fixedSectionsSubmodule E` and `f` to `f.mapFixedSectionsLinear E`.
`DescentDatum.homEquivFixedSections E P M` identifies morphisms from `DescentDatum.constant E P.M`
with linear maps from `P.M` into these sections. Under the equalizer hypothesis,
`DescentDatum.constantFixedSectionsEquiv E hEq P` recovers `P` by `p ↦ 1 ⊗ p`.

`NovikovIsocrystal` is an abbreviation for `SemilinearModule` over `realNovikovRingWithAut`.
Concrete and abstract objects and morphisms are interchangeable. In structure literals use
`semilinearAut` and `commute`; `M.frobeniusEquiv` and `f.commute_frobenius` remain available.
Morphisms support `map_add`, `map_smul` and pointwise simplification. `SemilinearModule.forgetAut`
forgets the automorphism and retains the finite projective module.

For semilinear modules, `M.fixedSections` is the additive subgroup of fixed vectors,
`f.mapFixedSections` restricts a morphism to it, and `SemilinearModule.homAddEquivFixedSections`
identifies morphisms with fixed sections of the internal Hom. For a Novikov isocrystal,
`M.fixedSubmodule` retains the coefficient-ring action. `NovikovIsocrystal.constantFixedSectionsEquiv`
identifies the original module with these fixed vectors by `p ↦ 1 ⊗ p`; its inverse reads the
constant coefficient in the series presentation.

`SemilinearModule.dualEquivalence` gives contravariant duality, with `doubleDualNatIso`
induced by evaluation. For proofs of constancy `hM` and `hN`, use `hM.internalHom hN` or
`hM.dual`. Conversely, `NovikovIsocrystal.isConstant_dual_iff M` lets you check constancy
on the dual when the module universe contains the coefficient ring.

For constants, `constantSemilinearModuleOfAlgebra` and `constantSemilinearModuleFunctorOfAlgebra`
use a supplied algebra instance whose ring map is the augmentation. `NovikovIsocrystal.constant`
and `NovikovIsocrystal.constantFunctor` specialize them to the usual coefficient action.
`M.IsConstant` means that `M` belongs to this functor's essential image. Use `M.baseChange f`
and `NovikovIsocrystal.Hom.baseChange f g` to extend coefficients of objects and morphisms.
For coefficient maps identified with the identity or a composite by an equality, use
`SemilinearModule.baseChangeIdIsoOfEq` or `SemilinearModule.baseChangeCompIsoOfEq`.

For the recovery diagram, import `Novikov.Descent.Recovery.Diagram`. The theorem
`recoveryDiagram (Λ := Λ) A M` bundles the two equalizers and their compatibility.
The inclusions `M.delta` and `M.recoverBottomMap` are semilinear along `π₁` and `π₁₂`.
`Novikov.Descent.Abstract.Semilinear` already gives `M.recoverBottomMap` and the left
square `M.π₁₃Star_delta m` over any cosimplicial ring, without Novikov coefficients.
In `Novikov.Descent.Recovery.FixedPoints`, `recoverTopAddEquiv` and
`recoverBottomAddEquiv` identify the domains of the two inclusions with the respective
Frobenius-fixed additive subgroups. They do not assume fixed points are closed under
arbitrary scalars. `Novikov.Descent.Abstract.Recovery` gives `RightAction.fullyFaithful`:
only the description of the top fixed points and injectivity of the bottom inclusion are
needed beyond second-face effectiveness. Import `Novikov.Descent.FullFaithful` for the application
`commute_φ_of_commute_frobenius`. See [the descent examples](test/DescentSmoke.lean).

## Proof outline

The formal proof follows the paper rather than invoking a general faithfully
flat descent theorem.

1. **Novikov series and descent data.** The development constructs
   multivariable Novikov rings, substitution maps, the truncated cosimplicial
   ring, and its category of finite-projective descent data. The constant
   descent functor is proved fully faithful.
2. **Real exponents.** For `Γ = ℝ`, a descent datum gives a Novikov
   isocrystal. Constancy is first proved over algebraically closed fields, then
   products of such fields, reduced rings, and finally arbitrary commutative
   rings via nilpotent deformation.
3. **Arbitrary exponents.** Extension by zero embeds `Γ`-exponent series into
   real-exponent series. A real trivialization is shown to have support in
   `Γ`, so it restricts to an injective map into a constant object. Repeating
   the construction for the dual produces a right inverse, hence an
   isomorphism. This argument only uses injectivity reflected through finite
   projective modules; it does not assume the exponent-extension map is
   faithfully flat.

See the [mathematical architecture review](ARCHITECTURE.md) for the boundary between
abstract descent and Novikov-specific arguments, and candidates for reuse in Mathlib.

## Repository layout

Append a module name to its prefix, for example `Novikov.Descent.Abstract.Basic`.

| Prefix | Modules |
| --- | --- |
| `Novikov.Descent.Abstract` | `CosimplicialRing`, `Pullback`, `Basic`, `Category`, `InternalHom`, `Constant`, `FullFaithful`, `StructureSheaf`, `Dual`, `Transport` |
| `Novikov.Descent.Abstract` | `Semilinear`, `Effectiveness`, `RightAction`, `RightActionBaseChange`, `ExtendedRightAction`, `Recovery` |
| `Novikov.LinearAlgebra.BaseChange` | `Assoc`, `AlongHom`, `Coherence`, `Flat`, `Split`, `Hom`, `Pullback`, `HomConj` |
| `Novikov.LinearAlgebra.Semilinear` | `BaseChange`, `Coherence` |
| `Novikov.LinearAlgebra.Projective` | `BaseChange`, `Hom` |
| `Novikov.LinearAlgebra.ProdModule` | `Basic`, `Tensor`, `Coordinates`, `Projector` |
| `Novikov.Descent.Abstract.BaseChange` | `Pullback`, `Functor`, `Coherence`, `Constant`, `InternalHom`, `Dual` |
| `Novikov.Descent.Recovery` | `RingEqualizer`, `ModuleEqualizer`, `Diagram`, `FixedPoints` |

In `Novikov.Descent.Abstract`, import `InternalHom` for the bifunctor, `Dual` for the
contravariant equivalence and reflexivity, or `BaseChange.Dual` for compatibility with
scalar extension.

The generic results are grouped by subject:

- [`Novikov.LinearAlgebra`](Novikov/LinearAlgebra/) — scalar extension, semilinear maps,
  equalizers, finite projectivity and products of modules. `BaseChange`, `Semilinear` and
  `Projective` are the starting points of their branches, not umbrella imports. Use
  `BaseChange.Flat` for injectivity and equalizers, `BaseChange.Split` for descent along a
  split extension, and `SplitEmbedding` for finite-free coordinates. `LinearMap` proves
  naturality of the Hom comparison without finiteness assumptions. `BaseChange.Hom` gives
  the equivalence for finite projective sources. `Projective.Hom` bundles Hom and duals.
- [`Novikov.RingTheory.ModuleLifting`](Novikov/RingTheory/ModuleLifting.lean) — reduction
  along surjections, lifting projective modules and equivalences across nilpotent ideals,
  and vanishing of composites for square-zero ideals. The lifting theorems for
  `FiniteProjectiveModule` live in `Novikov.LinearAlgebra.FiniteProjectiveModule`.
- [`Novikov.Topology.ModuleTopology`](Novikov/Topology/ModuleTopology.lean) — Mathlib’s
  `moduleTopology` on projective modules over topological commutative semirings, its
  characterization by linear functionals in the finite case, and closed embeddings under
  base change.

The Novikov-specific development is organized as follows:

- [`Novikov/Series/`](Novikov/Series/) — Novikov series, multiplication,
  substitution, modules, Frobenius, topology, and exponent extension.
- [`Novikov/Isocrystal/`](Novikov/Isocrystal/) — Novikov isocrystals and their
  constancy criteria. In `Novikov.Isocrystal.Field`, `Preparation` supplies the
  preliminary algebra, `Contraction` constructs the fixed point, and `Eigenvector`
  uses `bSeq` to build an eigenvector. `Triangular` proves
  `NovikovIsocrystal.exists_upperTriangular`.
- [`Novikov/Descent/Abstract/`](Novikov/Descent/Abstract/) — abstract
  cosimplicial rings, descent data, base change, constants, and duality.
- [`Novikov/Descent/`](Novikov/Descent/) — Novikov descent and the reductions
  from algebraically closed fields to arbitrary rings.
- [`Novikov/Descent/Exponent/`](Novikov/Descent/Exponent/) — support
  restriction and the duality argument for arbitrary exponent monoids.
- [`Novikov.lean`](Novikov.lean) — main-theorem facade, importing
  `Novikov.Descent.Exponent` and its transitive development.
- [`Novikov/All.lean`](Novikov/All.lean) — complete import root for environment
  linting, including APIs not required by the main theorem.
- [`test/`](test/) — compile-only API examples and the check-lock test.
- [`blueprint/`](blueprint/) — the mathematical blueprint and its dependency
  graph.

## Documentation

- [Blueprint website](https://dongryul-kim.github.io/lean4-novikov/blueprint/)
- [Blueprint PDF](https://dongryul-kim.github.io/lean4-novikov/blueprint.pdf)
- [Lean API documentation](https://dongryul-kim.github.io/lean4-novikov/docs/)
- [Original paper](https://arxiv.org/abs/2402.17852)

The [Verso Blueprint](https://github.com/leanprover/verso-blueprint) chapters
live in [`blueprint/Blueprint/`](blueprint/Blueprint/). Each statement names
its Lean declarations and mathematical prerequisites. The build resolves the
names strictly and derives formalization status from Lean, including checks for
inherited `sorry`s. The [generator](blueprint/BlueprintMain.lean) rejects
incomplete nodes and checks that the rendered dependency graph is acyclic and
every node contributes to `thm:novikov_descent_equivalence`.

## Building

The project pins Lean in [`lean-toolchain`](lean-toolchain) and its dependencies
in `lake-manifest.json`. With [elan](https://github.com/leanprover/elan)
installed, run:

```bash
lake build
```

To use mathlib's precompiled cache before building, run:

```bash
lake exe cache get
lake build
```

### Blueprint

The blueprint is a separate Lake package. It shares the root toolchain and
Mathlib cache, but `lake build` at the root does not fetch or build Verso.
After the library build, run from the repository root:

```bash
cd blueprint
../scripts/with_lean_lock.sh lake exe vbp build
lake exe vbp serve
```

The web blueprint follows your system theme by default. Use the header’s
half-circle menu to choose **Light**, **Dark**, or **System**. The browser
remembers your choice. The PDF stays light.

Install Node.js to check formulas with KaTeX during elaboration. HTML goes to
`blueprint/_out/site/html-multi/`. Append `--pdf --pdf-runs 3` to the build
command to also generate `blueprint/_out/site/pdf/main.pdf`. PDF generation
uses LuaLaTeX with shell escape; see [CI](.github/workflows/blueprint.yml)
for the TeX packages and fonts.
The first build compiles Verso and its native dependencies.

To edit a statement, follow the [series chapter](blueprint/Blueprint/Series.lean).
The [statement directives](blueprint/Blueprint/Statements.lean) accept multiline
`lean` and `uses` lists in `%%%` metadata. Use `{bpref "label"}[]` for a prose
link without adding a dependency. Register new chapters in
[`blueprint/Blueprint.lean`](blueprint/Blueprint.lean). After updating the library's
pins, run `lake update Novikov` from `blueprint/` to refresh its manifest
before building the blueprint.

## Project checks

Pull requests and pushes to `main` run the same checks as a local checkout.
Documentation deployment is separate and requires successful checks on `main`.
With Lean, Python 3, Node.js (or Bun), Bash and `flock` installed, run:

```bash
./scripts/check.sh
```

The script checks imports and the build lock, builds the full library with
warnings treated as errors, and compiles the [root](test/RootSmoke.lean),
[linear algebra](test/LinearAlgebraSmoke.lean), [series and isocrystal](test/APISmoke.lean),
[substitution](test/SubstitutionSmoke.lean),
[one-variable](test/OneVarSmoke.lean), and [descent](test/DescentSmoke.lean) API examples.
It checks the principal descent theorems for `sorryAx` dependencies and verifies the
blueprint graph and its Lean references while rendering the HTML. It then
[checks every formula](scripts/check_blueprint_math.py) in the generated pages,
including Lean docstrings, using the site's bundled KaTeX and runs environment
linters on `Novikov.All`. CI also builds the PDF; run
`./scripts/check.sh --pdf` to include it locally.
A warning-only build failure still fails the script even if later checks pass.
The project has no environment-linter exceptions in
[`scripts/nolints.json`](scripts/nolints.json). Fix new findings at their source.
The [compatibility workflow](.github/workflows/compatibility.yml) checks a newer stable
Mathlib and its matching Lean weekly and on demand in a disposable checkout. It does not
change the repository pins or publish documentation.

To check specific declarations for direct or inherited `sorry`s, run:

```bash
python3 scripts/check_no_sorry.py Novikov.Series.Finite Novikov.IsNovikovFinite.empty
```

The command builds the named module and runs Mathlib's `assert_no_sorry` on the
fully qualified declaration names passed on the command line. It checks for a
dependency on `sorryAx`, not for other axioms or downstream build failures.

For one-off Lean or Lake checks, use the checkout-wide lock (requires `flock`):

```bash
./scripts/with_lean_lock.sh lake build Novikov.Series.Finite
```

A busy lock exits with status 75 without starting a second check. The full
project check, profiler, and proof-audit scripts already take this lock; call
them directly. Raw CLI commands and ordinary editor sessions do not acquire it,
so stop your LSP and coordinate with other sessions before a heavy CLI check.

Library files use Lean's `module` syntax. Use `public import` for API dependencies and
ordinary `import` for proof-only dependencies. Keep Lean lines within 100 characters.
Source files directly import the lowest conceptual owner of APIs they use, even
when another direct import currently implies that dependency. Such intentional
graph-redundant imports carry the standard `-- shake: keep` annotation. CI runs
the fast [`scripts/check_imports.py`](scripts/check_imports.py) audit to reject
new unannotated graph-redundant project imports. It also verifies that every
project module is reachable from `Novikov.All`. When adding a module that no
other module imports, import it in `Novikov/All.lean`, not in the main-theorem
facade.

To re-elaborate the principal maintenance hotspots with Lean's profiler, run:

```bash
./scripts/profile.sh
```

Add `--clean-build` to time a clean build of the project before profiling. Logs,
`summary.md`, and `timings.tsv` are written below the ignored `.profiles/` directory.
The profiler refreshes imports before timing `lake lean` with the project's options.
To compare a module on the same host, toolchain, manifest and Lake configuration,
use fresh run directories:

```bash
file=Novikov/Descent/Isocrystal/PullbackFrobenius.lean
./scripts/profile.sh --file "$file" --output .profiles/before
# Make the change.
./scripts/profile.sh --file "$file" --output .profiles/after --baseline .profiles/before
```

The comparison checks both relative and absolute wall-time changes. Rerun a flagged
comparison under similar load before treating it as a regression.

## Acknowledgements

The formalization was developed primarily with AI agents, under human guidance
and review.
