# Lean 4 formalization of Novikov descent

This repository formalizes the main descent theorem of Dongryul Kim’s
[Descending finite projective modules from a Novikov ring](https://arxiv.org/abs/2402.17852)
in Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4).
The applications to perfectoid geometry in Section 5 are outside its scope.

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

## Proof outline

The formalization follows the [paper’s strategy](https://arxiv.org/pdf/2402.17852v2#page=3).
For real exponents, the fully faithful functor from descent data to Novikov isocrystals
reduces the problem to proving that the associated isocrystal is constant. The proof
starts with algebraically closed fields, passes to products of such fields, and embeds
any reduced ring into a product of this form. Frobenius-stable lattices and nilpotent
lifting then handle arbitrary rings. The last step restricts the exponents to `Γ`.

### Differences from the paper

Numbering follows the [accepted version](https://arxiv.org/pdf/2402.17852v2).

- **Constant objects (Propositions 2.12 and 3.3).** The paper studies the support of
  a series of linear maps. Lean computes the equalizer on scalars first and uses
  flatness to recover the original module as the fixed sections of its constant extension.
- **Projectivity (Lemma 2.16, Proposition 3.8).** The paper uses finite presentation
  and descent along a universally injective map. Lean [takes the constant coefficient
  of a splitting](Novikov/Series/Projective.lean) to descend projectivity directly.
  The finite-generation argument in Lemma 2.16 still uses topology. In Proposition 3.8,
  Lean [corrects a finite set of lattice generators](Novikov/Isocrystal/Lattice/Contraction.lean)
  by iterating Frobenius, rather than first identifying all fixed vectors with the reduction.
- **Recovery from Frobenius (§4.1, Proposition 4.2).** Substituting `(t,t)` and
  `(t,u,u)` [splits the second-face equalizer](Novikov/Descent/Isocrystal/FaceEqualizer.lean)
  for every module, without flatness. Lean proves both rows of Lemma 4.1, but the
  [full faithfulness proof](Novikov/Descent/Abstract/Recovery.lean) only needs the top
  fixed-point description and injectivity of the bottom inclusion.
- **Algebraically closed fields (Proposition 4.3).** The paper works up a filtration
  and counts fixed vectors at each stage. Lean [splits off the last coordinate
  first](Novikov/Descent/AlgClosed/Triangular.lean). It shows that no nonzero linear
  functional vanishes on all fixed vectors after pullback, then carries this property
  to the smaller block. This avoids applying Lemma 4.1 to filtration pieces given
  only as isocrystals. The proof retains triangularization and extraction of the
  first variable’s degree-zero coefficient.
- **Products and exponent restriction (Proposition 4.4, Theorem 4.9).** Both proofs
  use the same [transition equation](Novikov/Descent/Transition.lean)
  `π₁(gⱼ) = ∑ₖ aⱼₖ π₂(gₖ)`. For [products](Novikov/Descent/Product/Support.lean),
  the paper’s weights `(2,1)` and `(1,1)` give uniform support bounds. For
  [exponent restriction](Novikov/Descent/Exponent/FullFaithful.lean), each exponent
  of `gⱼ` must occur in the first coordinate of some `aⱼₖ`. Applying these arguments
  to fixed sections of the internal Hom lifts both an isomorphism and its inverse,
  replacing the paper’s separate argument with the dual datum.
- **Square-zero lifting (Lemmas 4.6–4.7).** Instead of gluing local lifts by Čech
  cohomology, Lean [lifts idempotents](Novikov/RingTheory/ModuleLifting.lean) across
  surjections with nilpotent kernel.
  For the descent isomorphism, reading the [additive cocycle](Novikov/Descent/SquareZero.lean)
  at exponent `(a,b,0)` gives the correction directly, without first determining its support.
- **General rings (Proposition 4.8).** Rather than using Nakayama’s lemma to show that
  lifts of fixed generators still generate, Lean [adds finitely many generators that
  reduce to zero](Novikov/Descent/Real.lean). As in the paper, the nonpositive-degree
  coefficients of the Frobenius errors then generate a nilpotent ideal.

## An AI-discovered direct proof

In October 2026, the author asked GPT-6 Pro if there is a direct proof of the
main theorem, and it succeeded in finding [a new proof](Novikov/GPTDirect/Descent.lean)
without too much effort. It works uniformly for all `A` and `Γ`, without reducing to
fields or using isocrystals. The [blueprint appendix](blueprint/Blueprint/Direct.lean)
explains how the coefficients of the cocycle matrix yield a finite set of fixed
generators and dual functionals.

## Using the library

```lean
module

import Novikov

open Novikov.Descent

example (A : Type) [CommRing A] :
    (vectToNovikovDescent.{0, 0, 0} (⊤ : AddSubgroup ℝ) A).IsEquivalence :=
  vectToNovikovDescent_isEquivalence _ _
```

See the [root examples](test/RootSmoke.lean) for arbitrary exponents and the
[descent examples](test/DescentSmoke.lean) for working with objects and morphisms.

[Blueprint](https://dongryul-kim.github.io/lean4-novikov/blueprint/) ·
[PDF](https://dongryul-kim.github.io/lean4-novikov/blueprint.pdf) ·
[Lean API](https://dongryul-kim.github.io/lean4-novikov/docs/) ·
[Mathematical architecture](ARCHITECTURE.md)

## Building and checks

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```bash
lake exe cache get
lake build
```

Run `./scripts/check.sh` for the warning-as-error build, API tests, `sorryAx` checks,
[blueprint](blueprint/Blueprint/) build, formula checks, and linters. This also requires
Python 3, Node.js or Bun, Bash, and `flock`. Add `--pdf` for the PDF build (requires
[LuaLaTeX and fonts](.github/workflows/blueprint.yml)). For one-off Lean checks, use
`./scripts/with_lean_lock.sh lake build <module>`.

**Import policy.** Import the lowest-level module that owns each API. Use `public import`
for public dependencies and `import` for proof-only ones. Mark direct imports already
implied by another import with `-- shake: keep`. Every library module must be reachable from
[`Novikov.All`](Novikov/All.lean); see the [import audit](scripts/check_imports.py).

## Acknowledgements

The formalization was entirely written by AI agents, under minimal human guidance.
