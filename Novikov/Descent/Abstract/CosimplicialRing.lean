module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Defs

/-!
# Descent data over a cosimplicial ring

A *cosimplicial ring* (truncated to levels 1–3) consists of three rings
`R₁, R₂, R₃` together with ring homomorphisms

```
       π₁
  R₁ ------> R₂
       π₂

           π₁₂
         ------>
  R₁  →  R₂  π₁₃  R₃
         ------>
           π₂₃

  R₁ ------> R₃
       ρ₁, ρ₂, ρ₃
```

satisfying the composition identities
  ρ₁ = π₁₂ ∘ π₁ = π₁₃ ∘ π₁
  ρ₂ = π₁₂ ∘ π₂ = π₂₃ ∘ π₁
  ρ₃ = π₁₃ ∘ π₂ = π₂₃ ∘ π₂
-/

@[expose] public section

namespace Novikov.Descent.Abstract

-- The three ring universes appear together in the structure type but separately in its fields.
/-- A cosimplicial ring truncated to levels 1–3.

This is a face-only truncation: it contains exactly the listed coface maps, not
all maps of a truncated simplex category and no degeneracy maps. The composites
`ρ_i : R₁ → R₃` are *defined* by specific compositions of the face maps, with
three propositional identifications among the alternate compositions (one per
`ρ_i`). Choosing definitions rather than fields lets `pullbackMap₂₃` be a
clean term-mode definition (no `rw`). -/
structure CosimplicialRing where
  /-- The level-one coefficient ring. -/
  R₁ : Type*
  /-- The level-two ring on which descent isomorphisms live. -/
  R₂ : Type*
  /-- The level-three ring on which the cocycle identity lives. -/
  R₃ : Type*
  [instR₁ : CommRing R₁]
  [instR₂ : CommRing R₂]
  [instR₃ : CommRing R₃]
  /-- The first face map from level one to level two. -/
  π₁ : R₁ →+* R₂
  /-- The second face map from level one to level two. -/
  π₂ : R₁ →+* R₂
  /-- The `π₁₂` face map from level two to level three. -/
  π₁₂ : R₂ →+* R₃
  /-- The `π₁₃` face map from level two to level three. -/
  π₁₃ : R₂ →+* R₃
  /-- The `π₂₃` face map from level two to level three. -/
  π₂₃ : R₂ →+* R₃
  /-- ρ₁ has two equivalent expressions; this is the one not picked as the def. -/
  π₁₃_π₁_eq_π₁₂_π₁ : π₁₃.comp π₁ = π₁₂.comp π₁
  /-- ρ₂ has two equivalent expressions; this is the one not picked as the def. -/
  π₁₂_π₂_eq_π₂₃_π₁ : π₁₂.comp π₂ = π₂₃.comp π₁
  /-- ρ₃ has two equivalent expressions; this is the one not picked as the def. -/
  π₁₃_π₂_eq_π₂₃_π₂ : π₁₃.comp π₂ = π₂₃.comp π₂

variable (C : CosimplicialRing)

-- Export the instances
attribute [instance] CosimplicialRing.instR₁ CosimplicialRing.instR₂ CosimplicialRing.instR₃

/-- The composite `R₁ → R₂ → R₃` along `π₁` then `π₁₂`. -/
def CosimplicialRing.ρ₁ (C : CosimplicialRing) : C.R₁ →+* C.R₃ := C.π₁₂.comp C.π₁
/-- The composite `R₁ → R₂ → R₃` along `π₁` then `π₂₃`. -/
def CosimplicialRing.ρ₂ (C : CosimplicialRing) : C.R₁ →+* C.R₃ := C.π₂₃.comp C.π₁
/-- The composite `R₁ → R₂ → R₃` along `π₂` then `π₂₃`. -/
def CosimplicialRing.ρ₃ (C : CosimplicialRing) : C.R₁ →+* C.R₃ := C.π₂₃.comp C.π₂

lemma CosimplicialRing.ρ₁_eq_π₁₂_π₁ : C.ρ₁ = C.π₁₂.comp C.π₁ := rfl
lemma CosimplicialRing.ρ₁_eq_π₁₃_π₁ : C.ρ₁ = C.π₁₃.comp C.π₁ := C.π₁₃_π₁_eq_π₁₂_π₁.symm
lemma CosimplicialRing.ρ₂_eq_π₂₃_π₁ : C.ρ₂ = C.π₂₃.comp C.π₁ := rfl
lemma CosimplicialRing.ρ₂_eq_π₁₂_π₂ : C.ρ₂ = C.π₁₂.comp C.π₂ := C.π₁₂_π₂_eq_π₂₃_π₁.symm
lemma CosimplicialRing.ρ₃_eq_π₂₃_π₂ : C.ρ₃ = C.π₂₃.comp C.π₂ := rfl
lemma CosimplicialRing.ρ₃_eq_π₁₃_π₂ : C.ρ₃ = C.π₁₃.comp C.π₂ := C.π₁₃_π₂_eq_π₂₃_π₂.symm

-- The four ring universes appear together in the structure type but separately in its fields.
/-- An extended face-only cosimplicial ring adds a level-zero ring `R₀` and
an augmentation `R₀ → R₁` such that the two extensions `R₀ → R₁ → R₂`
agree. It retains no degeneracy maps. -/
structure ExtendedCosimplicialRing extends CosimplicialRing where
  /-- The level-zero ring from which constant descent data are induced. -/
  R₀ : Type*
  [instR₀ : CommRing R₀]
  /-- The augmentation from level zero to level one. -/
  π₀ : R₀ →+* R₁
  /-- The two level-two composites of the augmentation agree. -/
  π₁_π₀_eq_π₂_π₀ : π₁.comp π₀ = π₂.comp π₀

attribute [instance] ExtendedCosimplicialRing.instR₀

variable (E : ExtendedCosimplicialRing)

/-- For an extended cosimplicial ring, the composite `ρ₂ ∘ π₀` agrees with
`ρ₁ ∘ π₀`: both reduce to `π₁₂ ∘ π₁ ∘ π₀` using `π₁ ∘ π₀ = π₂ ∘ π₀`. -/
lemma ExtendedCosimplicialRing.ρ₂_comp_π₀_eq :
    E.toCosimplicialRing.ρ₂.comp E.π₀ = E.toCosimplicialRing.ρ₁.comp E.π₀ := by
  dsimp [CosimplicialRing.ρ₁, CosimplicialRing.ρ₂]
  calc
    (E.toCosimplicialRing.π₂₃.comp E.toCosimplicialRing.π₁).comp E.π₀
        = (E.toCosimplicialRing.π₁₂.comp E.toCosimplicialRing.π₂).comp E.π₀ := by
      rw [E.toCosimplicialRing.π₁₂_π₂_eq_π₂₃_π₁.symm]
    _ = E.toCosimplicialRing.π₁₂.comp (E.toCosimplicialRing.π₂.comp E.π₀) := by
      rw [RingHom.comp_assoc]
    _ = E.toCosimplicialRing.π₁₂.comp (E.toCosimplicialRing.π₁.comp E.π₀) := by
      rw [E.π₁_π₀_eq_π₂_π₀]
    _ = (E.toCosimplicialRing.π₁₂.comp E.toCosimplicialRing.π₁).comp E.π₀ := by
      rw [RingHom.comp_assoc]

/-- For an extended cosimplicial ring, the composite `ρ₃ ∘ π₀` agrees with
`ρ₁ ∘ π₀`: both reduce to `π₁₂ ∘ π₁ ∘ π₀` using `π₁ ∘ π₀ = π₂ ∘ π₀` and the
cosimplicial identities. -/
lemma ExtendedCosimplicialRing.ρ₃_comp_π₀_eq :
    E.toCosimplicialRing.ρ₃.comp E.π₀ = E.toCosimplicialRing.ρ₁.comp E.π₀ := by
  dsimp [CosimplicialRing.ρ₁, CosimplicialRing.ρ₃]
  calc
    (E.toCosimplicialRing.π₂₃.comp E.toCosimplicialRing.π₂).comp E.π₀
        = (E.toCosimplicialRing.π₁₃.comp E.toCosimplicialRing.π₂).comp E.π₀ := by
      rw [E.toCosimplicialRing.π₁₃_π₂_eq_π₂₃_π₂.symm]
    _ = E.toCosimplicialRing.π₁₃.comp (E.toCosimplicialRing.π₂.comp E.π₀) := by
      rw [RingHom.comp_assoc]
    _ = E.toCosimplicialRing.π₁₃.comp (E.toCosimplicialRing.π₁.comp E.π₀) := by
      rw [E.π₁_π₀_eq_π₂_π₀]
    _ = (E.toCosimplicialRing.π₁₃.comp E.toCosimplicialRing.π₁).comp E.π₀ := by
      rw [RingHom.comp_assoc]
    _ = (E.toCosimplicialRing.π₁₂.comp E.toCosimplicialRing.π₁).comp E.π₀ := by
      rw [E.toCosimplicialRing.π₁₃_π₁_eq_π₁₂_π₁]

/-- A homomorphism of face-only cosimplicial rings truncated to levels 1–3:
ring maps on each level commuting with all five retained face maps. -/
structure CosimplicialRing.Hom (C D : CosimplicialRing) where
  /-- Component on the level-one ring. -/
  f₁ : C.R₁ →+* D.R₁
  /-- Component on the level-two ring. -/
  f₂ : C.R₂ →+* D.R₂
  /-- Component on the level-three ring. -/
  f₃ : C.R₃ →+* D.R₃
  /-- Compatibility with the first level-one face map. -/
  comm_π₁ : f₂.comp C.π₁ = D.π₁.comp f₁
  /-- Compatibility with the second level-one face map. -/
  comm_π₂ : f₂.comp C.π₂ = D.π₂.comp f₁
  /-- Compatibility with the `π₁₂` level-two face map. -/
  comm_π₁₂ : f₃.comp C.π₁₂ = D.π₁₂.comp f₂
  /-- Compatibility with the `π₁₃` level-two face map. -/
  comm_π₁₃ : f₃.comp C.π₁₃ = D.π₁₃.comp f₂
  /-- Compatibility with the `π₂₃` level-two face map. -/
  comm_π₂₃ : f₃.comp C.π₂₃ = D.π₂₃.comp f₂

namespace CosimplicialRing.Hom

variable {C D E : CosimplicialRing}

/-- Two cosimplicial-ring homomorphisms are equal when their three level maps
are equal. -/
@[ext]
lemma ext {F G : CosimplicialRing.Hom C D}
    (h₁ : F.f₁ = G.f₁) (h₂ : F.f₂ = G.f₂) (h₃ : F.f₃ = G.f₃) : F = G := by
  cases F
  cases G
  cases h₁
  cases h₂
  cases h₃
  rfl

@[simp] lemma map_π₁_apply (F : CosimplicialRing.Hom C D) (x : C.R₁) :
    F.f₂ (C.π₁ x) = D.π₁ (F.f₁ x) := RingHom.congr_fun F.comm_π₁ x

@[simp] lemma map_π₂_apply (F : CosimplicialRing.Hom C D) (x : C.R₁) :
    F.f₂ (C.π₂ x) = D.π₂ (F.f₁ x) := RingHom.congr_fun F.comm_π₂ x

@[simp] lemma map_π₁₂_apply (F : CosimplicialRing.Hom C D) (x : C.R₂) :
    F.f₃ (C.π₁₂ x) = D.π₁₂ (F.f₂ x) := RingHom.congr_fun F.comm_π₁₂ x

@[simp] lemma map_π₁₃_apply (F : CosimplicialRing.Hom C D) (x : C.R₂) :
    F.f₃ (C.π₁₃ x) = D.π₁₃ (F.f₂ x) := RingHom.congr_fun F.comm_π₁₃ x

@[simp] lemma map_π₂₃_apply (F : CosimplicialRing.Hom C D) (x : C.R₂) :
    F.f₃ (C.π₂₃ x) = D.π₂₃ (F.f₂ x) := RingHom.congr_fun F.comm_π₂₃ x

/-- The identity cosimplicial ring homomorphism. -/
def id (C : CosimplicialRing) : CosimplicialRing.Hom C C where
  f₁ := RingHom.id _
  f₂ := RingHom.id _
  f₃ := RingHom.id _
  comm_π₁ := by ext x; rfl
  comm_π₂ := by ext x; rfl
  comm_π₁₂ := by ext x; rfl
  comm_π₁₃ := by ext x; rfl
  comm_π₂₃ := by ext x; rfl

/-- Composition of cosimplicial ring homomorphisms. -/
def comp (G : CosimplicialRing.Hom D E) (F : CosimplicialRing.Hom C D) :
    CosimplicialRing.Hom C E where
  f₁ := G.f₁.comp F.f₁
  f₂ := G.f₂.comp F.f₂
  f₃ := G.f₃.comp F.f₃
  comm_π₁ := by ext x; simp [RingHom.comp_apply]
  comm_π₂ := by ext x; simp [RingHom.comp_apply]
  comm_π₁₂ := by ext x; simp [RingHom.comp_apply]
  comm_π₁₃ := by ext x; simp [RingHom.comp_apply]
  comm_π₂₃ := by ext x; simp [RingHom.comp_apply]

@[simp] lemma id_f₁ (C : CosimplicialRing) : (id C).f₁ = RingHom.id _ := rfl
@[simp] lemma id_f₂ (C : CosimplicialRing) : (id C).f₂ = RingHom.id _ := rfl
@[simp] lemma id_f₃ (C : CosimplicialRing) : (id C).f₃ = RingHom.id _ := rfl
@[simp] lemma comp_f₁ (G : CosimplicialRing.Hom D E) (F : CosimplicialRing.Hom C D) :
    (G.comp F).f₁ = G.f₁.comp F.f₁ := rfl
@[simp] lemma comp_f₂ (G : CosimplicialRing.Hom D E) (F : CosimplicialRing.Hom C D) :
    (G.comp F).f₂ = G.f₂.comp F.f₂ := rfl
@[simp] lemma comp_f₃ (G : CosimplicialRing.Hom D E) (F : CosimplicialRing.Hom C D) :
    (G.comp F).f₃ = G.f₃.comp F.f₃ := rfl

@[simp]
lemma comp_id (F : CosimplicialRing.Hom C D) : F.comp (id C) = F := by
  ext <;> rfl

@[simp]
lemma id_comp (F : CosimplicialRing.Hom C D) : (id D).comp F = F := by
  ext <;> rfl

@[simp]
lemma comp_assoc {H : CosimplicialRing} (F : CosimplicialRing.Hom C D)
    (G : CosimplicialRing.Hom D E) (K : CosimplicialRing.Hom E H) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  ext <;> rfl

end CosimplicialRing.Hom

/-- A morphism of extended face-only cosimplicial rings, consisting of a
cosimplicial morphism at levels one through three and a compatible level-zero
map. -/
structure ExtendedCosimplicialRing.Hom (E D : ExtendedCosimplicialRing)
    extends toCosimplicialRingHom :
      CosimplicialRing.Hom E.toCosimplicialRing D.toCosimplicialRing where
  /-- Component on the level-zero ring. -/
  f₀ : E.R₀ →+* D.R₀
  /-- Compatibility of the level-zero component with the augmentation. -/
  comm_π₀ : f₁.comp E.π₀ = D.π₀.comp f₀

namespace ExtendedCosimplicialRing.Hom

variable {E D H : ExtendedCosimplicialRing}

/-- Two extended cosimplicial-ring homomorphisms are equal when their four
level maps are equal. -/
@[ext]
lemma ext {F G : ExtendedCosimplicialRing.Hom E D}
    (h₀ : F.f₀ = G.f₀) (h₁ : F.f₁ = G.f₁)
    (h₂ : F.f₂ = G.f₂) (h₃ : F.f₃ = G.f₃) : F = G := by
  have h : F.toCosimplicialRingHom = G.toCosimplicialRingHom :=
    CosimplicialRing.Hom.ext h₁ h₂ h₃
  cases F
  cases G
  cases h₀
  cases h
  rfl

@[simp]
lemma map_π₀_apply (F : ExtendedCosimplicialRing.Hom E D) (x : E.R₀) :
    F.f₁ (E.π₀ x) = D.π₀ (F.f₀ x) :=
  RingHom.congr_fun F.comm_π₀ x

/-- The identity morphism of an extended cosimplicial ring. -/
def id (E : ExtendedCosimplicialRing) : ExtendedCosimplicialRing.Hom E E where
  toCosimplicialRingHom := CosimplicialRing.Hom.id E.toCosimplicialRing
  f₀ := RingHom.id _
  comm_π₀ := by ext x; rfl

/-- Composition of morphisms of extended cosimplicial rings. -/
def comp (G : ExtendedCosimplicialRing.Hom D H)
    (F : ExtendedCosimplicialRing.Hom E D) : ExtendedCosimplicialRing.Hom E H where
  toCosimplicialRingHom := G.toCosimplicialRingHom.comp F.toCosimplicialRingHom
  f₀ := G.f₀.comp F.f₀
  comm_π₀ := by
    ext x
    change G.f₁ (F.f₁ (E.π₀ x)) = H.π₀ (G.f₀ (F.f₀ x))
    rw [F.map_π₀_apply, G.map_π₀_apply]

@[simp] lemma id_f₀ (E : ExtendedCosimplicialRing) : (id E).f₀ = RingHom.id _ := rfl
lemma id_f₁ (E : ExtendedCosimplicialRing) : (id E).f₁ = RingHom.id _ := rfl
lemma id_f₂ (E : ExtendedCosimplicialRing) : (id E).f₂ = RingHom.id _ := rfl
lemma id_f₃ (E : ExtendedCosimplicialRing) : (id E).f₃ = RingHom.id _ := rfl
@[simp] lemma id_toCosimplicialRingHom (E : ExtendedCosimplicialRing) :
    (id E).toCosimplicialRingHom = CosimplicialRing.Hom.id E.toCosimplicialRing := rfl
@[simp] lemma comp_f₀ (G : ExtendedCosimplicialRing.Hom D H)
    (F : ExtendedCosimplicialRing.Hom E D) : (G.comp F).f₀ = G.f₀.comp F.f₀ := rfl
@[simp] lemma comp_f₁ (G : ExtendedCosimplicialRing.Hom D H)
    (F : ExtendedCosimplicialRing.Hom E D) : (G.comp F).f₁ = G.f₁.comp F.f₁ := rfl
@[simp] lemma comp_f₂ (G : ExtendedCosimplicialRing.Hom D H)
    (F : ExtendedCosimplicialRing.Hom E D) : (G.comp F).f₂ = G.f₂.comp F.f₂ := rfl
@[simp] lemma comp_f₃ (G : ExtendedCosimplicialRing.Hom D H)
    (F : ExtendedCosimplicialRing.Hom E D) : (G.comp F).f₃ = G.f₃.comp F.f₃ := rfl
@[simp] lemma comp_toCosimplicialRingHom (G : ExtendedCosimplicialRing.Hom D H)
    (F : ExtendedCosimplicialRing.Hom E D) :
    (G.comp F).toCosimplicialRingHom =
      G.toCosimplicialRingHom.comp F.toCosimplicialRingHom := rfl

@[simp]
lemma comp_id (F : ExtendedCosimplicialRing.Hom E D) : F.comp (id E) = F := by
  ext <;> rfl

@[simp]
lemma id_comp (F : ExtendedCosimplicialRing.Hom E D) : (id D).comp F = F := by
  ext <;> rfl

@[simp]
lemma comp_assoc {K : ExtendedCosimplicialRing}
    (F : ExtendedCosimplicialRing.Hom E D)
    (G : ExtendedCosimplicialRing.Hom D H)
    (L : ExtendedCosimplicialRing.Hom H K) :
    (L.comp G).comp F = L.comp (G.comp F) := by
  ext <;> rfl

end ExtendedCosimplicialRing.Hom

end Novikov.Descent.Abstract
