module

public import Novikov.Descent.Abstract.BaseChange.RingHom
public import Novikov.Descent.Abstract.Constant.Basic

/-!
# Homomorphisms of augmented cosimplicial rings
-/

@[expose] public section

namespace Novikov.Descent.Abstract

/-- A morphism of extended face-only cosimplicial rings, consisting of a
cosimplicial morphism at levels one through three and a compatible level-zero
map. -/
structure ExtendedCosimplicialRingHom (E D : ExtendedCosimplicialRing)
    extends CosimplicialRingHom E.toCosimplicialRing D.toCosimplicialRing where
  /-- Component on the level-zero ring. -/
  f₀ : E.R₀ →+* D.R₀
  /-- Compatibility of the level-zero component with the augmentation. -/
  comm_π₀ : f₁.comp E.π₀ = D.π₀.comp f₀

namespace ExtendedCosimplicialRingHom

variable {E D H : ExtendedCosimplicialRing}

/-- Two extended cosimplicial-ring homomorphisms are equal when their four
level maps are equal. -/
@[ext]
lemma ext {F G : ExtendedCosimplicialRingHom E D}
    (h₀ : F.f₀ = G.f₀) (h₁ : F.f₁ = G.f₁)
    (h₂ : F.f₂ = G.f₂) (h₃ : F.f₃ = G.f₃) : F = G := by
  have h : F.toCosimplicialRingHom = G.toCosimplicialRingHom :=
    CosimplicialRingHom.ext h₁ h₂ h₃
  cases F
  cases G
  cases h₀
  cases h
  rfl

@[simp]
lemma map_π₀_apply (F : ExtendedCosimplicialRingHom E D) (x : E.R₀) :
    F.f₁ (E.π₀ x) = D.π₀ (F.f₀ x) :=
  RingHom.congr_fun F.comm_π₀ x

/-- The identity morphism of an extended cosimplicial ring. -/
def id (E : ExtendedCosimplicialRing) : ExtendedCosimplicialRingHom E E where
  toCosimplicialRingHom := CosimplicialRingHom.id E.toCosimplicialRing
  f₀ := RingHom.id _
  comm_π₀ := by ext x; rfl

/-- Composition of morphisms of extended cosimplicial rings. -/
def comp (G : ExtendedCosimplicialRingHom D H)
    (F : ExtendedCosimplicialRingHom E D) : ExtendedCosimplicialRingHom E H where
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
    (id E).toCosimplicialRingHom = CosimplicialRingHom.id E.toCosimplicialRing := rfl
@[simp] lemma comp_f₀ (G : ExtendedCosimplicialRingHom D H)
    (F : ExtendedCosimplicialRingHom E D) : (G.comp F).f₀ = G.f₀.comp F.f₀ := rfl
@[simp] lemma comp_f₁ (G : ExtendedCosimplicialRingHom D H)
    (F : ExtendedCosimplicialRingHom E D) : (G.comp F).f₁ = G.f₁.comp F.f₁ := rfl
@[simp] lemma comp_f₂ (G : ExtendedCosimplicialRingHom D H)
    (F : ExtendedCosimplicialRingHom E D) : (G.comp F).f₂ = G.f₂.comp F.f₂ := rfl
@[simp] lemma comp_f₃ (G : ExtendedCosimplicialRingHom D H)
    (F : ExtendedCosimplicialRingHom E D) : (G.comp F).f₃ = G.f₃.comp F.f₃ := rfl
@[simp] lemma comp_toCosimplicialRingHom (G : ExtendedCosimplicialRingHom D H)
    (F : ExtendedCosimplicialRingHom E D) :
    (G.comp F).toCosimplicialRingHom =
      G.toCosimplicialRingHom.comp F.toCosimplicialRingHom := rfl

@[simp]
lemma comp_id (F : ExtendedCosimplicialRingHom E D) : F.comp (id E) = F := by
  ext <;> rfl

@[simp]
lemma id_comp (F : ExtendedCosimplicialRingHom E D) : (id D).comp F = F := by
  ext <;> rfl

@[simp]
lemma comp_assoc {K : ExtendedCosimplicialRing}
    (F : ExtendedCosimplicialRingHom E D)
    (G : ExtendedCosimplicialRingHom D H)
    (L : ExtendedCosimplicialRingHom H K) :
    (L.comp G).comp F = L.comp (G.comp F) := by
  ext <;> rfl

end ExtendedCosimplicialRingHom

end Novikov.Descent.Abstract
