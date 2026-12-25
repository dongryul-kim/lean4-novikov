module

public import Novikov.Descent.Abstract.Descent.Pullback
public import Mathlib.Algebra.Group.Ext

/-! # Homomorphisms of cosimplicial rings and base change of descent data

A `CosimplicialRingHom C D` is a level-by-level ring homomorphism commuting with
all face maps.  Such a homomorphism lets us base change a descent datum over `C`
to a descent datum over `D`.

The two main applications are:
* the coefficientwise embedding `realC (∀ i, K i) → prodRealC K`, and
* the projections `prodRealC K → realC (K i)`,

used to reduce descent over a product of fields to descent over each field. -/

@[expose] public section

namespace Novikov.Descent.Abstract

/-- A homomorphism of face-only cosimplicial rings truncated to levels 1–3:
ring maps on each level commuting with all five retained face maps. -/
structure CosimplicialRingHom (C D : CosimplicialRing) where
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

namespace CosimplicialRingHom

variable {C D E : CosimplicialRing}

/-- Two cosimplicial-ring homomorphisms are equal when their three level maps
are equal. -/
@[ext]
lemma ext {F G : CosimplicialRingHom C D}
    (h₁ : F.f₁ = G.f₁) (h₂ : F.f₂ = G.f₂) (h₃ : F.f₃ = G.f₃) : F = G := by
  cases F
  cases G
  cases h₁
  cases h₂
  cases h₃
  rfl

@[simp] lemma map_π₁_apply (F : CosimplicialRingHom C D) (x : C.R₁) :
    F.f₂ (C.π₁ x) = D.π₁ (F.f₁ x) := RingHom.congr_fun F.comm_π₁ x

@[simp] lemma map_π₂_apply (F : CosimplicialRingHom C D) (x : C.R₁) :
    F.f₂ (C.π₂ x) = D.π₂ (F.f₁ x) := RingHom.congr_fun F.comm_π₂ x

@[simp] lemma map_π₁₂_apply (F : CosimplicialRingHom C D) (x : C.R₂) :
    F.f₃ (C.π₁₂ x) = D.π₁₂ (F.f₂ x) := RingHom.congr_fun F.comm_π₁₂ x

@[simp] lemma map_π₁₃_apply (F : CosimplicialRingHom C D) (x : C.R₂) :
    F.f₃ (C.π₁₃ x) = D.π₁₃ (F.f₂ x) := RingHom.congr_fun F.comm_π₁₃ x

@[simp] lemma map_π₂₃_apply (F : CosimplicialRingHom C D) (x : C.R₂) :
    F.f₃ (C.π₂₃ x) = D.π₂₃ (F.f₂ x) := RingHom.congr_fun F.comm_π₂₃ x

/-- The identity cosimplicial ring homomorphism. -/
def id (C : CosimplicialRing) : CosimplicialRingHom C C where
  f₁ := RingHom.id _
  f₂ := RingHom.id _
  f₃ := RingHom.id _
  comm_π₁ := by ext x; rfl
  comm_π₂ := by ext x; rfl
  comm_π₁₂ := by ext x; rfl
  comm_π₁₃ := by ext x; rfl
  comm_π₂₃ := by ext x; rfl

/-- Composition of cosimplicial ring homomorphisms. -/
def comp (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    CosimplicialRingHom C E where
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
@[simp] lemma comp_f₁ (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    (G.comp F).f₁ = G.f₁.comp F.f₁ := rfl
@[simp] lemma comp_f₂ (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    (G.comp F).f₂ = G.f₂.comp F.f₂ := rfl
@[simp] lemma comp_f₃ (G : CosimplicialRingHom D E) (F : CosimplicialRingHom C D) :
    (G.comp F).f₃ = G.f₃.comp F.f₃ := rfl

@[simp]
lemma comp_id (F : CosimplicialRingHom C D) : F.comp (id C) = F := by
  ext <;> rfl

@[simp]
lemma id_comp (F : CosimplicialRingHom C D) : (id D).comp F = F := by
  ext <;> rfl

@[simp]
lemma comp_assoc {H : CosimplicialRing} (F : CosimplicialRingHom C D)
    (G : CosimplicialRingHom D E) (K : CosimplicialRingHom E H) :
    (K.comp G).comp F = K.comp (G.comp F) := by
  ext <;> rfl

end CosimplicialRingHom

end Novikov.Descent.Abstract
