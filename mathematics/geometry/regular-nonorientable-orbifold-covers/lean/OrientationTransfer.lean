import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace OrientationTransfer
variable {G Q U : Type*} [Group G] [Group Q] [Group U] [IsSimpleGroup Q]
noncomputable section
theorem positive_image (eps : G →* U) (phi : G →* Q) (C : Subgroup G)
    [C.Normal] [Finite Q] [Finite (G ⧸ C)]
    (surj : Function.Surjective (phi.comp eps.ker.subtype))
    (large : Nat.card (G ⧸ C) < Nat.card Q) :
    ∀ q : Q, ∃ x : G, x ∈ C ∧ eps x = 1 ∧ phi x = q := by
  classical
  let P := eps.ker
  let f := phi.comp P.subtype
  let D := C.comap P.subtype
  have dn : D.Normal := inferInstance
  have hs : Function.Surjective f := surj
  rcases (dn.map f hs).eq_bot_or_eq_top with h | h
  · let lift : Q → P := fun q => Classical.choose (hs q)
    have hl (q : Q) : f (lift q) = q := Classical.choose_spec (hs q)
    let into : Q → G ⧸ C := fun q => QuotientGroup.mk' C (lift q)
    have hi : Function.Injective into := by
      intro x y he
      change QuotientGroup.mk' C (lift x) = QuotientGroup.mk' C (lift y) at he
      have hz : (lift x * (lift y)⁻¹ : P) ∈ D := by
        change ((lift x : G) * (lift y : G)⁻¹) ∈ C
        apply (QuotientGroup.eq_one_iff _).mp
        change QuotientGroup.mk' C ((lift x : G) * (lift y : G)⁻¹) = 1
        rw [map_mul, map_inv, he, mul_inv_cancel]
      have hh : f (lift x * (lift y)⁻¹) ∈ D.map f := ⟨_, hz, rfl⟩
      rw [h, Subgroup.mem_bot, map_mul, map_inv, hl, hl] at hh
      exact mul_inv_eq_one.mp hh
    exact False.elim (Nat.not_le_of_gt large (Nat.card_le_card_of_injective into hi))
  · intro q
    have hq : q ∈ D.map f := by rw [h]; trivial
    obtain ⟨x,hx,he⟩ := hq
    exact ⟨x,hx,x.property,he⟩

theorem kernel_preserves_reverser (eps : G →* U) (phi : G →* Q) (C : Subgroup G)
    [C.Normal] [Finite Q] [Finite (G ⧸ C)]
    (surj : Function.Surjective (phi.comp eps.ker.subtype))
    (large : Nat.card (G ⧸ C) < Nat.card Q)
    (avoid : Set G) (ha : ∀ x ∈ avoid, phi x ≠ 1) :
    (∀ x ∈ avoid, x ∉ C ⊓ phi.ker) ∧
      ((∃ x ∈ C ⊓ phi.ker, eps x ≠ 1) ↔ ∃ x ∈ C, eps x ≠ 1) := by
  constructor
  · intro x hx hk
    exact ha x hx hk.2
  · constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx.1,he⟩
    · rintro ⟨c,hc,he⟩
      obtain ⟨a,hac,hae,hap⟩ := positive_image eps phi C surj large (phi c)
      refine ⟨c * a⁻¹, ⟨C.mul_mem hc (C.inv_mem hac), ?_⟩, ?_⟩
      · change phi (c * a⁻¹) = 1
        rw [map_mul, map_inv, hap, mul_inv_cancel]
      · simpa [hae] using he
end
#print axioms positive_image
#print axioms kernel_preserves_reverser
end OrientationTransfer
