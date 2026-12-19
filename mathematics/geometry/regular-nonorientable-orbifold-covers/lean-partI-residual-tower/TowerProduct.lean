import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic
noncomputable section
open Function
namespace OrbifoldResidual
open Classical

theorem new_factor_on_old_kernel {G A B : Type*} [Group G] [Group A] [Group B]
    [Finite A] [Finite B] [IsSimpleGroup B] (f : G→*A) (g : G→*B)
    (hf : Surjective f) (hg : Surjective g) (hCard : Nat.card A<Nat.card B) :
    f.ker.map g = ⊤ := by
  rcases ((inferInstance : f.ker.Normal).map g hg).eq_bot_or_eq_top with h|h
  · have hk : f.ker≤g.ker := (Subgroup.map_eq_bot_iff f.ker).mp h
    let α := MonoidHom.liftOfSurjective f hf ⟨g,hk⟩
    have hα : ∀ x,α (f x)=g x := by
      intro x
      simp [α]
    have hs : Surjective α := by
      intro b
      obtain ⟨x,rfl⟩ := hg b
      exact ⟨f x,hα x⟩
    exact (hCard.not_ge (Nat.card_le_card_of_surjective α hs)).elim
  · exact h

theorem tower_product_surjective {G A B : Type*} [Group G] [Group A] [Group B]
    [Finite A] [Finite B] [IsSimpleGroup B] (f : G→*A) (g : G→*B)
    (hf : Surjective f) (hg : Surjective g) (hCard : Nat.card A<Nat.card B) :
    Surjective (f.prod g) := by
  intro q
  obtain ⟨x,hx⟩ := hf q.1
  have hm : (g x)⁻¹*q.2 ∈ f.ker.map g := by rw [new_factor_on_old_kernel f g hf hg hCard]; trivial
  obtain ⟨y,hy,hgy⟩ := Subgroup.mem_map.mp hm
  refine ⟨x*y,Prod.ext ?_ ?_⟩
  · change f (x*y)=q.1
    rw [map_mul,hx,show f y=1 from hy,mul_one]
  · change g (x*y)=q.2
    rw [map_mul,hgy,mul_inv_cancel_left]

end OrbifoldResidual
