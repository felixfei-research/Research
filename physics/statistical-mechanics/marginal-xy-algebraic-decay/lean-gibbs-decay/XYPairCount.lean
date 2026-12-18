import XYMetric
open Finset
noncomputable section
namespace MarginalXY

theorem actual_pair_count {V : Type*} (P : Finset (V × V)) (S : Finset V) (T : V → Finset V)
    (R : ℕ) (h : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ T p.1)
    (hT : ∀ u ∈ S, (T u).card ≤ R) :
    P.card ≤ S.card*R := by
  classical
  have hm : Set.MapsTo Prod.fst (P : Set (V × V)) (S : Set V) := fun p hp => (h p hp).1
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _u ∈ S, R := by
      apply sum_le_sum
      intro u hu
      refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hT u hu)
      · intro p hp
        have ht := mem_filter.mp hp
        simpa [ht.2] using (h p ht.1).2
      · intro p hp q hq he
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
    _ = _ := by simp

theorem lattice_bond_ring_count (P : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (V : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (r s : ℕ)
    (h : ∀ p ∈ P, p.1 ∈ V ∧ p.2 ∈ V ∧ latticeDistance p.1 c ≤ r ∧
      latticeDistance p.2 p.1 ≤ s) :
    P.card ≤ (2*r+1)^2*(2*s+1)^2 := by
  let S := V.filter (fun v => latticeDistance v c ≤ r)
  let T := fun u => V.filter (fun v => latticeDistance v u ≤ s)
  have hc := actual_pair_count P S T ((2*s+1)^2)
    (fun p hp => by
      obtain ⟨h1,h2,h3,h4⟩ := h p hp
      exact ⟨mem_filter.mpr ⟨h1,h3⟩,mem_filter.mpr ⟨h2,h4⟩⟩)
    (fun u _ => lattice_annulus_count V u s)
  exact hc.trans (Nat.mul_le_mul_right _ (lattice_annulus_count V c r))

theorem torus_bond_ring_count {L : ℕ} (P : Finset ((Fin L × Fin L) × (Fin L × Fin L)))
    (V : Finset (Fin L × Fin L)) (c : Fin L × Fin L) (r s : ℕ)
    (h : ∀ p ∈ P, p.1 ∈ V ∧ p.2 ∈ V ∧ torusDistance c p.1 ≤ r ∧
      torusDistance p.1 p.2 ≤ s) :
    P.card ≤ (2*r+1)^2*(2*s+1)^2 := by
  let S := V.filter (fun v => torusDistance c v ≤ r)
  let T := fun u => V.filter (fun v => torusDistance u v ≤ s)
  have hc := actual_pair_count P S T ((2*s+1)^2)
    (fun p hp => by
      obtain ⟨h1,h2,h3,h4⟩ := h p hp
      exact ⟨mem_filter.mpr ⟨h1,h3⟩,mem_filter.mpr ⟨h2,h4⟩⟩)
    (fun u _ => torus_annulus_count V u s)
  exact hc.trans (Nat.mul_le_mul_right _ (torus_annulus_count V c r))

theorem dyadic_card_factor (j : ℕ) : ((2*(2^(j+1):ℕ)+1)^2:ℕ) ≤ 25*(2^j)^2 := by
  have hp : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  rw [show (2^(j+1):ℕ)=2^j*2 from pow_succ 2 j]
  calc
    _ ≤ (5*(2:ℕ)^j)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

#print axioms lattice_bond_ring_count
#print axioms torus_bond_ring_count
#print axioms dyadic_card_factor
end MarginalXY
