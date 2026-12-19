import LondonAccumulatedErrors
open Finset
open scoped BigOperators
namespace LondonUniform
noncomputable section
variable {I : Type*} [LinearOrder I]

def internalW (F : Finset I) (x : I → E3) {C : Type*} [DecidableEq C] (G : I → C) :=
  ∑ e ∈ (edges F).filter (fun e => G e.1 = G e.2), wPair x 6 e

theorem internal_weight_as_fibers (F : Finset I) (x : I → E3)
    {C : Type*} [DecidableEq C] (G : I → C) :
    (∑ c ∈ F.image G, W6 (F.filter (fun i => G i = c)) x) = internalW F x G := by
  classical
  let E := (edges F).filter (fun e => G e.1 = G e.2)
  have he (c : C) : edges (F.filter (fun i => G i = c)) =
      E.filter (fun e => G e.1 = c) := by
    ext e
    rcases e with ⟨i,j⟩
    change (i,j) ∈ edges (F.filter (fun k => G k = c)) ↔ (i,j) ∈ E.filter (fun e => G e.1 = c)
    rw [mem_filter]
    change _ ↔ ((i,j) ∈ (edges F).filter _ ∧ _)
    rw [mem_filter]
    change (i,j) ∈ ((F.filter (fun k => G k = c)) ×ˢ
      (F.filter (fun k => G k = c))).filter (fun e => e.1 < e.2) ↔ _
    rw [mem_filter]
    have m : (i,j) ∈ edges F ↔ (i∈F ∧ j∈F) ∧ i<j := by
      unfold edges
      change (i,j) ∈ (F ×ˢ F).filter (fun e => e.1 < e.2) ↔ _

      rw [mem_filter, Finset.mem_product]
    rw [m, Finset.mem_product, mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨⟨hi, hic⟩, ⟨hj, hjc⟩⟩, hij⟩
      exact ⟨⟨⟨⟨hi,hj⟩,hij⟩,hic.trans hjc.symm⟩,hic⟩
    · rintro ⟨⟨⟨⟨hi,hj⟩,hij⟩,heq⟩,hic⟩
      exact ⟨⟨⟨hi,hic⟩,⟨hj,heq.symm.trans hic⟩⟩,hij⟩
  simp only [W6, he, internalW]
  change (∑ c ∈ F.image G, ∑ e ∈ E.filter (fun e => G e.1 = c), wPair x 6 e) =
    ∑ e ∈ E, wPair x 6 e
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hG : G e.1 ∈ F.image G := mem_image_of_mem G
    (mem_product.1 (mem_filter.1 (mem_filter.1 he).1).1).1
  simp [sum_ite_eq', hG]

theorem internalW_le (F : Finset I) (x : I → E3)
    {C : Type*} [DecidableEq C] (G : I → C) :
    internalW F x G ≤ W6 F x :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun e _ _ => by unfold wPair; positivity)

theorem actual_weighted_energy_assembly (F : Finset I) (x : I → E3)
    {C : Type*} [DecidableEq C] (G : I → C)
    (C6 δ η ζ gap cross cutoff : ℝ) (hC : 0 ≤ C6) (hη : 0≤η)
    (groupEnergy : C → ℝ)
    (hRetain : (1-δ)*W6 F x ≤ internalW F x G)
    (hLocal : ∀ c ∈ F.image G,
      groupEnergy c ≤ -(C6-η)*W6 (F.filter (fun i => G i = c)) x)
    (hEnergy : gap ≤ (∑ c ∈ F.image G, groupEnergy c)+cross+cutoff)
    (hCross : cross+cutoff ≤ ζ*W6 F x) :
    gap ≤ -(C6-(C6*δ+η+ζ))*W6 F x := by
  have h := sum_le_sum hLocal
  rw [← mul_sum, internal_weight_as_fibers F x G] at h
  have h1 := mul_le_mul_of_nonneg_left hRetain hC
  have h2 := mul_le_mul_of_nonneg_left (internalW_le F x G) hη
  linarith only [h,h1,h2,hEnergy,hCross]

#print axioms internal_weight_as_fibers
#print axioms actual_weighted_energy_assembly
end
end LondonUniform
