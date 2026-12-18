import NashEstimator
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace NishimoriOrder
open Finset ProbabilityTheory MeasureTheory Set
open scoped BigOperators ENNReal

open Classical in
theorem many_bad_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} (bad : I → Set Ω)
    (hi : iIndepSet bad μ) (q : ℝ≥0∞)
    (hq : ∀ i, μ (bad i) ≤ q) (m : ℕ) :
    μ {x | m ≤ (Finset.univ.filter (fun i => x ∈ bad i)).card} ≤ ((Fintype.card I : ℝ≥0∞)*q)^m := by
  classical
  let T := (univ : Finset I).powersetCard m
  let E (J : Finset I) := ⋂ i ∈ J, bad i
  have hsubset : {x | m ≤ (Finset.univ.filter (fun i => x ∈ bad i)).card} ⊆ ⋃ J ∈ T, E J := by
    intro x hx
    obtain ⟨J,hJ,hm⟩ := Finset.exists_subset_card_eq hx
    refine Set.mem_iUnion.mpr ⟨J,Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,hm⟩
    · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun h => (mem_filter.mp (hJ h)).2
  calc
    _ ≤ μ (⋃ J ∈ T, E J) := measure_mono hsubset
    _ ≤ ∑ J ∈ T, μ (E J) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ T, q^m := by
      apply sum_le_sum
      intro J hJ
      change μ (⋂ i ∈ J, bad i) ≤ _
      rw [hi.meas_biInter]
      calc
        _ ≤ ∏ _ ∈ J, q := Finset.prod_le_prod' (fun i _ => hq i)
        _ = q^m := by rw [prod_const,(mem_powersetCard.mp hJ).2]
    _ ≤ ((Fintype.card I : ℝ≥0∞)*q)^m := by
      rw [sum_const,nsmul_eq_mul,mul_pow]
      apply mul_le_mul_right'
      norm_cast
      simp only [T,card_powersetCard,card_univ]
      exact Nat.choose_le_pow _ _

theorem bad_scale_log (k : ℕ) :
    Real.log (branching k : ℝ) - 10*((k:ℝ)+1)^2 ≤ -((k:ℝ)+1)^2 := by
  have h₂ : Real.log 2 ≤ (7/10:ℝ) := by linarith [Real.log_two_lt_d9]
  have h := mul_le_mul_of_nonneg_left h₂ (show 0≤(k:ℝ)+12 by positivity)
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
  nlinarith [branching_log_upper k, sq_nonneg (k:ℝ)]

theorem bad_child_budget (k : ℕ) :
    ((branching k : ℝ) * badProb k)^(64*(k+1)^2) ≤ badProb (k+1)/2 := by
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hb : (0:ℝ)<branching k := by exact_mod_cast branching_pos k
  rw [badProb, ← Real.exp_log hb, ← Real.exp_add, ← Real.exp_nat_mul]
  rw [badProb, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  push_cast
  have h := mul_le_mul_of_nonneg_left (bad_scale_log k) (show 0≤(64:ℝ)*((k:ℝ)+1)^2 by positivity)
  have H : ((k:ℝ)+2)^2 ≤ 4*((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ)]
  have B : (1:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ)]
  have R := mul_le_mul_of_nonneg_left B (sq_nonneg ((k:ℝ)+1))
  have h₂ : Real.log 2 ≤ (7/10:ℝ) := by linarith [Real.log_two_lt_d9]
  linarith

#print axioms many_bad_bound
#print axioms bad_child_budget
end NishimoriOrder

namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Set

theorem gaussian_children_actual {I J : Type*} [Fintype I] [Fintype J] (m : I × J → ℝ) :
    MeasurePreserving (fun y : I × J → ℝ => fun i j => y (i,j)) (gaussianVector m)
      (Measure.pi (fun i => gaussianVector (fun j => m (i,j)))) := by
  have H : Measurable (fun y : I × J → ℝ => fun i j => y (i,j)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => measurable_pi_apply (i,j)))
  refine ⟨H,?_⟩
  -- An equivalent measure with this property is uniquely determined by the real edge rectangles.
  let g (y : I → J → ℝ) (e : I × J) := y e.1 e.2
  have hg : Measurable g := measurable_pi_lambda _ fun e =>
    (measurable_pi_apply e.2).comp (measurable_pi_apply e.1)
  have E : (Measure.pi (fun i => gaussianVector (fun j => m (i,j)))).map g = gaussianVector m := by
    unfold gaussianVector
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hg (.univ_pi hS)]
    have EQ : g ⁻¹' (Set.univ.pi S) = Set.univ.pi (fun i => Set.univ.pi (fun j => S (i,j))) := by
      ext y
      simp only [mem_preimage, mem_univ_pi]
      exact ⟨fun h i j => h (i,j),fun h e => h e.1 e.2⟩
    rw [EQ, Measure.pi_pi]
    simp_rw [Measure.pi_pi,Fintype.prod_prod_type]
  rw [← E,Measure.map_map H hg]
  exact Measure.map_id

#print axioms gaussian_children_actual
end NishimoriOrder
