import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Metric Finset Filter
open scoped ENNReal Topology BigOperators
namespace LondonUniform
noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem packing_by_disjoint_balls {I : Type*} [DecidableEq I]
    (F : Finset I) (x : I → E3) (c : E3) (s R : ℝ)
    (hs : 0<s) (hR : 0≤R)
    (hsep : ∀ i∈F,∀ j∈F,i≠j → s≤dist (x i) (x j))
    (hIn : ∀ i∈F, dist (x i) c ≤ R) :
    (F.card : ℝ) * (s/2)^3 ≤ (R+s/2)^3 := by
  let ρ := s/2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hB : 0<R+ρ := add_pos_of_nonneg_of_pos hR hρ
  let G : I → Set E3 := fun i=> ball (x i) ρ
  have hD : Set.PairwiseDisjoint (↑F : Set I) G := by
    intro i hi j hj hij
    change Disjoint (G i) (G j)
    rw [Set.disjoint_left]
    intro z hz hz'
    have h₁ : dist z (x i) < ρ := hz
    have h₂ : dist z (x j) < ρ := hz'
    have htri := dist_triangle_left (x i) (x j) z
    have hh := hsep i hi j hj hij
    dsimp [ρ] at h₁ h₂
    linarith
  have hU : (⋃ i ∈ F,G i) ⊆ ball c (R+ρ) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i,hi,hzi⟩ := hz
    have hzi' : dist z (x i) < ρ := hzi
    change dist z c < R+ρ
    have htri := dist_triangle z (x i) c
    linarith [hIn i hi]
  have hvol := measure_mono (μ := (volume : Measure E3)) hU
  rw [measure_biUnion_finset hD (fun _ _ => measurableSet_ball)] at hvol
  have hball (z : E3) (r : ℝ) (hr : 0<r) :
      volume (ball z r) = ENNReal.ofReal (r^3) * volume (ball (0:E3) 1) := by
    simpa [finrank_euclideanSpace] using
      (Measure.addHaar_ball_of_pos (volume : Measure E3) z hr)
  let v := (volume : Measure E3) (ball 0 1)
  have hv0 : v≠0 := (measure_ball_pos _ _ zero_lt_one).ne'
  have hvT : v≠⊤ := measure_ball_lt_top.ne
  change (∑ i ∈ F,volume (ball (x i) ρ)) ≤ volume (ball c (R+ρ)) at hvol
  simp_rw [hball _ _ hρ] at hvol
  rw [hball _ _ hB,sum_const,nsmul_eq_mul,← mul_assoc] at hvol
  have hh := (ENNReal.mul_le_mul_right hv0 hvT).1 hvol
  have hF0 : (0:ℝ) ≤ F.card := by positivity
  rw [← ENNReal.ofReal_natCast F.card, ← ENNReal.ofReal_mul hF0] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hh

#print axioms packing_by_disjoint_balls
end
end LondonUniform
