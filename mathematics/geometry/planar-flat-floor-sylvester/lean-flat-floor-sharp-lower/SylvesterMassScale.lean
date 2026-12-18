import SylvesterAffineLaw
import SylvesterActualRecurrence

open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SylvesterTriangle

theorem massLaw_times (m : ℕ) (K : Set Plane) (h₀ : volume K ≠ 0) (ht : volume K ≠ ⊤) :
    massLaw m K = (volume K)^m • iidLaw m K := by
  letI : IsProbabilityMeasure (uniformOn K) := uniformOn_probability K h₀ ht
  unfold massLaw
  apply Measure.pi_eq
  intro s hs
  have H (i : Fin m) : (volume : Measure Plane).restrict K (s i) =
      volume K * uniformOn K (s i) := by
    simp only [uniformOn,Measure.smul_apply,smul_eq_mul,←mul_assoc,ENNReal.mul_inv_cancel h₀ ht,one_mul]
  change (volume K)^m * (Measure.pi (fun _ : Fin m => uniformOn K)) (univ.pi s) = _
  rw [Measure.pi_pi]
  simp only [H,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem massSuccess_times (m : ℕ) (K : Set Plane) (h₀ : volume K ≠ 0) (ht : volume K ≠ ⊤)
    (A B : Plane) :
    massSuccess m K A B = (volume K)^m * (iidLaw m K (success A B)) := by
  rw [massSuccess,massLaw_times m K h₀ ht,Measure.smul_apply,smul_eq_mul]

theorem measure_ae_eq_preserves_uniform {K L : Set Plane} (h : K =ᵐ[(volume : Measure Plane)] L) :
    uniformOn K = uniformOn L := by rw [uniformOn,uniformOn,measure_congr h,Measure.restrict_congr_set h]

theorem measure_ae_eq_preserves_success {K L : Set Plane} (h : K =ᵐ[(volume : Measure Plane)] L)
    (m : ℕ) (A B : Plane) :
    successProbability m K A B = successProbability m L A B := by
  simp only [successProbability,iidLaw,measure_ae_eq_preserves_uniform h]

end SylvesterTriangle
