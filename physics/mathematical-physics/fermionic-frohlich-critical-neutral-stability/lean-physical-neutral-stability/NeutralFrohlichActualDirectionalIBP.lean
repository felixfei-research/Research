import NeutralFrohlichActualIntegratedHardy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integration of a genuine directional derivative of any compactly
supported scalar C¹ field on physical Euclidean space gives zero.
Proof by translation invariance of Lebesgue integration and an actual
integrable compact domination of the derivative under the integral. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace NeutralFrohlichGram

theorem actual_directional_integral_zero (f : PhysSpace → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : PhysSpace) :
    (∫ x,fderiv ℝ f x v) = 0 := by
  let df := fderiv ℝ f
  have hdcont : Continuous df := (contDiff_one_iff_fderiv.mp hf).2
  have hdc : HasCompactSupport df := hc.fderiv ℝ
  obtain ⟨R,hR⟩ := hdc.isCompact.isBounded.subset_closedBall (0:PhysSpace)
  obtain ⟨C,hC⟩ : BddAbove ((fun x => ‖df x‖) '' tsupport df) :=
    hdc.isCompact.bddAbove_image hdcont.norm.continuousOn
  let C0 := max C 0
  have hG : ∀ y : PhysSpace, ‖df y‖ ≤ C0 := by
    intro y
    by_cases hy : y∈tsupport df
    · exact (hC ⟨y,hy,rfl⟩).trans (le_max_left _ _)
    · have hz : df y = 0 := by
        by_contra h
        exact hy (subset_closure h)
      simp only [hz,norm_zero,C0]
      exact le_max_right _ _
  let K := closedBall (0:PhysSpace) (R+‖v‖)
  let bound : PhysSpace→ℝ := K.indicator (fun _ => C0*‖v‖)
  have hBound : Integrable bound volume := by
    rw [show bound = K.indicator (fun _ => C0*‖v‖) from rfl,integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall (0:PhysSpace) (R+‖v‖)).measure_ne_top
  let F := fun t : ℝ => fun x : PhysSpace => f (x+t • v)
  let F' := fun t : ℝ => fun x : PhysSpace => df (x+t • v) v
  have hF : ∀ t, Continuous (F t) := fun t => hf.continuous.comp (continuous_id.add continuous_const)
  have hD : ∀ t,Continuous (F' t) := by
    intro t
    exact (hdcont.comp (continuous_id.add continuous_const)).clm_apply continuous_const
  have hF0 : Integrable (F 0) volume := by
    simpa [F] using hf.continuous.integrable_of_hasCompactSupport hc
  have hDom : ∀ᵐ x ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) 1,‖F' t x‖≤bound x := by
    apply Eventually.of_forall
    intro x t ht
    by_cases hx : x∈K
    · rw [show bound x= C0*‖v‖ from indicator_of_mem hx _]
      exact ((df (x+t • v)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _))
    · have hx' : R+‖v‖ < ‖x‖ := by
        simpa [K,mem_closedBall,dist_zero_right] using lt_of_not_ge (show ¬ ‖x‖≤R+‖v‖ from by simpa [K,mem_closedBall,dist_zero_right] using hx)
      have ht' : |t| < 1 := by simpa [mem_ball,Real.dist_eq] using ht
      have htNorm : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right ht'.le (norm_nonneg v)
      have htri : ‖x‖ ≤ ‖x+t • v‖+‖t • v‖ := by
        have h := norm_sub_le (x+t • v) (t • v)
        simpa using h
      have hOut : x+t • v ∉ tsupport df := by
        intro hh
        have hh' := hR hh
        rw [mem_closedBall,dist_zero_right] at hh'
        linarith
      have hz : df (x+t • v)=0 := by
        by_contra hh
        exact hOut (subset_closure hh)
      rw [show bound x = 0 from indicator_of_notMem hx _]
      simp [F',hz]
  have hDiff : ∀ᵐ x ∂(volume:Measure PhysSpace),∀ t∈ball (0:ℝ) 1,
      HasDerivAt (fun z => F z x) (F' t x) t := by
    apply Eventually.of_forall
    intro x t ht
    have hg : HasDerivAt (fun t : ℝ => x+t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hf.differentiable (by norm_num) (x+t • v)).hasFDerivAt.comp_hasDerivAt t hg)
  obtain ⟨_,hDer⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hF0
    (F' := F') (hD 0).aestronglyMeasurable hDom hBound hDiff
  have he : (fun t => ∫ x,F t x) = fun _ : ℝ => ∫ x,f x := by
    funext t
    simpa [F,sub_neg_eq_add] using integral_sub_right_eq_self (μ := volume) f (-(t • v))
  rw [he] at hDer
  have hz := hDer.deriv.symm.trans (hasDerivAt_const (0:ℝ) (∫ x,f x)).deriv
  simpa [F',df] using hz

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_directional_integral_zero
