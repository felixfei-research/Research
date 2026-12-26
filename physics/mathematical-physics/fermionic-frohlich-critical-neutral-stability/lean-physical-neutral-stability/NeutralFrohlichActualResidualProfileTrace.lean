import NeutralFrohlichActualShortProfileDerivatives

/-! The actual residual field r_i in (4.3) is the contraction of
the radius derivative profile against the electronic radius gradients.
Its physical L² trace and support follow directly from the scaled
unit profiles and the 1/4 gradient bound. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit

def actualResidualProfile (R : ℝ) (a : Fin 3→ℝ) (D : Fin 3→PhysSpace→ℝ) (x : PhysSpace) (y : PhysSpace) : ℝ :=
  ∑ l,a l*scaledShortProfile R ((R⁻¹)^2) (D l) x y

theorem actual_residual_profile_support (R : ℝ) (hR:0<R)
    (a : Fin 3→ℝ) (D : Fin 3→PhysSpace→ℝ)
    (hD : ∀ l z,1≤‖z‖→D l z=0) (x y : PhysSpace) (hy:y∉Metric.ball x R) :
    actualResidualProfile R a D x y=0 := by
  unfold actualResidualProfile
  simp_rw [actual_scaled_profile_support R ((R⁻¹)^2) hR _ (hD _) x y hy,mul_zero]
  simp

theorem actual_residual_profile_trace (R : ℝ) (hR:0<R)
    (a : Fin 3→ℝ) (ha:(∑ l,(a l)^2)≤1/16)
    (D : Fin 3→PhysSpace→ℝ)
    (hD : ∀ l,Integrable (fun y=>‖D l y‖^2) volume) (x : PhysSpace)
    (hm : ∀ l,Measurable (D l)) :
    Integrable (fun y=>‖actualResidualProfile R a D x y‖^2) volume ∧
      (∫ y,‖actualResidualProfile R a D x y‖^2)≤
        (1/16)*R⁻¹*(∑ l,∫ y,‖D l y‖^2) := by
  let F (l : Fin 3) := scaledShortProfile R ((R⁻¹)^2) (D l) x
  have hF (l : Fin 3) : Integrable (fun y=>‖F l y‖^2) volume :=
    actual_scaled_profile_sq_integrable R ((R⁻¹)^2) hR _ (hD l) x
  have hFm (l : Fin 3) : Measurable (F l) := by
    unfold F scaledShortProfile
    exact ((hm l).comp (by fun_prop : Measurable (fun y : PhysSpace=>R⁻¹ • (y-x)))).const_mul _
  have hFm' : Measurable (fun y=>‖actualResidualProfile R a D x y‖^2) := by
    unfold actualResidualProfile
    change Measurable (fun y=>‖∑ l,a l*F l y‖^2)
    exact (Finset.measurable_sum _ (fun l _=>(hFm l).const_mul _)).norm.pow_const 2
  have hPt (y:PhysSpace) : ‖actualResidualProfile R a D x y‖^2≤
      (1/16:ℝ)*∑ l,‖F l y‖^2 := by
    change ‖∑ l,a l*F l y‖^2≤_
    simp only [Real.norm_eq_abs,sq_abs]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ a (fun l=>F l y)).trans
      (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun _ _=>sq_nonneg _))
  have hG : Integrable (fun y=>(1/16:ℝ)*∑ l,‖F l y‖^2) volume :=
    (integrable_finset_sum _ (fun l _=>hF l)).const_mul _
  have hI : Integrable (fun y=>‖actualResidualProfile R a D x y‖^2) volume := by
    apply hG.mono' hFm'.aestronglyMeasurable
    exact Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hPt y
  refine ⟨hI,(integral_mono hI hG hPt).trans_eq ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun l _=>hF l)]
  simp_rw [F,actual_short_L_sq_scale R hR,←Finset.mul_sum]
  ring

theorem actual_h_trace_uniform_cap (R c0 α : ℝ) (hR:0<R) (hCap:R≤globalRadius c0 α)
    (h : Fin 3→PhysSpace→ℝ) (x : PhysSpace) :
    (∑ l,∫ y,‖scaledShortProfile R R⁻¹ (h l) x y‖^2)≤
      (∑ l,∫ y,‖h l y‖^2)*globalRadius c0 α := by
  rw [actual_short_h_trace_scale R hR,mul_comm R]
  exact mul_le_mul_of_nonneg_left hCap (Finset.sum_nonneg fun l _=>integral_nonneg fun y=>sq_nonneg _)

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_residual_profile_support
#print axioms NeutralFrohlichGram.actual_residual_profile_trace
#print axioms NeutralFrohlichGram.actual_h_trace_uniform_cap
