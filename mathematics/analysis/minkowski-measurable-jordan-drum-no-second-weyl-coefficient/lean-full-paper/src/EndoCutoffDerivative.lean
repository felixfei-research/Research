import EndoSmoothDirichletCutoff
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_transition_deriv_outside {x : ℝ} (h : x∉Icc (0:ℝ) 1) : deriv Real.smoothTransition x=0 := by
  by_cases H : x<0
  · have H' : Real.smoothTransition =ᶠ[𝓝 x] (0:ℝ→ℝ) := by
      filter_upwards [Iio_mem_nhds H] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    simpa using H'.deriv_eq
  · have H1 : 1<x := by by_contra! h';exact h ⟨le_of_not_gt H,h'⟩
    have H' : Real.smoothTransition =ᶠ[𝓝 x] (1:ℝ→ℝ) := by
      filter_upwards [Ioi_mem_nhds H1] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    simpa using H'.deriv_eq

theorem endo_transition_deriv_bounded : ∃ C≥0,∀ x,‖deriv Real.smoothTransition x‖≤C := by
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n:=1)).continuous_deriv (by norm_num)).continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun x=>?_⟩
  by_cases h:x∈Icc (0:ℝ) 1
  · exact (hC x h).trans (le_max_right _ _)
  · rw [endo_transition_deriv_outside h,norm_zero];exact le_max_left _ _

theorem endo_leftCut_deriv (n : ℕ) (x : ℝ) :
    deriv (endoLeftCut n) x=endoCutSlope n*deriv Real.smoothTransition (endoCutSlope n*x-1) := by
  have H : HasDerivAt (fun y:ℝ=>endoCutSlope n*y-1) (endoCutSlope n) x := by
    convert ((hasDerivAt_id x).const_mul (endoCutSlope n)).sub_const 1 using 1 <;> simp
  have hS := (Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num)
  have h := (hS (endoCutSlope n*x-1)).hasDerivAt.comp x H
  change deriv (fun y : ℝ=>Real.smoothTransition (endoCutSlope n*y-1)) x=_
  simpa only [endoLeftCut,Function.comp_def,mul_comm] using h.deriv

theorem endo_rightCut_deriv (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (endoRightCut a n) x=-(endoCutSlope n*deriv Real.smoothTransition (endoCutSlope n*(a-x)-1)) := by
  have H : HasDerivAt (fun y:ℝ=>a-y) (-1) x := by
    convert (hasDerivAt_id x).const_sub a using 1 <;> simp
  have h := (((endo_leftCut_smooth n).differentiable (by simp)) (a-x)).hasDerivAt.comp x H
  rw [endo_leftCut_deriv] at h
  simpa [endoRightCut] using h.deriv

theorem endo_dirCut_deriv (a : ℝ) (n : ℕ) (x : ℝ) :
    deriv (endoDirCut a n) x=deriv (endoLeftCut n) x*endoRightCut a n x+
      endoLeftCut n x*deriv (endoRightCut a n) x := by
  have hL := ((endo_leftCut_smooth n).differentiable (by simp)) x
  have hR : DifferentiableAt ℝ (endoRightCut a n) x := (((endo_leftCut_smooth n).differentiable (by simp)) (a-x)).comp x (by fun_prop)
  exact (hL.hasDerivAt.mul hR.hasDerivAt).deriv

theorem endo_leftCut_deriv_active (n : ℕ) {x : ℝ} (h : deriv (endoLeftCut n) x≠0) :
    endoCutSlope n*x≤2 := by
  rw [endo_leftCut_deriv] at h
  have H : endoCutSlope n*x-1∈Icc (0:ℝ) 1 := by
    by_contra hn
    rw [endo_transition_deriv_outside hn,mul_zero] at h
    exact h rfl
  linarith [H.2]

theorem endo_rightCut_deriv_active (a : ℝ) (n : ℕ) {x : ℝ} (h : deriv (endoRightCut a n) x≠0) :
    endoCutSlope n*(a-x)≤2 := by
  rw [endo_rightCut_deriv] at h
  have H : endoCutSlope n*(a-x)-1∈Icc (0:ℝ) 1 := by
    by_contra hn
    rw [endo_transition_deriv_outside hn,mul_zero,neg_zero] at h
    exact h rfl
  linarith [H.2]

#print axioms endo_transition_deriv_bounded
#print axioms endo_dirCut_deriv
#print axioms endo_leftCut_deriv_active
#print axioms endo_rightCut_deriv_active
end EndoConnected
