import EndoCutoffDerivative
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_leftCut_norm (n : ℕ) (x : ℝ) : ‖endoLeftCut n x‖≤1 := by
  unfold endoLeftCut
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _
theorem endo_rightCut_norm (a : ℝ) (n : ℕ) (x : ℝ) : ‖endoRightCut a n x‖≤1 :=
  endo_leftCut_norm n (a-x)

theorem endo_dirCut_weighted_derivative {a : ℝ} (ha : 0<a) {g : ℝ→ℝ}
    (hg : ContDiff ℝ 1 g) (h0 : g 0=0) (h1 : g a=0) :
    ∃ C≥0,∀ n x,x∈Icc 0 a→‖deriv (endoDirCut a n) x*g x‖≤C := by
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn (hg.continuous_deriv le_rfl).continuousOn
  let K:=max 0 B
  have hK : 0≤K := le_max_left _ _
  have hD (x : ℝ) (hx : x∈Icc 0 a) : ‖deriv g x‖≤K := (hB x hx).trans (le_max_right _ _)
  have hL (x : ℝ) (hx : x∈Icc 0 a) : ‖g x‖≤K*x := by
    have H := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le
      (fun z _=> (hg.differentiable le_rfl).differentiableAt) hD (left_mem_Icc.mpr ha.le) hx
    rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at H
    exact H
  have hR (x : ℝ) (hx : x∈Icc 0 a) : ‖g x‖≤K*(a-x) := by
    have H := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le
      (fun z _=> (hg.differentiable le_rfl).differentiableAt) hD (right_mem_Icc.mpr ha.le) hx
    rw [h1,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub] at H
    exact H
  obtain ⟨T,hT,hBound⟩:=endo_transition_deriv_bounded
  refine ⟨4*T*K,by positivity,fun n x hx=>?_⟩
  have hn := endo_cut_slope_pos n
  have hLeft : ‖deriv (endoLeftCut n) x*g x‖≤2*T*K := by
    by_cases h:deriv (endoLeftCut n) x=0
    · rw [h,zero_mul,norm_zero];positivity
    · have hA := endo_leftCut_deriv_active n h
      rw [endo_leftCut_deriv,norm_mul,norm_mul,Real.norm_eq_abs,abs_of_pos hn]
      calc
        _ ≤ endoCutSlope n*T*(K*x) := by gcongr <;> first | exact hBound _ | exact hL x hx | exact hR x hx
        _ ≤ 2*T*K := by rw [show endoCutSlope n*T*(K*x)=(endoCutSlope n*x)*(T*K) by ring,
            show 2*T*K=2*(T*K) by ring];exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hRight : ‖deriv (endoRightCut a n) x*g x‖≤2*T*K := by
    by_cases h:deriv (endoRightCut a n) x=0
    · rw [h,zero_mul,norm_zero];positivity
    · have hA := endo_rightCut_deriv_active a n h
      rw [endo_rightCut_deriv,norm_mul,norm_neg,norm_mul,Real.norm_eq_abs,abs_of_pos hn]
      calc
        _ ≤ endoCutSlope n*T*(K*(a-x)) := by gcongr <;> first | exact hBound _ | exact hL x hx | exact hR x hx
        _ ≤ 2*T*K := by rw [show endoCutSlope n*T*(K*(a-x))=(endoCutSlope n*(a-x))*(T*K) by ring,
            show 2*T*K=2*(T*K) by ring];exact mul_le_mul_of_nonneg_right hA (by positivity)
  rw [endo_dirCut_deriv,show (deriv (endoLeftCut n) x*endoRightCut a n x+endoLeftCut n x*deriv (endoRightCut a n) x)*g x=
    (deriv (endoLeftCut n) x*g x)*endoRightCut a n x+endoLeftCut n x*(deriv (endoRightCut a n) x*g x) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul _ (endoRightCut a n x),norm_mul (endoLeftCut n x) _]
  calc
    _ ≤ (2*T*K)*1+1*(2*T*K) := add_le_add (mul_le_mul hLeft (endo_rightCut_norm _ _ _) (norm_nonneg _) (by positivity)) (mul_le_mul (endo_leftCut_norm _ _) hRight (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem endo_dirCut_product_uniform {a : ℝ} (ha : 0<a) {g : ℝ→ℝ}
    (hg : ContDiff ℝ 1 g) (h0 : g 0=0) (h1 : g a=0) :
    ∃ C≥0,∀ n x,x∈Icc 0 a→‖endoDirCut a n x*g x‖≤C ∧
      ‖deriv (fun x=>endoDirCut a n x*g x) x‖≤C := by
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨B',hB'⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=a)).exists_bound_of_continuousOn (hg.continuous_deriv le_rfl).continuousOn
  obtain ⟨C,hC,hC'⟩:=endo_dirCut_weighted_derivative ha hg h0 h1
  refine ⟨max 0 B+max 0 B'+C,by positivity,fun n x hx=>?_⟩
  have hCut : ‖endoDirCut a n x‖≤1 := by rw [Real.norm_eq_abs,abs_of_nonneg (endo_dirCut_bounds a n x).1];exact (endo_dirCut_bounds a n x).2
  constructor
  · rw [norm_mul]
    calc
      _ ≤ 1*max 0 B := mul_le_mul hCut ((hB x hx).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith [le_max_left (0:ℝ) B']
  · have H := (((endo_dirCut_smooth a n).of_le (show (1:WithTop ENat)≤(↑(⊤:ENat)) by simp)).differentiable le_rfl x).hasDerivAt.mul
      ((hg.differentiable le_rfl x).hasDerivAt)
    change ‖deriv (endoDirCut a n*g) x‖≤_
    rw [H.deriv]
    apply (norm_add_le _ _).trans
    rw [norm_mul (endoDirCut a n x) (deriv g x)]
    calc
      _ ≤ C+1*max 0 B' := add_le_add (hC' n x hx) (mul_le_mul hCut ((hB' x hx).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one)
      _ ≤ _ := by linarith [le_max_left (0:ℝ) B]

#print axioms endo_dirCut_weighted_derivative
#print axioms endo_dirCut_product_uniform
end EndoConnected
