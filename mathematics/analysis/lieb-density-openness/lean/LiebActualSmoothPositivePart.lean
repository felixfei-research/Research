import LiebActualSewingFromSlackGraphs

/-! A smooth nonnegative approximation to t₊ with exact zero on t≤0,
identity for t≥ε, and uniformly bounded real derivative. This makes
the residual b's square root regularization globally smooth and
uniformly Lipschitz for fixed positive slack. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
namespace LiebFiniteSpinSewing

def actualSmoothPosPart (ε t : ℝ) := t*Real.smoothTransition (t/ε)
def actualSmoothPosPartJet (ε t : ℝ) := Real.smoothTransition (t/ε)+(t/ε)*deriv Real.smoothTransition (t/ε)

theorem actual_smooth_pos_part_bounds (ε t : ℝ) (hε : 0<ε) :
    0≤actualSmoothPosPart ε t ∧ actualSmoothPosPart ε t≤max t 0 := by
  by_cases ht : t≤0
  · have h := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le)
    simp [actualSmoothPosPart,h,max_eq_right ht]
  · have ht1 : 0≤t := le_of_not_ge ht
    exact ⟨mul_nonneg ht1 (Real.smoothTransition.nonneg _),by
      rw [max_eq_left ht1,actualSmoothPosPart]
      exact mul_le_of_le_one_right ht1 (Real.smoothTransition.le_one _)⟩

theorem actual_smooth_pos_part_zero (ε t : ℝ) (hε : 0<ε) (ht : t≤0) :
    actualSmoothPosPart ε t=0 ∧ actualSmoothPosPartJet ε t=0 := by
  have hz := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le)
  constructor
  · simp [actualSmoothPosPart,hz]
  · unfold actualSmoothPosPartJet
    rw [hz,zero_add]
    rcases ht.lt_or_eq with ht|rfl
    · rw [actual_smooth_transition_deriv_zero_outside _ (Or.inl (div_neg_of_neg_of_pos ht hε)),mul_zero]
    · simp

theorem actual_smooth_pos_part_derivative (ε t : ℝ) (hε : 0<ε) :
    HasDerivAt (actualSmoothPosPart ε) (actualSmoothPosPartJet ε t) t := by
  have h := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) (t/ε)).hasDerivAt
  have h' := h.comp t ((hasDerivAt_id t).div_const ε)
  convert (hasDerivAt_id t).mul h' using 1
  simp only [actualSmoothPosPartJet,id_eq,Function.comp_apply]
  ring

theorem actual_smooth_pos_part_jet_bound :
    ∃ C : ℝ,1≤C ∧ ∀ ε t : ℝ,0<ε→|actualSmoothPosPartJet ε t|≤C := by
  obtain ⟨M,hM,hB⟩ := actual_smooth_transition_deriv_bound
  refine ⟨1+M,by linarith,?_⟩
  intro ε t hε
  by_cases ht : t/ε∈Icc (0:ℝ) 1
  · unfold actualSmoothPosPartJet
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _),abs_of_nonneg ht.1]
    exact add_le_add (Real.smoothTransition.le_one _) ((mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by simpa using hB _))
  · unfold actualSmoothPosPartJet
    rw [actual_smooth_transition_deriv_zero_outside _ (by simpa only [mem_Icc,not_and_or,not_le] using ht),mul_zero,add_zero,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    linarith only [hM,Real.smoothTransition.le_one (t/ε)]

theorem actual_smooth_pos_part_positive_exact (ε t : ℝ) (hε : 0<ε) (ht : ε<t) :
    actualSmoothPosPart ε t=t ∧ actualSmoothPosPartJet ε t=1 := by
  have h : 1<t/ε := (lt_div_iff₀ hε).mpr (by simpa)
  rw [actualSmoothPosPart,actualSmoothPosPartJet,Real.smoothTransition.one_of_one_le h.le,
    actual_smooth_transition_deriv_zero_outside _ (Or.inr h),mul_zero,add_zero,mul_one]
  exact ⟨rfl,rfl⟩

theorem actual_smooth_pos_part_approx_limit (ε : ℕ→ℝ) (hε : ∀ n,0<ε n) (hL : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n=>actualSmoothPosPart (ε n) t) atTop (𝓝 (max t 0)) ∧
    Tendsto (fun n=>actualSmoothPosPartJet (ε n) t) atTop (𝓝 (if 0<t then 1 else 0)) := by
  by_cases ht : 0<t
  · have he := hL.eventually (gt_mem_nhds ht)
    rw [max_eq_left ht.le,if_pos ht]
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      exact (actual_smooth_pos_part_positive_exact (ε n) t (hε n) hn).1.symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      exact (actual_smooth_pos_part_positive_exact (ε n) t (hε n) hn).2.symm
  · have ht' := le_of_not_gt ht
    rw [max_eq_right ht',if_neg ht]
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [] with n
      exact (actual_smooth_pos_part_zero (ε n) t (hε n) ht').1.symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [] with n
      exact (actual_smooth_pos_part_zero (ε n) t (hε n) ht').2.symm

#print axioms actual_smooth_pos_part_bounds
#print axioms actual_smooth_pos_part_zero
#print axioms actual_smooth_pos_part_derivative
#print axioms actual_smooth_pos_part_jet_bound
#print axioms actual_smooth_pos_part_positive_exact
#print axioms actual_smooth_pos_part_approx_limit
end LiebFiniteSpinSewing
