import LiebActualBoundedPairMultiplierStrong

/-! Continuity and a global two-coordinate Lipschitz estimate for the
smooth residual approximation. Actual parameter derivative bounds
are used via the mean-value theorem, not an assumed Lipschitz rule. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing

theorem actual_regularized_B_continuous (δ ε : ℝ) :
    Continuous (fun p : ℝ×ℝ=>actualRegularizedB δ ε p.1 p.2) := by
  unfold actualRegularizedB actualRegularizedBRadius actualSmoothPosPart
  exact (Real.continuous_sqrt.comp (((continuous_const.mul (continuous_snd.pow 2)).add
    (continuous_const.mul (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).mul
      (Real.smoothTransition.continuous.comp (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).div_const ε))))).add continuous_const)).sub continuous_const

theorem actual_smooth_pos_part_jet_continuous (ε : ℝ) :
    Continuous (actualSmoothPosPartJet ε) := by
  unfold actualSmoothPosPartJet
  fun_prop (discharger:=exact actual_smooth_transition_deriv_continuous)

theorem actual_regularized_B_coefficients_continuous (δ ε : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) :
    Continuous (fun p : ℝ×ℝ=>actualRegularizedBRJet δ ε p.1 p.2) ∧
      Continuous (fun p : ℝ×ℝ=>actualRegularizedBSJet δ ε p.1 p.2) := by
  have hR : Continuous (fun p : ℝ×ℝ=>actualRegularizedBRadius δ ε p.1 p.2) := by
    have h := (actual_regularized_B_continuous δ ε).add (continuous_const (y:=ε))
    convert h using 1
    funext p; simp [actualRegularizedB]
  have hD := (actual_smooth_pos_part_jet_continuous ε).comp ((continuous_snd.pow 2).sub (continuous_fst.pow 2))
  have hn (p : ℝ×ℝ) := (actual_regularized_B_rad_bounds δ ε p.1 p.2 hδ hδ1 hε).1.ne'
  exact ⟨((continuous_const.mul hD).mul continuous_fst).neg.div hR hn,
    ((continuous_const.add (continuous_const.mul hD)).mul continuous_snd).div hR hn⟩

theorem actual_scalar_derivative_lipschitz (f D : ℝ→ℝ) (C : ℝ)
    (h : ∀ x,HasDerivAt f (D x) x) (hB : ∀ x,|D x|≤C) (a b : ℝ) :
    |f a-f b|≤C*|a-b| := by
  have hh (a b : ℝ) (hab : a≤b) : |f b-f a|≤C*(b-a) := by
    have hD := norm_image_sub_le_of_norm_deriv_le_segment'
      (a:=a) (b:=b) (C:=C) (fun x _=>(h x).hasDerivWithinAt)
      (fun x _=>by simpa only [Real.norm_eq_abs] using hB x) b ⟨hab,le_rfl⟩
    simpa only [Real.norm_eq_abs] using hD
  by_cases h : b≤a
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh b a h
  · have hab := (lt_of_not_ge h).le
    rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr hab),abs_sub_comm (f a) (f b)]
    exact hh a b hab

theorem actual_regularized_B_global_lipschitz (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ ε r s r' s' : ℝ,0<ε→
      |actualRegularizedB δ ε r s-actualRegularizedB δ ε r' s'|≤C*(|r-r'|+|s-s'|) := by
  obtain ⟨C,hC,hB⟩ := actual_regularized_B_coefficient_bound δ hδ hδ1
  refine ⟨C,hC,?_⟩
  intro ε r s r' s' hε
  have hr (x : ℝ) : HasDerivAt (fun z=>actualRegularizedB δ ε z s) (actualRegularizedBRJet δ ε x s) x := by
    simpa only [id_eq,mul_one,mul_zero,add_zero] using actual_regularized_B_derivative δ ε hδ hδ1 hε id (fun _=>s) x 1 0 (hasDerivAt_id x) (hasDerivAt_const x s)
  have hs (x : ℝ) : HasDerivAt (fun z=>actualRegularizedB δ ε r' z) (actualRegularizedBSJet δ ε r' x) x := by
    simpa only [id_eq,mul_one,mul_zero,zero_add] using actual_regularized_B_derivative δ ε hδ hδ1 hε (fun _=>r') id x 0 1 (hasDerivAt_const x r') (hasDerivAt_id x)
  have h1 := actual_scalar_derivative_lipschitz _ _ C hr (fun x=>(hB ε x s hε).1) r r'
  have h2 := actual_scalar_derivative_lipschitz _ _ C hs (fun x=>(hB ε r' x hε).2) s s'
  have h := abs_add_le (actualRegularizedB δ ε r s-actualRegularizedB δ ε r' s)
    (actualRegularizedB δ ε r' s-actualRegularizedB δ ε r' s')
  rw [sub_add_sub_cancel] at h
  exact h.trans (by linarith only [h1,h2])
#print axioms actual_regularized_B_continuous
#print axioms actual_smooth_pos_part_jet_continuous
#print axioms actual_regularized_B_coefficients_continuous
#print axioms actual_scalar_derivative_lipschitz
#print axioms actual_regularized_B_global_lipschitz
end LiebFiniteSpinSewing
