import GibbsContrast
open scoped BigOperators
open Filter Set Metric
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (s t : E → V)
theorem exact_fit_on_distinguished_space (hs : Function.Surjective s) (r : E → ℝ)
    (hr : Flow s t r) (hrp : ∀ e, 0 < r e) (W : Submodule ℝ (E → ℝ))
    (hsep : ∀ f : W, f ≠ 0 → ∃ q, Flow s t q ∧ mean q f.val ≠ mean r f.val) :
    ∃ f : W, ∀ g : W,
      pressure s t hs r hr f.val + mean r f.val ≤
        pressure s t hs r hr g.val + mean r g.val := by
  classical
  let obj : W → ℝ := fun g => pressure s t hs r hr g.val + mean r g.val
  have hc : Continuous obj := by
    apply Continuous.add ((pressure_lipschitz s t hs r hr).continuous.comp continuous_subtype_val)
    unfold mean
    apply continuous_finset_sum
    intro e _
    exact continuous_const.mul ((continuous_apply e).comp continuous_subtype_val)
  have hnorm (f : W) (hf : f ≠ 0) : ‖(‖f‖⁻¹ : ℝ) • f‖ = 1 := by
    change ‖(‖f.val‖⁻¹ : ℝ) • f.val‖ = 1
    have hfn : ‖f.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hf (Subtype.ext h))
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg f.val)) f.val, inv_mul_cancel₀ hfn]
  by_cases he : (sphere (0 : W) 1).Nonempty
  swap
  · have hz (f : W) : f = 0 := by
      by_contra hh
      apply he
      exact ⟨_,mem_sphere_zero_iff_norm.mpr (hnorm f hh)⟩
    exact ⟨0, fun f => by rw [hz f]⟩
  have hp (f : W) (hf : f ∈ sphere (0 : W) 1) :
      0 < contrast s t r f.val := by
    have hne : f ≠ 0 := by
      intro h
      simpa [h] using mem_sphere_zero_iff_norm.mp hf
    obtain ⟨w, hw, hdiff⟩ := hsep f hne
    obtain ⟨p,hp,-,hdec⟩ := full_support_strict_descent hr hrp hw hdiff
    linarith [contrast_lower s t r hr f.val p hp]
  obtain ⟨f₀,hf₀,hfmin⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn he
    ((contrast_continuous s t r hr).comp continuous_subtype_val).continuousOn
  let c := contrast s t r f₀.val
  have hcp : 0 < c := hp f₀ hf₀
  have hobj (f : W) (hf : f ≠ 0) : c * ‖f‖ ≤ obj f := by
    let x : W := ‖f‖⁻¹ • f
    have hxn : x ∈ sphere (0 : W) 1 := mem_sphere_zero_iff_norm.mpr (hnorm f hf)
    have h : c ≤ contrast s t r x.val := hfmin hxn
    have hx : x.val = ‖f‖⁻¹ • f.val := rfl
    rw [hx, contrast_smul s t r hr _ (inv_pos.mpr (norm_pos_iff.mpr hf))] at h
    have hb : c * ‖f‖ ≤ contrast s t r f.val := by
      have hh := mul_le_mul_of_nonneg_right h (norm_nonneg f)
      refine hh.trans_eq ?_
      calc
        ‖f‖⁻¹ * contrast s t r f.val * ‖f‖ = (‖f‖⁻¹ * ‖f‖) * contrast s t r f.val := by ring
        _ = _ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf), one_mul]
    exact hb.trans (pressure_plus_mean_ge_contrast s t hs r hr f.val)
  let R : ℝ := |obj 0| / c + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hh : (closedBall (0 : W) R).Nonempty := ⟨0, by simpa using hR⟩
  obtain ⟨f,hf,hmin⟩ := (isCompact_closedBall (0 : W) R).exists_isMinOn hh hc.continuousOn
  refine ⟨f, fun g => ?_⟩
  by_cases hg : g ∈ closedBall (0 : W) R
  · exact hmin hg
  · have hg' : R < ‖g‖ := lt_of_not_ge (fun h => hg (mem_closedBall_zero_iff.mpr h))
    have hg₀ : g ≠ 0 := by intro hx; rw [hx,norm_zero] at hg'; linarith
    have hstart : obj f ≤ obj 0 := hmin (by simpa using hR)
    have hb : |obj 0| < c * ‖g‖ := by
      have h' := mul_lt_mul_of_pos_left hg' hcp
      have h'' : c * (|obj 0| / c) = |obj 0| := by field_simp
      dsimp [R] at h'
      rw [mul_add,h'',mul_one] at h'
      change |obj 0| + c < c * ‖g‖ at h'
      linarith
    exact hstart.trans ((le_abs_self _).trans (hb.le.trans (hobj g hg₀)))
end GibbsFit
