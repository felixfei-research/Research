import LuRowlettActualAnnulus
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

open Set Complex
open scoped ComplexConjugate
namespace LuRowlettActual

noncomputable def planarDot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
noncomputable def planarDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem det_dot_identity (u v : ℂ) :
    planarDet u v ^ 2 + planarDot u v ^ 2 = Complex.normSq u * Complex.normSq v := by
  simp only [planarDet, planarDot, Complex.normSq_apply]
  ring

theorem oriented_orthogonal_pair (u v : ℂ) (hn : ‖u‖ = ‖v‖)
    (ho : planarDot u v = 0) (hp : 0 < planarDet u v) : v = I * u := by
  have he : Complex.normSq v = Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  have hsq := det_dot_identity u v
  rw [ho, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, he, ← sq] at hsq
  have hd : planarDet u v = Complex.normSq u :=
    (sq_eq_sq₀ hp.le (Complex.normSq_nonneg u)).mp hsq
  have hne : u ≠ 0 := by
    intro hz
    simp [hz, planarDet] at hp
  have hmul : v * conj u = (I * u) * conj u := by
    rw [mul_assoc, Complex.mul_conj]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
      dsimp [planarDot] at ho
      linarith
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]
      dsimp [planarDet] at hd
      linarith
  exact mul_right_cancel₀ (by simpa using hne : conj u ≠ 0) hmul

theorem oriented_planar_annular_obstruction (F : ℂ → ℂ) (γ : ℝ)
    (hlo : -2 < γ) (hhi : γ ≤ -1)
    (hF : DifferentiableOn ℝ F annulus)
    (hn1 : ∀ z ∈ annulus, ‖fderiv ℝ F z 1‖ = ‖z‖ ^ γ)
    (hni : ∀ z ∈ annulus, ‖fderiv ℝ F z I‖ = ‖z‖ ^ γ)
    (ho : ∀ z ∈ annulus, planarDot (fderiv ℝ F z 1) (fderiv ℝ F z I) = 0)
    (hp : ∀ z ∈ annulus, 0 < planarDet (fderiv ℝ F z 1) (fderiv ℝ F z I)) : False := by
  have hcr (z : ℂ) (hz : z ∈ annulus) :
      fderiv ℝ F z I = I • fderiv ℝ F z 1 := by
    rw [smul_eq_mul]
    exact oriented_orthogonal_pair _ _ ((hn1 z hz).trans (hni z hz).symm) (ho z hz) (hp z hz)
  have hd (z : ℂ) (hz : z ∈ annulus) :
      DifferentiableAt ℝ F z := hF.differentiableAt (open_annulus.mem_nhds hz)
  have hf' : DifferentiableOn ℂ F annulus := fun z hz =>
    (complexOfReal_hasDerivAt (hd z hz) (hcr z hz)).differentiableAt.differentiableWithinAt
  have hnorm (z : ℂ) (hz : z ∈ annulus) : ‖deriv F z‖ = ‖z‖ ^ γ := by
    rw [complexOfReal_deriv (hd z hz) (hcr z hz), hn1 z hz]
  exact actual_annular_holomorphic_obstruction F γ hlo hhi hf' hnorm

theorem preconnected_annulus : IsPreconnected annulus := by
  have hcv : Convex ℝ logStrip :=
    (convex_Ioo (0 : ℝ) (Real.log 2)).linear_preimage Complex.reCLM.toLinearMap
  have himg : Complex.exp '' logStrip = annulus := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact exp_mem_annulus hw
    · intro hz
      have hzn : 1 < ‖z‖ ∧ ‖z‖ < 2 := hz
      have hpos : 0 < ‖z‖ := by linarith [hzn.1]
      have hne : z ≠ 0 := norm_pos_iff.mp hpos
      refine ⟨Complex.log z, ?_, Complex.exp_log hne⟩
      change 0 < (Complex.log z).re ∧ (Complex.log z).re < Real.log 2
      rw [Complex.log_re]
      exact ⟨Real.log_pos hzn.1, Real.log_lt_log hpos hzn.2⟩
  rw [← himg]
  exact hcv.isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem actual_planar_annular_isometry_obstruction (F : ℂ → ℂ) (γ : ℝ)
    (hlo : -2 < γ) (hhi : γ ≤ -1)
    (hF : ContDiffOn ℝ 1 F annulus)
    (hn1 : ∀ z ∈ annulus, ‖fderiv ℝ F z 1‖ = ‖z‖ ^ γ)
    (hni : ∀ z ∈ annulus, ‖fderiv ℝ F z I‖ = ‖z‖ ^ γ)
    (ho : ∀ z ∈ annulus, planarDot (fderiv ℝ F z 1) (fderiv ℝ F z I) = 0) : False := by
  let d : ℂ → ℝ := fun z => planarDet (fderiv ℝ F z 1) (fderiv ℝ F z I)
  have hdn (z : ℂ) (hz : z ∈ annulus) : d z ≠ 0 := by
    have hh : 1 < ‖z‖ ∧ ‖z‖ < 2 := hz
    have hn : 0 < ‖z‖ ^ γ := Real.rpow_pos_of_pos (by linarith [hh.1]) _
    have hd := det_dot_identity (fderiv ℝ F z 1) (fderiv ℝ F z I)
    rw [ho z hz, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn1 z hz, hni z hz] at hd
    change d z ^ 2 + 0 ^ 2 = (‖z‖ ^ γ) ^ 2 * (‖z‖ ^ γ) ^ 2 at hd
    intro hz0
    rw [hz0] at hd
    have hp : 0 < (‖z‖ ^ γ) ^ 2 * (‖z‖ ^ γ) ^ 2 := by positivity
    norm_num at hd
    linarith
  have hc := hF.continuousOn_fderiv_of_isOpen open_annulus le_rfl
  have hu := hc.clm_apply (g := fun _ : ℂ => (1 : ℂ)) continuousOn_const
  have hv := hc.clm_apply (g := fun _ : ℂ => I) continuousOn_const
  have hcont : ContinuousOn d annulus := by
    unfold d planarDet
    exact ((Complex.continuous_re.comp_continuousOn hu).mul
      (Complex.continuous_im.comp_continuousOn hv)).sub
      ((Complex.continuous_im.comp_continuousOn hu).mul
      (Complex.continuous_re.comp_continuousOn hv))
  have hpre := preconnected_annulus.image d hcont
  have hzero : (0 : ℝ) ∉ d '' annulus := by
    rintro ⟨z, hz, he⟩
    exact hdn z hz he
  let z₀ := Complex.exp (liftPoint 0)
  have hz₀ : z₀ ∈ annulus := exp_mem_annulus (liftPoint_mem 0)
  have hn₀ := hdn z₀ hz₀
  rcases lt_or_gt_of_ne hn₀ with hneg | hpos
  · have hall (z : ℂ) (hz : z ∈ annulus) : d z < 0 := by
      by_contra! hge
      exact hzero (hpre.Icc_subset ⟨z₀, hz₀, rfl⟩ ⟨z, hz, rfl⟩ ⟨hneg.le, hge⟩)
    let G : ℂ → ℂ := fun z => conj (F z)
    have hDF (z : ℂ) (hz : z ∈ annulus) : DifferentiableAt ℝ F z :=
      (hF.differentiableOn (by norm_num)).differentiableAt (open_annulus.mem_nhds hz)
    have hD (z : ℂ) (hz : z ∈ annulus) :
        HasFDerivAt G (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F z)) z := by
      exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
        (hDF z hz).hasFDerivAt)
    have hG : DifferentiableOn ℝ G annulus := fun z hz =>
      (hD z hz).differentiableAt.differentiableWithinAt
    have hgD (z : ℂ) (hz : z ∈ annulus) (v : ℂ) :
        fderiv ℝ G z v = conj (fderiv ℝ F z v) := by
      rw [(hD z hz).fderiv]
      rfl
    apply oriented_planar_annular_obstruction G γ hlo hhi hG
    · intro z hz
      rw [hgD z hz, Complex.norm_conj, hn1 z hz]
    · intro z hz
      rw [hgD z hz, Complex.norm_conj, hni z hz]
    · intro z hz
      rw [hgD z hz, hgD z hz]
      simpa [planarDot] using ho z hz
    · intro z hz
      rw [hgD z hz, hgD z hz]
      have hn := hall z hz
      simp only [d, planarDet] at hn
      simp only [planarDet, Complex.conj_re, Complex.conj_im]
      linarith
  · have hall (z : ℂ) (hz : z ∈ annulus) : 0 < d z := by
      by_contra! hle
      exact hzero (hpre.Icc_subset ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩ ⟨hle, hpos.le⟩)
    exact oriented_planar_annular_obstruction F γ hlo hhi
      (hF.differentiableOn (by norm_num)) hn1 hni ho hall

end LuRowlettActual

#print axioms LuRowlettActual.oriented_planar_annular_obstruction
#print axioms LuRowlettActual.actual_planar_annular_isometry_obstruction
