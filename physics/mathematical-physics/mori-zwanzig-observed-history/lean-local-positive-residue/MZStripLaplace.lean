import MZResidueLaplace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter MeasureTheory
open scoped Topology
namespace MZResidue

noncomputable def laplaceInput (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :=
  Complex.exp (-z*(t:ℂ))*f t

theorem laplaceInput_bound (f : ℝ → ℂ) (M γ : ℝ)
    (decay : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t)) (z : ℂ) {t : ℝ} (ht : 0<t) :
    ‖laplaceInput f z t‖≤M*Real.exp (-(γ+z.re)*t) := by
  unfold laplaceInput
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_left (decay t ht) (Real.exp_nonneg _)).trans_eq ?_
  rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
  ring

theorem laplaceInput_integrable (f : ℝ → ℂ) (M γ : ℝ)
    (hf : ContinuousOn f (Ioi 0))
    (decay : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t)) (z : ℂ) (hz : 0<γ+z.re) :
    IntegrableOn (laplaceInput f z) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M
  apply h.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hf)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact laplaceInput_bound f M γ decay z ht

theorem laplace_norm_bound (f : ℝ → ℂ) (M γ : ℝ)
    (hf : ContinuousOn f (Ioi 0))
    (decay : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t)) (z : ℂ) (hz : 0<γ+z.re) :
    ‖laplace f z‖≤ M/(γ+z.re) := by
  have H := laplaceInput_integrable f M γ hf decay z hz
  have h := (integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M
  change ‖∫ t in Ioi (0:ℝ), laplaceInput f z t‖≤_
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0:ℝ),M*Real.exp (-(γ+z.re)*t) := by
      apply integral_mono_ae H.norm h
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact laplaceInput_bound f M γ decay z ht
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (a := -(γ+z.re)) (by linarith)]
      rw [mul_zero,Real.exp_zero,neg_div_neg_eq]
      ring

theorem laplace_ibp (f f' : ℝ → ℂ) (M M' γ : ℝ)
    (hM : 0≤M)
    (hf : ContinuousOn f (Ici 0)) (hf' : ContinuousOn f' (Ioi 0))
    (dd : ∀ t>0, HasDerivAt f (f' t) t)
    (decay : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t))
    (decay' : ∀ t>0, ‖f' t‖≤M'*Real.exp (-γ*t)) (z : ℂ) (hz : 0<γ+z.re) :
    z*laplace f z = f 0 + laplace f' z := by
  let u := fun t : ℝ => Complex.exp (-z*(t:ℂ))
  let u' := fun t : ℝ => -z*u t
  have hu (t : ℝ) (_ : t∈Ioi 0) : HasDerivAt u (u' t) t := by
    have ht : HasDerivAt (fun t : ℝ => -z*(t:ℂ)) (-z) t := by
      simpa using ((hasDerivAt_id (t:ℂ)).const_mul (-z)).comp_ofReal
    simpa [u,u',mul_comm] using ht.cexp
  have huF : IntegrableOn (u*f') (Ioi 0) := laplaceInput_integrable f' M' γ hf' decay' z hz
  have huF' : IntegrableOn (u'*f) (Ioi 0) := by
    have h := (laplaceInput_integrable f M γ (hf.mono Ioi_subset_Ici_self) decay z hz).const_mul (-z)
    simpa [u',u,laplaceInput,Pi.mul_def,mul_assoc] using h
  have hzero : Tendsto (u*f) (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
    have hcu : Continuous u := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have H := hcu.continuousWithinAt.mul ((hf 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
    simpa [u] using H.tendsto
  have hinf : Tendsto (u*f) atTop (𝓝 (0:ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun t : ℝ => M*Real.exp (-(γ+z.re)*t)) atTop (𝓝 0) := by
      have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hz).mpr tendsto_id)
      simpa only [neg_mul,mul_zero] using tendsto_const_nhds.mul H
    apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _)) ?_ ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact laplaceInput_bound f M γ decay z ht
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu (fun t ht => dd t ht) huF huF' hzero hinf
  change laplace f' z = 0-f 0-∫ t in Ioi (0:ℝ),(-z*u t)*f t at h
  simp only [mul_assoc,zero_sub] at h
  rw [integral_const_mul] at h
  change laplace f' z = -f 0-(-z)*laplace f z at h
  linear_combination -h

theorem laplace_high_frequency (f f' f'' : ℝ → ℂ) (M M' M'' γ γ₀ : ℝ)
    (hM : 0≤M) (hM' : 0≤M') (hM'' : 0≤M'') (hgap : γ₀<γ)
    (hf : ContinuousOn f (Ici 0)) (hf' : ContinuousOn f' (Ici 0))
    (hf'' : ContinuousOn f'' (Ioi 0))
    (dd : ∀ t>0, HasDerivAt f (f' t) t) (dd' : ∀ t>0, HasDerivAt f' (f'' t) t)
    (decay : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t))
    (decay' : ∀ t>0, ‖f' t‖≤M'*Real.exp (-γ*t))
    (decay'' : ∀ t>0, ‖f'' t‖≤M''*Real.exp (-γ*t))
    (z : ℂ) (hz₀ : -γ₀≤z.re) (hz : z≠0) :
    ‖z*laplace f z-f 0‖ ≤ (‖f' 0‖ + M''/(γ-γ₀))/‖z‖ := by
  have hpos : 0<γ+z.re := by linarith
  have h1 := laplace_ibp f f' M M' γ hM hf (hf'.mono Ioi_subset_Ici_self) dd decay decay' z hpos
  have h2 := laplace_ibp f' f'' M' M'' γ hM' hf' hf'' dd' decay' decay'' z hpos
  have h3 := laplace_norm_bound f'' M'' γ hf'' decay'' z hpos
  rw [h1,add_sub_cancel_left]
  apply (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr
  calc
    ‖laplace f' z‖*‖z‖ = ‖z*laplace f' z‖ := by rw [norm_mul,mul_comm]
    _ ≤ ‖f' 0‖+‖laplace f'' z‖ := by rw [h2]; exact norm_add_le _ _
    _ ≤ ‖f' 0‖+M''/(γ-γ₀) := add_le_add_left (h3.trans
      (div_le_div_of_nonneg_left hM'' (by linarith) (by linarith))) _

end MZResidue
