import MZBernsteinEstimateDraft
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology

namespace MZResidue.Bernstein

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

noncomputable def logScale (β : ℝ) (m : ℕ) (g : ℝ → B) (y : ℝ) : B :=
  if 0<y then (y^m)⁻¹ • g ((-β⁻¹)*Real.log y) else 0

private theorem scaled_decay (β a F : ℝ) (m : ℕ) (g : ℝ → B) (hβ : 0<β)
    (hb : ∀ t≥0,‖g t‖≤F*Real.exp (-a*t))
    (y : ℝ) (hy : 0<y) (hy₁ : y≤1) :
    ‖logScale β m g y‖≤F*y^(a/β-(m:ℝ)) := by
  have htime : 0≤(-β⁻¹)*Real.log y := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (inv_nonneg.mpr hβ.le)) (Real.log_nonpos hy.le hy₁)
  have he : Real.exp (-a*((-β⁻¹)*Real.log y))=y^(a/β) := by
    rw [Real.rpow_def_of_pos hy]
    congr 1
    ring
  rw [logScale,if_pos hy,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hy _))]
  calc
    _ ≤ (y^m)⁻¹*(F*Real.exp (-a*((-β⁻¹)*Real.log y))) :=
      mul_le_mul_of_nonneg_left (hb _ htime) (inv_nonneg.mpr (pow_nonneg hy.le _))
    _ = _ := by rw [he,Real.rpow_sub hy,Real.rpow_natCast]; ring

private theorem scaled_at_zero (β a F : ℝ) (m : ℕ) (g : ℝ → B) (hβ : 0<β) (hF : 0≤F)
    (hp : 0<a/β-(m:ℝ)-1)
    (hb : ∀ t≥0,‖g t‖≤F*Real.exp (-a*t)) :
    HasDerivAt (logScale β m g) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let p := a/β-(m:ℝ)-1
  have hlim : Tendsto (fun y : ℝ => F * |y|^p) (𝓝[≠] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0:ℝ) p (.inr hp.le)).comp_of_eq
      continuous_abs.continuousAt (abs_zero)
    have h' := (continuousAt_const : ContinuousAt (fun _ : ℝ => F) 0).mul h
    have hp' : 0 < p := hp
    have hz : F * |(0:ℝ)|^p = 0 := by rw [abs_zero,Real.zero_rpow hp'.ne',mul_zero]
    have hh := h'.tendsto
    change Tendsto (fun y : ℝ => F * |y|^p) (𝓝 0) (𝓝 (F * |(0:ℝ)|^p)) at hh
    rw [hz] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with y hy
  by_cases h : 0<y
  · have hh := scaled_decay β a F m g hβ hb y h hy.le
    rw [slope_def_module,sub_zero,show logScale β m g 0=0 by simp [logScale],
      sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),abs_of_pos h]
    calc
      _ ≤ y⁻¹*(F*y^(a/β-(m:ℝ))) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h.le)
      _ = _ := by rw [show p=a/β-(m:ℝ)-1 by rfl,Real.rpow_sub h (a/β-(m:ℝ)) 1,Real.rpow_one]; ring
  · have hh : 0≤F*|y|^p := by positivity
    simpa [slope_def_module,logScale,if_neg h] using hh

private theorem scaled_deriv_pos (β : ℝ) (m : ℕ) (g g' : ℝ → B) (y : ℝ)
    (hy : 0<y) (hd : HasDerivAt g (g' ((-β⁻¹)*Real.log y)) ((-β⁻¹)*Real.log y)) :
    HasDerivAt (logScale β m g)
      (logScale β (m+1) (fun t => (-(m:ℝ)) • g t-β⁻¹ • g' t) y) y := by
  have hl : HasDerivAt (fun v => (-β⁻¹)*Real.log v) (-β⁻¹*y⁻¹) y :=
    (Real.hasDerivAt_log hy.ne').const_mul _
  have hs := (((hasDerivAt_id y).pow m).inv (pow_ne_zero _ hy.ne')).smul (hd.scomp y hl)
  change HasDerivAt (fun v : ℝ => (v^m)⁻¹ • g ((-β⁻¹)*Real.log v)) _ y at hs
  have heq : logScale β m g =ᶠ[𝓝 y] (fun v : ℝ => (v^m)⁻¹ • g ((-β⁻¹)*Real.log v)) := by
    filter_upwards [Ioi_mem_nhds hy] with v hv
    exact if_pos hv
  have hs' := hs.congr_of_eventuallyEq heq
  convert hs' using 1
  rw [logScale,if_pos hy,smul_sub]
  simp only [id_eq,Pi.inv_apply,Pi.pow_apply,Function.comp_apply,smul_smul]
  have hh : ∀ k : ℕ, y^k ≠ 0 := fun k => pow_ne_zero _ hy.ne'
  have hmul : (y^m)⁻¹*(-β⁻¹*y⁻¹)= -((y^(m+1))⁻¹*β⁻¹) := by
    rw [pow_succ]; field_simp [hh,hy.ne']
  have hmain : (-(↑m * y ^ (m - 1) * 1) / (y^m)^2) = (y^(m+1))⁻¹*(-(m:ℝ)) := by
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,mul_one,Nat.succ_eq_add_one]
      rw [show y^(k+1+1)=y^k*y*y by simp [pow_succ],pow_succ y k]
      field_simp [hh,hy.ne']
  rw [hmul,hmain,neg_smul,sub_eq_add_neg]
  exact add_comm _ _

/-- Literal logarithmic rescaling underlying (M.14), with an actual zero extension. -/
theorem log_scale_second_derivative (β a F₀ F₁ F₂ : ℝ) (g g₁ g₂ : ℝ → B)
    (hβ : 0<β) (hmargin : 3*β<a) (hF₀ : 0≤F₀) (hF₁ : 0≤F₁) (hF₂ : 0≤F₂)
    (hd : ∀ t,HasDerivAt g (g₁ t) t) (hd₁ : ∀ t,HasDerivAt g₁ (g₂ t) t)
    (h₀ : ∀ t≥0,‖g t‖≤F₀*Real.exp (-a*t))
    (h₁ : ∀ t≥0,‖g₁ t‖≤F₁*Real.exp (-a*t))
    (h₂ : ∀ t≥0,‖g₂ t‖≤F₂*Real.exp (-a*t)) :
    ∃ T₁ T₂ : ℝ → B,
      (∀ y ∈ Icc (0:ℝ) 1, HasDerivAt (logScale β 1 g) (T₁ y) y) ∧
      (∀ y ∈ Icc (0:ℝ) 1, HasDerivAt T₁ (T₂ y) y) ∧
      (∀ y ∈ Icc (0:ℝ) 1,‖T₂ y‖≤2*F₀+3*F₁/β+F₂/β^2) := by
  let g' := fun t => (-1:ℝ) • g t-β⁻¹ • g₁ t
  let g'' := fun t => (-1:ℝ) • g₁ t-β⁻¹ • g₂ t
  let g''' := fun t => (-2:ℝ) • g' t-β⁻¹ • g'' t
  let H := 2*F₀+3*F₁/β+F₂/β^2
  have hg' (t : ℝ) : HasDerivAt g' (g'' t) t :=
    ((hd t).const_smul _).sub ((hd₁ t).const_smul _)
  have h' (t : ℝ) (ht : 0≤t) : ‖g' t‖≤(F₀+F₁/β)*Real.exp (-a*t) := by
    unfold g'
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul,abs_of_pos (inv_pos.mpr hβ)]
    calc
      _ ≤ F₀*Real.exp (-a*t)+β⁻¹*(F₁*Real.exp (-a*t)) :=
        add_le_add (h₀ t ht) (mul_le_mul_of_nonneg_left (h₁ t ht) (inv_nonneg.mpr hβ.le))
      _ = _ := by ring
  have he (t : ℝ) : g''' t=(2:ℝ) • g t +(3/β) • g₁ t + (1/β^2) • g₂ t := by
    simp only [g''',g',g'',smul_sub,smul_smul]
    have hβ' := hβ.ne'
    module
  have h''' (t : ℝ) (ht : 0≤t) : ‖g''' t‖≤H*Real.exp (-a*t) := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _ |>.trans ?_)
    rw [norm_smul,norm_smul,norm_smul]
    simp only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),
      abs_of_nonneg (show (0:ℝ)≤3/β by positivity),abs_of_nonneg (show (0:ℝ)≤1/β^2 by positivity)]
    calc
      _ ≤ 2*(F₀*Real.exp (-a*t))+(3/β)*(F₁*Real.exp (-a*t))+
          (1/β^2)*(F₂*Real.exp (-a*t)) := by gcongr; exacts [h₀ t ht,h₁ t ht,h₂ t ht]
      _ = _ := by unfold H; ring
  have hgap : 3<a/β := (lt_div_iff₀ hβ).mpr hmargin
  refine ⟨logScale β 2 g',logScale β 3 g''',?_,?_,?_⟩
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl|hy'
    · simpa [logScale] using scaled_at_zero β a F₀ 1 g hβ hF₀ (by push_cast; linarith) h₀
    · simpa [g'] using scaled_deriv_pos β 1 g g₁ y hy' (hd _)
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl|hy'
    · simpa [logScale] using scaled_at_zero β a (F₀+F₁/β) 2 g' hβ (by positivity)
        (by push_cast; linarith) h'
    · simpa [g'''] using scaled_deriv_pos β 2 g' g'' y hy' (hg' _)
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl|hy'
    · simp only [logScale,lt_self_iff_false,if_false,norm_zero]
      positivity
    · exact (scaled_decay β a H 3 g''' hβ h''' y hy' hy.2).trans
        (mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one hy'.le hy.2 (by push_cast; linarith)))

end MZResidue.Bernstein
