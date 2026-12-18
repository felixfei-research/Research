import RiccatiGlobal
import ActualTailLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def radialPerspective (F : ℝ → ℝ) (r v : ℝ) := r*F (v/r)
def xuSlope (F : ℝ → ℝ) (a v : ℝ) := radialPerspective F (a^(1/3:ℝ)) v

theorem derivative_positive_from_left_limit {F : ℝ → ℝ} (hD : Differentiable ℝ F)
    (hC : ConvexOn ℝ univ F) (hF : ∀ x, 0<F x)
    (hl : Tendsto (fun r => F (-r)) atTop (𝓝 0)) (x : ℝ) : 0<deriv F x := by
  obtain ⟨r,hr,hR⟩ := ((hl.eventually_lt_const (hF x)).and (eventually_gt_atTop (-x))).exists
  have hx : -r<x := by linarith
  have h := hC.slope_le_deriv (mem_univ (-r)) (mem_univ x) hx (hD x)
  exact (show 0<slope F (-r) x by rw [slope_def_field]; exact div_pos (sub_pos.mpr hr) (sub_pos.mpr hx)).trans_le h

theorem perspective_radial_sign {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hF : ∀ x, 0<F x) (hP : ∀ x, 0<deriv F x)
    (hK : ∀ x, 0<deriv (deriv F) x)
    (hl : Tendsto (fun r => F r-r*deriv F r) atTop (𝓝 0)) (x : ℝ) :
    0 < F x-x*deriv F x := by
  by_cases hx : x<0
  · exact sub_pos.mpr ((mul_neg_of_neg_of_pos hx (hP x)).trans (hF x))
  let G := fun r => F r-r*deriv F r
  have hd (r : ℝ) : HasDerivAt G (-r*deriv (deriv F) r) r := by
    have h1 := (hs.differentiable (by simp) r).hasDerivAt
    have h2 := ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp) r).hasDerivAt
    have H := h1.sub ((hasDerivAt_id r).mul h2)
    convert H using 1
    simp only [id_eq,one_mul]
    ring
  have hS : StrictAntiOn G (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun r _ => (hd r).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hd r).deriv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (hK r)
  change 0 < G x
  by_contra! h0
  have hs' := hS (show x ∈ Ici 0 from le_of_not_gt hx)
    (show x+1 ∈ Ici 0 from mem_Ici.mpr (by linarith)) (by linarith : x<x+1)
  have hNeg : G (x+1)<0 := hs'.trans_le h0
  obtain ⟨r,hr,hR⟩ := ((hl.eventually_const_lt hNeg).and (eventually_gt_atTop (x+1))).exists
  have H := hS (show x+1 ∈ Ici 0 from mem_Ici.mpr (by linarith))
    (show r ∈ Ici 0 from mem_Ici.mpr (by linarith)) hR
  exact (not_lt_of_ge H.le) hr

theorem strict_radial_mono {F : ℝ → ℝ} (hD : Differentiable ℝ F)
    (h : ∀ x, 0 < F x-x*deriv F x) (v : ℝ) :
    StrictMonoOn (fun r => radialPerspective F r v) (Ioi 0) := by
  have hd (r : ℝ) (hr : 0<r) :
      HasDerivAt (fun r => radialPerspective F r v) (F (v/r)-(v/r)*deriv F (v/r)) r := by
    have hQ := (hasDerivAt_const r v).div (hasDerivAt_id r) hr.ne'
    have H := (hasDerivAt_id r).mul ((hD (v/r)).hasDerivAt.comp r hQ)
    convert H using 1
    simp only [Function.comp_apply,id_eq,one_mul,mul_one]
    field_simp
    <;> ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    rw [(hd r hr).deriv]
    exact h _

theorem radial_subadditive {F : ℝ → ℝ} (hC : ConvexOn ℝ univ F)
    {r s : ℝ} (hr : 0<r) (hs : 0<s) (v w : ℝ) :
    radialPerspective F (r+s) (v+w) ≤ radialPerspective F r v + radialPerspective F s w := by
  have hab : r/(r+s)+s/(r+s) = 1 := by field_simp
  have H := hC.2 (mem_univ (v/r)) (mem_univ (w/s))
    (div_nonneg hr.le (add_nonneg hr.le hs.le)) (div_nonneg hs.le (add_nonneg hr.le hs.le)) hab
  have he : (r/(r+s))*(v/r)+(s/(r+s))*(w/s) = (v+w)/(r+s) := by
    field_simp [hr.ne',hs.ne'] <;> ring
  simp only [smul_eq_mul,he] at H
  unfold radialPerspective
  have H2 := mul_le_mul_of_nonneg_left H (add_nonneg hr.le hs.le)
  convert H2 using 1
  field_simp
  <;> ring

theorem cube_root_strict_subadditive {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (a+b)^(1/3:ℝ) < a^(1/3:ℝ)+b^(1/3:ℝ) := by
  have hpow {x : ℝ} (hx : 0≤x) : (x^(1/3:ℝ))^(3:ℕ) = x := by
    rw [← rpow_natCast,← rpow_mul hx]
    norm_num
  have hp := rpow_pos_of_pos ha (1/3:ℝ)
  have hq := rpow_pos_of_pos hb (1/3:ℝ)
  have hs : (a+b) < (a^(1/3:ℝ)+b^(1/3:ℝ))^3 := by
    have H := mul_pos (mul_pos hp hq) (add_pos hp hq)
    nlinarith only [hpow ha.le,hpow hb.le,H]
  by_contra! hc
  have H := pow_le_pow_left₀ (add_nonneg hp.le hq.le) hc 3
  rw [hpow (add_nonneg ha.le hb.le)] at H
  exact (not_lt_of_ge H) hs

theorem xuSlope_strict {F : ℝ → ℝ} (hD : Differentiable ℝ F)
    (hC : ConvexOn ℝ univ F) (hP : ∀ x, 0 < F x-x*deriv F x)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (v w : ℝ) :
    xuSlope F (a+b) (v+w) < xuSlope F a v + xuSlope F b w := by
  unfold xuSlope
  apply (strict_radial_mono hD hP (v+w)
    (show (a+b)^(1/3:ℝ) ∈ Ioi 0 from rpow_pos_of_pos (add_pos ha hb) _)
    (show a^(1/3:ℝ)+b^(1/3:ℝ) ∈ Ioi 0 from add_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _))
    (cube_root_strict_subadditive ha hb)).trans_le
  exact radial_subadditive hC (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _) v w

#print axioms xuSlope_strict
end XuSchwarz
