import SKPankovActualPreterminalWedgeComplete
import SKPankovGammaAndCenterEndpoint

/-! Translate the exact earlier contact-derived gamma/center bounds and
original density ratios into the uniform gamma and core inputs used by
the genuine inverse-flow wedge. No new density inequality is assumed. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

open SKPankovContact

theorem actual_contact_scale_supplies_wedge_inputs
    (γ : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (t₀ D β b K L k : ℝ) (ht₀ : (1:ℝ)/2≤t₀) (hD : 0<D) (hβ : 0<β) (hL : 0<L) (hk : 0<k)
    (hγNN : ∀ r,0≤γ r) (hpNN : ∀ r z,0≤p r z)
    (hContact : ∀ t∈Ico t₀ 1,
      gammaLowerScale D β b K L ≤ γ t*Real.sqrt (1-t) ∧
      γ t*Real.sqrt (1-t)≤gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L*p t 0≤Real.sqrt (1-t) ∧
      Real.sqrt (1-t)≤gaussianTailCoefficient gammaUpperScale D β*p t 0)
    (hRatioLo : ∀ t∈Ico t₀ 1,∀ z,Real.exp (-z^2/(2*t)-γ t*|z|)*p t 0≤p t z)
    (hRatioHi : ∀ t∈Ico t₀ 1,∀ z,p t z≤p t 0*Real.exp (γ t*|z|)) :
    let a := gammaUpperScale
    let U := (centerUpperFactor a L)⁻¹
    let ℓ := ratioCoreFloor a (5/(4*k))/gaussianTailCoefficient a D β
    0<a ∧ 0<U ∧ 0<ℓ ∧
      (∀ r∈Ico t₀ 1,γ r≤a/Real.sqrt (1-r)) ∧
      (∀ r∈Ico t₀ 1,∀ z,|z|≤(5/(4*k))*Real.sqrt (1-r)→ℓ*Real.sqrt (1-r)≤p r z) ∧
      (∀ r∈Ico t₀ 1,∀ z,p r z≤U*Real.sqrt (1-r)*Real.exp (a*|z|/Real.sqrt (1-r))) := by
  let a := gammaUpperScale
  let U := (centerUpperFactor a L)⁻¹
  let ℓ := ratioCoreFloor a (5/(4*k))/gaussianTailCoefficient a D β
  have ha : 0<a := gammaUpperScale_pos
  have hCF : 0<centerUpperFactor a L := centerUpperFactor_pos a hL
  have hGC : 0<gaussianTailCoefficient a D β := gaussianTailCoefficient_pos a hD hβ
  have hU : 0<U := inv_pos.mpr hCF
  have hℓ : 0<ℓ := div_pos (Real.exp_pos _) hGC
  have hh (r : ℝ) (hr : r∈Ico t₀ 1) : 0<Real.sqrt (1-r) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hr.2)
  have hh1 (r : ℝ) (hr : r∈Ico t₀ 1) : Real.sqrt (1-r)≤1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨zero_le_one,by nlinarith only [ht₀,hr.1]⟩
  have hRate (r : ℝ) (hr : r∈Ico t₀ 1) : γ r≤a/Real.sqrt (1-r) :=
    (le_div_iff₀ (hh r hr)).mpr (hContact r hr).2.1
  refine ⟨ha,hU,hℓ,hRate,?_,?_⟩
  · intro r hr z hz
    exact core_density_floor_from_center r (Real.sqrt (1-r)) (γ r) a (5/(4*k))
      (gaussianTailCoefficient a D β) (p r) (ht₀.trans hr.1) (hh r hr) (hh1 r hr)
      (hγNN r) (hContact r hr).2.1 (by positivity) hGC (hpNN r 0)
      (hContact r hr).2.2.2 (hRatioLo r hr) z hz
  · intro r hr z
    have hP0 : p r 0≤U*Real.sqrt (1-r) := by
      have h := (le_div_iff₀ hCF).mpr (by simpa only [mul_comm] using (hContact r hr).2.2.1)
      simpa only [U,div_eq_mul_inv,mul_comm] using h
    have hExp : γ r*|z|≤a*|z|/Real.sqrt (1-r) := by
      calc
        _ ≤ (a/Real.sqrt (1-r))*|z| := mul_le_mul_of_nonneg_right (hRate r hr) (abs_nonneg _)
        _ = _ := by ring
    exact (hRatioHi r hr z).trans
      (mul_le_mul hP0 (Real.exp_le_exp.mpr hExp) (Real.exp_pos _).le
        (mul_nonneg hU.le (Real.sqrt_nonneg _)))

#print axioms actual_contact_scale_supplies_wedge_inputs

end
end SKPankov
