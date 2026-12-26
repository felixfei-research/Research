import KleinGordonSlitResonantProjection

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2200000

/-- The actual Borel field has the first-pole expansion with logarithmic
norm remainder throughout the whole principal slit, including both
exterior banks. The residue is precisely the third-mode source endpoint
projection divided by 2μ; no nonvanishing assumption is made. -/
theorem actual_slit_residue_expansion (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener, Tendsto G (nhdsWithin μ {p : ℂ | μ-p∈Complex.slitPlane}) (nhds Gμ) ∧
      ∃ r : ℝ,0<r ∧ r<1/2 ∧ ∃ L : ℝ,0≤L ∧ ∀ p : ℂ,
        ‖p-μ‖<r → μ-p∈Complex.slitPlane →
        ‖U p-(p-μ)⁻¹ • ((2*μ)⁻¹ • thirdResonantProjection Gμ)‖≤L*(1+|Real.log ‖p-μ‖|) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  let P := thirdResonantProjection
  obtain ⟨Gμ,hGT,r0,hr0,hr01,M,hM,hMbound⟩ := actual_slit_absolute_source_rate c C q hc3 hC hq hc
  obtain ⟨r1,hr1,hr11,B,hB,hBbound⟩ := actual_slit_source_uniform_bound c C q hc3 hC hq hc
  let r := min r0 r1
  have hr : 0<r := lt_min hr0 hr1
  have hr01' : r<1/2 := (min_le_left _ _).trans_lt hr01
  let L := B+M+‖P Gμ‖
  have hL : 0≤L := by unfold L;positivity
  refine ⟨Gμ,hGT,r,hr,hr01',L,hL,?_⟩
  intro p hp hs
  let δ := ‖p-μ‖
  have hδ : 0<δ := by
    apply norm_pos_iff.mpr
    intro h
    exact (Complex.slitPlane_ne_zero hs) (by apply neg_eq_zero.mp;rw [neg_sub,h])
  obtain ⟨w,hw,hwEq⟩ := resonanceLogStrip_covers_slit r hr p hp hs
  have hd := resonancePoint_domain r hr (by linarith [firstOddResonance_range.1]) w hw
  rw [hwEq] at hd
  have hnear := hp.trans hr01'
  have hPR := actual_slit_resonant_projection_bound c C q hc3 hC hq hc p hd.1 hd.2 hnear
  change ‖(p-μ) • U p-(p+μ)⁻¹ • P (G p)‖≤δ*‖G p‖ at hPR
  have hGbound : ‖G p‖≤B := hBbound p (hp.trans_le (min_le_right _ _)) hs
  have hGdiff : ‖G p-Gμ‖≤M*δ*(1+|Real.log δ|) := hMbound p (hp.trans_le (min_le_left _ _)) hs
  have hμnorm : ‖μ‖=firstOddResonance := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [firstOddResonance_range.1])]
  have hplus : 1≤‖p+μ‖ := by
    have h := norm_sub_norm_le (2*μ) (μ-p)
    rw [show 2*μ-(μ-p)=p+μ by ring,norm_mul,Complex.norm_ofNat,hμnorm,norm_sub_rev] at h
    linarith [firstOddResonance_range.1]
  have htwo : 1≤‖(2:ℂ)*μ‖ := by rw [norm_mul,Complex.norm_ofNat,hμnorm];linarith [firstOddResonance_range.1]
  have hplus0 : p+μ≠0 := norm_pos_iff.mp (by linarith)
  have htwo0 : (2:ℂ)*μ≠0 := norm_pos_iff.mp (by linarith)
  have hμ0 : μ≠0 := by intro h;apply htwo0;rw [h,mul_zero]
  have hInv : ‖(p+μ)⁻¹‖≤1 := by rw [norm_inv];exact inv_le_one_of_one_le₀ hplus
  have hInvdiff : ‖(p+μ)⁻¹-((2:ℂ)*μ)⁻¹‖≤δ := by
    rw [show (p+μ)⁻¹-((2:ℂ)*μ)⁻¹=(μ-p)/((p+μ)*(2*μ)) by field_simp [hplus0,htwo0,hμ0] <;> ring]
    rw [norm_div,norm_sub_rev,norm_mul]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hplus htwo)
  have hV : ‖(p+μ)⁻¹ • P (G p)-((2:ℂ)*μ)⁻¹ • P Gμ‖≤M*δ*(1+|Real.log δ|)+δ*‖P Gμ‖ := by
    rw [show (p+μ)⁻¹ • P (G p)-((2:ℂ)*μ)⁻¹ • P Gμ=
      (p+μ)⁻¹ • P (G p-Gμ)+((p+μ)⁻¹-((2:ℂ)*μ)⁻¹) • P Gμ by rw [map_sub,smul_sub,sub_smul];abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    apply add_le_add
    · calc
        _ ≤ 1*‖G p-Gμ‖ := mul_le_mul hInv (thirdResonantProjection_norm_le _) (norm_nonneg _) (by norm_num)
        _ ≤ _ := by rw [one_mul];exact hGdiff
    · exact mul_le_mul_of_nonneg_right hInvdiff (norm_nonneg _)
  have hScaled : ‖(p-μ) • U p-((2:ℂ)*μ)⁻¹ • P Gμ‖≤δ*(L*(1+|Real.log δ|)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((p+μ)⁻¹ • P (G p)) _).trans ?_
    have h := add_le_add (hPR.trans (mul_le_mul_of_nonneg_left hGbound hδ.le)) hV
    refine h.trans ?_
    unfold L
    nlinarith [mul_nonneg (mul_nonneg hB hδ.le) (abs_nonneg (Real.log δ)),mul_nonneg (mul_nonneg (norm_nonneg (P Gμ)) hδ.le) (abs_nonneg (Real.log δ))]
  have hpm0 : p-μ≠0 := norm_pos_iff.mp hδ
  have hEq : U p-(p-μ)⁻¹ • (((2:ℂ)*μ)⁻¹ • P Gμ) =
      (p-μ)⁻¹ • ((p-μ) • U p-((2:ℂ)*μ)⁻¹ • P Gμ) := by
    simp only [smul_sub,smul_smul,inv_mul_cancel₀ hpm0,one_smul]
  rw [hEq,norm_smul,norm_inv]
  change δ⁻¹ * ‖(p-μ) • U p-((2:ℂ)*μ)⁻¹ • P Gμ‖≤L*(1+|Real.log δ|)
  calc
    _ ≤ δ⁻¹*(δ*(L*(1+|Real.log δ|))) := mul_le_mul_of_nonneg_left hScaled (inv_nonneg.mpr hδ.le)
    _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]

end KGActual
#print axioms KGActual.actual_slit_residue_expansion
