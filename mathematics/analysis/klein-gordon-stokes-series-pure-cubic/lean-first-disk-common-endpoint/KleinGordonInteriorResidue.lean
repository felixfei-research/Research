import KleinGordonDiskBoundarySource

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

noncomputable def thirdResonantProjection : Wiener→L[ℂ] Wiener :=
  wienerDiagonalCLM (fun n=>if n=3 ∨ n= -3 then 1 else 0) 1 zero_le_one
    (fun n=>by dsimp only;split_ifs <;> norm_num)

theorem thirdResonantProjection_apply (v : Wiener) (n : ℤ) :
    thirdResonantProjection v n=(if n=3 ∨ n= -3 then 1 else 0)*v n := rfl

theorem odd_lambda_beyond_third (n : ℤ) (hn : n%2=1) (h3 : ¬(n=3 ∨ n= -3)) :
    (n:ℝ)^2-1=0 ∨ 24≤(n:ℝ)^2-1 := by
  rcases (show n= -1 ∨ n=1 ∨ n≤ -5 ∨ 5≤n by omega) with rfl|rfl|hl|hr
  · left;norm_num
  · left;norm_num
  · right;have h : (n:ℝ)≤ -5 := by exact_mod_cast hl
    nlinarith [sq_nonneg ((n:ℝ)+5)]
  · right;have h : (5:ℝ)≤n := by exact_mod_cast hr
    nlinarith [sq_nonneg ((n:ℝ)-5)]

theorem disk_nonresonant_denominator (p : ℂ) (hp : 2≤‖p‖) (hμ : ‖p‖<firstOddResonance)
    (n : ℤ) (hn : n%2=1) (h3 : ¬(n=3 ∨ n= -3)) :
    1≤‖p^2-((n:ℂ)^2-1)‖ := by
  rcases odd_lambda_beyond_third n hn h3 with h|h
  · have h' : (n:ℂ)^2-1=0 := by exact_mod_cast h
    rw [h',sub_zero,norm_pow]
    nlinarith [mul_nonneg (show 0≤‖p‖-2 by linarith) (show 0≤‖p‖+2 by positivity)]
  · have hsq : ‖p‖^2<8 := by
      rw [←firstOddResonance_sq]
      exact (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg p).trans hμ.le)).2 hμ
    have he : ((n:ℝ)^2-1 : ℝ) = ‖(n:ℂ)^2-1‖ := by
      rw [show (n:ℂ)^2-1=(((n:ℝ)^2-1:ℝ):ℂ) by push_cast;rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(n:ℝ)^2-1)]
    have hd := norm_sub_norm_le ((n:ℂ)^2-1) (p^2)
    rw [←he,norm_pow,norm_sub_rev] at hd
    linarith

/-- The actual scaled Borel field differs from its third-mode source
projection by a norm error controlled by |p-μ| times the full source norm,
uniformly for all directions in the first-resonance disk annulus. -/
theorem actual_interior_resonant_projection_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (hp : 2≤‖p‖) (hμ : ‖p‖<firstOddResonance) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ‖(p-μ) • U p-(p+μ)⁻¹ • thirdResonantProjection (G p)‖≤‖p-μ‖*‖G p‖ := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  have hp0 : p≠0 := norm_pos_iff.mp (by linarith)
  have hpD : diskRayGood 1 p := by
    refine ⟨hp0,?_⟩
    simpa only [one_pow,mul_one,firstOddResonance_sq] using (sq_lt_sq₀ (norm_nonneg p) ((norm_nonneg p).trans hμ.le)).2 hμ
  have hpm : p+μ≠0 := by
    intro h
    have hpneg : p= -μ := eq_neg_of_add_eq_zero_left h
    rw [hpneg,norm_neg] at hμ
    have hnorm : ‖μ‖=firstOddResonance := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [firstOddResonance_range.1])]
    rw [hnorm] at hμ
    exact lt_irrefl _ hμ
  have hμ2 : μ^2=8 := by
    change ((firstOddResonance:ℝ):ℂ)^2=8
    exact_mod_cast firstOddResonance_sq
  obtain ⟨ho,_,_⟩ := complex_disk_ray_mode_eq c C q hc3 hC hq hc p hp0 1 zero_lt_one (by simpa using hμ)
  have hUodd : WienerParity (U p) 1 := by
    intro n hn
    have h := ho n hn
    change complexDiskRayField c C q hc3 hC hq hc p 1 n=0 at h
    rw [complexDiskRayField,if_pos zero_le_one,Complex.ofReal_one,one_mul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_eq_zero] at h
    exact h.resolve_left hp0
  have he := (actual_disk_integral_equation c C q hc3 hC hq hc p hpD).2.2
  let R : Wiener := (p-μ) • U p-(p+μ)⁻¹ • thirdResonantProjection (G p)
  change ‖R‖≤‖p-μ‖*‖G p‖
  rw [wiener_norm_eq,wiener_norm_eq,←tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    have hR : R n=(p-μ)*U p n-(p+μ)⁻¹*((if n=3 ∨ n= -3 then 1 else 0)*G p n) := by
      simp only [R,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,thirdResonantProjection_apply]
    rw [hR]
    by_cases hn3 : n=3 ∨ n= -3
    · have hl : (n:ℂ)^2-1=8 := by rcases hn3 with rfl|rfl <;> norm_num
      have h : (p+μ)*((p-μ)*U p n)=G p n := by
        have hEq := he n
        rw [hl] at hEq
        linear_combination hEq - hμ2*U p n
      have hres : (p-μ)*U p n=(p+μ)⁻¹*G p n := by
        apply (mul_left_cancel₀ hpm)
        rw [h,mul_inv_cancel_left₀ hpm]
      rw [if_pos hn3,one_mul,hres,sub_self,norm_zero]
      positivity
    · rw [if_neg hn3,zero_mul,mul_zero,sub_zero,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases hn : n%2=1
      · have hd := mul_le_mul_of_nonneg_right (disk_nonresonant_denominator p hp hμ n hn hn3) (norm_nonneg (U p n))
        rw [one_mul,←norm_mul,he n] at hd
        exact hd
      · rw [hUodd n hn,norm_zero]
        positivity
  · exact wiener_summable _
  · exact (wiener_summable _).mul_left _

/-- The scaled field (p-μ) U(p) has a finite Wiener-norm limit over the
entire interior approach to the positive first resonance. The residue
vector is exactly the ±3 source projection divided by 2μ. This is an
interior residue-type limit, not a meromorphic or complex slit expansion. -/
theorem actual_first_disk_interior_residue_limit (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener,
      Tendsto G (nhdsWithin μ {p : ℂ | ‖p‖<firstOddResonance}) (nhds Gμ) ∧
      Tendsto (fun p=> (p-μ) • U p) (nhdsWithin μ {p : ℂ | ‖p‖<firstOddResonance})
        (nhds ((2*μ)⁻¹ • thirdResonantProjection Gμ)) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  let l := nhdsWithin μ {p : ℂ | ‖p‖<firstOddResonance}
  have hμnorm : ‖μ‖=firstOddResonance := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [firstOddResonance_range.1])]
  obtain ⟨Gμ,hGlim⟩ := actual_first_disk_boundary_source_limit c C q hc3 hC hq hc μ hμnorm
  have hT : Tendsto (fun p:ℂ=>p) l (nhds μ) := nhdsWithin_le_nhds
  have hnear : ∀ᶠ p in l,2≤‖p‖ ∧ ‖p‖<firstOddResonance := by
    have hpos : ‖μ‖∈Ioi (2:ℝ) := by rw [hμnorm];exact firstOddResonance_range.1
    exact ((continuous_norm.continuousAt.tendsto.comp hT).eventually (isOpen_Ioi.mem_nhds hpos)).mono (fun p hp=>le_of_lt hp) |>.and self_mem_nhdsWithin
  obtain ⟨M,hM,hB⟩ := actual_complex_first_disk_source_bounded c C q hc3 hC hq hc
  let V : ℂ→Wiener := fun p=>(p+μ)⁻¹ • thirdResonantProjection (G p)
  have hμ0 : μ≠0 := norm_pos_iff.mp (by rw [hμnorm];linarith [firstOddResonance_range.1])
  have hpm : μ+μ≠0 := by
    rw [←two_mul];exact mul_ne_zero (by norm_num) hμ0
  have hInv : Tendsto (fun p:ℂ=>(p+μ)⁻¹) l (nhds ((μ+μ)⁻¹)) :=
    ((continuousAt_id.add continuousAt_const).inv₀ hpm).tendsto.comp hT
  have hV : Tendsto V l (nhds ((2*μ)⁻¹ • thirdResonantProjection Gμ)) := by
    simpa only [V,←two_mul] using hInv.smul (thirdResonantProjection.continuous.continuousAt.tendsto.comp hGlim)
  let R : ℂ→Wiener := fun p=>(p-μ) • U p-V p
  have hR : Tendsto R l (nhds 0) := by
    have hupper : Tendsto (fun p:ℂ=>‖p-μ‖*M) l (nhds 0) := by
      have ht0 : Tendsto (fun _ : ℂ=>μ) l (nhds μ) := tendsto_const_nhds
      have hMlim : Tendsto (fun _ : ℂ=>M) l (nhds M) := tendsto_const_nhds
      have h := ((hT.sub ht0).norm).mul hMlim
      simpa using h
    apply squeeze_zero_norm' (f:=fun p=>R p) _ hupper
    filter_upwards [hnear] with p hp
    exact (actual_interior_resonant_projection_bound c C q hc3 hC hq hc p hp.1 hp.2).trans
      (mul_le_mul_of_nonneg_left (hB p hp.1 hp.2) (norm_nonneg _))
  refine ⟨Gμ,hGlim,?_⟩
  have hsum := hR.add hV
  simpa [R,V,sub_add_cancel] using hsum

end KGActual
#print axioms KGActual.actual_first_disk_interior_residue_limit
