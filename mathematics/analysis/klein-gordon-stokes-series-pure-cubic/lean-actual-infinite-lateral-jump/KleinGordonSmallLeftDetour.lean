import KleinGordonHorizontalBankRemainder

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2400000

/-- After exact pole primitive subtraction the left half-circle connector
has a vanishing absolute normalized contribution as the radius goes to
zero, at each fixed real Laplace parameter. -/
theorem actual_small_left_detour (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (R : Wiener) (L r0 : ℝ) (hL : 0≤L) (hr0 : 0<r0) (hr01 : r0<1/2)
    (hR : ∀ p : ℂ,‖p-(firstOddResonance:ℂ)‖<r0→(firstOddResonance:ℂ)-p∈Complex.slitPlane→
      ‖diskExtendedBorel c C q hc3 hC hq hc p-(p-(firstOddResonance:ℂ))⁻¹ • R‖≤
        L*(1+|Real.log ‖p-(firstOddResonance:ℂ)‖|))
    (r ρ : ℝ) (hr : 0≤r) (hρ : 0<ρ) (hρr : ρ<r0) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let Q := normalizedRemainderPrimitive U (r:ℂ) R
    let μ : ℂ := (firstOddResonance:ℂ)
    ‖Q (μ-Complex.I*(ρ:ℂ))-Q (μ+Complex.I*(ρ:ℂ))‖≤
      Real.pi*ρ*Real.exp (r*ρ)*L*(1+|Real.log ρ|) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let Q := normalizedRemainderPrimitive U (r:ℂ) R
  let μ : ℂ := (firstOddResonance:ℂ)
  let p : ℂ→ℂ := fun θ=>resonancePoint ((Real.log ρ:ℂ)+Complex.I*θ)
  let F : ℂ→Wiener := fun p=>Complex.exp (-(r:ℂ)*(p-μ)) • (U p-(p-μ)⁻¹ • R)
  let a := -(Real.pi/2)
  let b := Real.pi/2
  let H : ℝ→Wiener := fun θ=>Q (p (θ:ℂ))
  let h : ℝ→Wiener := fun θ=>(Complex.I*(p (θ:ℂ)-μ)) • F (p (θ:ℂ))
  have hab : a≤b := by unfold a b;linarith [Real.pi_pos]
  have hgeo (θ : ℝ) (hθ : θ∈Icc a b) :
      p (θ:ℂ)∈FirstOpenDomain ∧ μ-p (θ:ℂ)∈Complex.slitPlane ∧ ‖p (θ:ℂ)-μ‖=ρ := by
    let w := (Real.log ρ:ℂ)+Complex.I*(θ:ℂ)
    have hwr : w.re=Real.log ρ := by simp [w,Complex.add_re,Complex.mul_re]
    have hwi : w.im=θ := by simp [w,Complex.add_im,Complex.mul_im]
    have hw : w∈resonanceLogStrip r0 := by
      refine ⟨?_,?_⟩
      · rw [hwr];exact Real.log_lt_log hρ hρr
      · rw [hwi,abs_lt]
        exact ⟨by dsimp [a] at hθ;linarith [hθ.1,Real.pi_pos],by dsimp [b] at hθ;linarith [hθ.2,Real.pi_pos]⟩
    have hdom := resonancePoint_domain r0 hr0 (by linarith [firstOddResonance_range.1]) w hw
    refine ⟨hdom.1,?_,?_⟩
    · change μ-resonancePoint w∈Complex.slitPlane
      rw [resonancePoint,show μ-((firstOddResonance:ℂ)-Complex.exp w)=Complex.exp w by unfold μ;ring]
      rw [Complex.mem_slitPlane_iff]
      by_cases hz : θ=0
      · left;rw [Complex.exp_re,hwi,hz,Real.cos_zero,mul_one];exact Real.exp_pos _
      · right;rw [Complex.exp_im,hwi]
        apply mul_ne_zero (Real.exp_pos _).ne'
        rcases lt_or_gt_of_ne hz with hn|hpos
        · have hh := Real.sin_pos_of_pos_of_lt_pi (show 0< -θ by linarith) (show -θ<Real.pi by have hh := hθ.1;dsimp [a] at hh;linarith [Real.pi_pos])
          rw [Real.sin_neg] at hh;linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by have hh := hθ.2;dsimp [b] at hh;linarith [Real.pi_pos])).ne'
    · change ‖resonancePoint w-μ‖=ρ
      rw [resonancePoint_dist,Complex.norm_exp,hwr,Real.exp_log hρ]
  have hp (θ : ℝ) : HasDerivAt p (Complex.I*(p (θ:ℂ)-μ)) (θ:ℂ) := by
    have hg := (hasDerivAt_const (θ:ℂ) (Real.log ρ:ℂ)).add ((hasDerivAt_id (θ:ℂ)).const_mul Complex.I)
    have hexp := (Complex.hasDerivAt_exp ((Real.log ρ:ℂ)+Complex.I*(θ:ℂ))).comp (θ:ℂ) hg
    have hP := (hasDerivAt_const (θ:ℂ) μ).sub hexp
    apply hP.congr_deriv
    simp only [mul_one,zero_add,zero_sub,p,resonancePoint,μ]
    ring
  have hD (θ : ℝ) (hθ : θ∈Icc a b) : HasDerivAt H (h θ) θ := by
    have hg := hgeo θ hθ
    have hQ0 : HasDerivAt Q (F (p (θ:ℂ))) (p (θ:ℂ)) :=
      actual_normalized_remainder_primitive_deriv c C q hc3 hC hq hc (r:ℂ) R (p (θ:ℂ)) hg.1 hg.2.1
    have hd := hQ0.scomp (θ:ℂ) (hp θ)
    have hd' : HasDerivAt (fun θ:ℂ=>Q (p θ)) (h θ) (θ:ℂ) := hd
    have he := hd'.complexToReal_fderiv'.comp_hasDerivAt θ Complex.ofRealCLM.hasDerivAt
    simpa [H,Complex.ofRealCLM_apply] using he
  have hpc : Continuous (fun θ:ℝ=>p (θ:ℂ)) := by unfold p resonancePoint;fun_prop
  have hC' : ContinuousOn h (Icc a b) := by
    intro θ hθ
    have hg := hgeo θ hθ
    have hU : ContinuousAt U (p (θ:ℂ)) := (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ hg.1).continuousAt
    have hδ : p (θ:ℂ)-μ≠0 := norm_pos_iff.mp (by rw [hg.2.2];exact hρ)
    have hF0 : ContinuousAt F (p (θ:ℂ)) :=
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).smul
        (hU.sub (((continuousAt_id.sub continuousAt_const).inv₀ hδ).smul continuousAt_const))
    have hFc := ContinuousAt.comp (f:=fun θ:ℝ=>p (θ:ℂ)) (g:=F) (x:=θ) hF0 hpc.continuousAt
    exact ((continuousAt_const.mul (hpc.sub continuous_const).continuousAt).smul hFc).continuousWithinAt
  have hi : IntervalIntegrable h volume a b := by rw [←uIcc_of_le hab] at hC';exact hC'.intervalIntegrable
  have hInt : (∫ θ in a..b,h θ)=H b-H a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [uIcc_of_le hab];exact hD
  have hbound (θ : ℝ) (hθ : θ∈Icc a b) : ‖h θ‖≤ρ*Real.exp (r*ρ)*L*(1+|Real.log ρ|) := by
    obtain ⟨hd,hslit,hEq⟩ := hgeo θ hθ
    have hRe : (- (r:ℂ)*(p (θ:ℂ)-μ)).re≤r*ρ := by
      rw [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      have hh := Complex.abs_re_le_norm (p (θ:ℂ)-μ)
      rw [hEq] at hh
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hr]
    have hE := Real.exp_le_exp.mpr hRe
    unfold h F
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul,norm_smul,Complex.norm_exp,hEq]
    have hRem := hR (p (θ:ℂ)) (by rw [hEq];exact hρr) hslit
    rw [hEq] at hRem
    calc
      _ ≤ ρ*(Real.exp (r*ρ)*(L*(1+|Real.log ρ|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hE hRem (norm_nonneg _) (Real.exp_nonneg _)) hρ.le
      _ = _ := by ring
  have hbEq : p (b:ℂ)=μ-Complex.I*(ρ:ℂ) := by
    unfold p resonancePoint b
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hρ,mul_comm Complex.I,Complex.exp_mul_I]
    simp [Real.cos_pi_div_two,Real.sin_pi_div_two,μ,mul_comm]
  have haEq : p (a:ℂ)=μ+Complex.I*(ρ:ℂ) := by
    unfold p resonancePoint a
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hρ,mul_comm Complex.I,Complex.exp_mul_I]
    simp [Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two,μ,mul_comm]
  change ‖Q (μ-Complex.I*(ρ:ℂ))-Q (μ+Complex.I*(ρ:ℂ))‖≤_
  rw [←hbEq,←haEq]
  change ‖H b-H a‖≤_
  rw [←hInt]
  calc
    _ ≤ (ρ*Real.exp (r*ρ)*L*(1+|Real.log ρ|))*|b-a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun θ hθ=>hbound θ (by rw [uIoc_of_le hab] at hθ;exact Ioc_subset_Icc_self hθ))
    _ = _ := by unfold a b;rw [abs_of_nonneg (sub_nonneg.mpr hab)];ring

end KGActual
#print axioms KGActual.actual_small_left_detour
