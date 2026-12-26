import KleinGordonFiniteLateralJump
import KleinGordonTruncatedRayScaling

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2600000

/-- Actual asymptotic first-resonance jump of the two infinite directional
Borel-Laplace sums, with the clockwise residue coefficient. Every
sufficiently small pair of fixed symmetric nonreal ray directions
constructed below shares the limit. This asserts the true Borel sums;
identification with named physical inner solutions is a separate issue. -/
theorem actual_infinite_lateral_borel_jump (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener, Tendsto G (nhdsWithin μ {p:ℂ | μ-p∈Complex.slitPlane}) (nhds Gμ) ∧
      ∃ r0 : ℝ,0<r0 ∧ r0<1/2 ∧ ∀ x Y : ℝ,0<x→0<Y→x+Y<r0→
        let wPlus := μ+(x:ℂ)+Complex.I*(Y:ℂ)
        let wMinus := μ+(x:ℂ)-Complex.I*(Y:ℂ)
        let T := ‖wPlus‖
        let pPlus := (T:ℂ)⁻¹*wPlus
        let pMinus := (T:ℂ)⁻¹*wMinus
        Tendsto (fun r:ℝ=>Complex.exp ((r:ℂ)*μ) •
          (actualBorelLaplaceRay U pPlus (r:ℂ)-actualBorelLaplaceRay U pMinus (r:ℂ)))
          atTop (nhds (((-(2*Real.pi:ℝ):ℂ)*Complex.I) • ((2*μ)⁻¹ • thirdResonantProjection Gμ))) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  obtain ⟨Gμ,hGT,r0,hr0,hr01,L,hL,hExp⟩ := actual_slit_residue_expansion c C q hc3 hC hq hc
  let R := (2*μ)⁻¹ • thirdResonantProjection Gμ
  have hR : ∀ p : ℂ,‖p-μ‖<r0→μ-p∈Complex.slitPlane→‖U p-(p-μ)⁻¹ • R‖≤L*(1+|Real.log ‖p-μ‖|) := hExp
  refine ⟨Gμ,hGT,r0,hr0,hr01,?_⟩
  intro x Y hx hY hxy
  let wp := μ+(x:ℂ)+Complex.I*(Y:ℂ)
  let wm := μ+(x:ℂ)-Complex.I*(Y:ℂ)
  let T := ‖wp‖
  let pp := (T:ℂ)⁻¹*wp
  let pm := (T:ℂ)⁻¹*wm
  let X := firstOddResonance+x
  have hX : 0<X := by unfold X;linarith [firstOddResonance_range.1]
  have hwpr : wp.re=X := by simp [wp,μ,X,Complex.add_re,Complex.mul_re]
  have hwmr : wm.re=X := by simp [wm,μ,X,Complex.add_re,Complex.mul_re,Complex.sub_re]
  have hwpi : wp.im=Y := by simp [wp,μ,Complex.add_im,Complex.mul_im]
  have hwmi : wm.im= -Y := by simp [wm,μ,Complex.add_im,Complex.mul_im,Complex.sub_im]
  have hwconj : wm=starRingEnd ℂ wp := by
    apply Complex.ext <;> simp [hwpr,hwmr,hwpi,hwmi]
  have hT : 0<T := norm_pos_iff.mpr (by intro h;rw [h,Complex.zero_re] at hwpr;linarith)
  have hT0 : (T:ℂ)≠0 := by exact_mod_cast hT.ne'
  have hTm : ‖wm‖=T := by rw [hwconj,Complex.norm_conj]
  have hpp : ‖pp‖=1 := by
    unfold pp;rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,show ‖wp‖=T from rfl,inv_mul_cancel₀ hT.ne']
  have hpm : ‖pm‖=1 := by
    unfold pm;rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,hTm,inv_mul_cancel₀ hT.ne']
  have hepp : (T:ℂ)*pp=wp := by unfold pp;rw [←mul_assoc,mul_inv_cancel₀ hT0,one_mul]
  have hepm : (T:ℂ)*pm=wm := by unfold pm;rw [←mul_assoc,mul_inv_cancel₀ hT0,one_mul]
  have hppr : pp.re=X/T := by unfold pp;rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hwpr];ring
  have hpmr : pm.re=X/T := by unfold pm;rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hwmr];ring
  have hppi : pp.im=Y/T := by unfold pp;rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hwpi];ring
  have hpmi : pm.im= -(Y/T) := by unfold pm;rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hwmi];ring
  let η := Y/T
  have hη : 0<η := div_pos hY hT
  have hppim : η≤|pp.im| := by rw [hppi,abs_of_pos hη]
  have hpmim : η≤|pm.im| := by rw [hpmi,abs_neg,abs_of_pos hη]
  have hpp0 : pp.im≠0 := by rw [hppi];exact hη.ne'
  have hpm0 : pm.im≠0 := by rw [hpmi,neg_ne_zero];exact hη.ne'
  obtain ⟨B,ν,hB,hν,hTail⟩ := actual_borel_laplace_tail c C q hc3 hC hq hc η hη
  let K := ‖R‖/x+L*(1+|Real.log x|)
  let E : ℝ→ℝ := fun r=>2*L*bankLogIntegral r x+4*Y*Real.exp (-r*x)*K+
    2*B*Real.exp (ν*T)*Real.exp (-r*x)
  have hK : 0≤K := by unfold K;positivity
  have hExp0 : Tendsto (fun r:ℝ=>Real.exp (-r*x)) atTop (nhds 0) := by
    have h : Tendsto (fun r:ℝ=> -r*x) atTop atBot := by
      have h0 : Tendsto (fun r:ℝ=>r*(-x)) atTop atBot := tendsto_id.atTop_mul_const_of_neg (by linarith)
      exact h0.congr (fun r=>by ring)
    exact Real.tendsto_exp_atBot.comp h
  have hE : Tendsto E atTop (nhds 0) := by
    have h1 := (bankLogIntegral_tendsto_zero x hx.le).const_mul (2*L)
    have h2 := (hExp0.const_mul (4*Y)).mul_const K
    have h3 := hExp0.const_mul (2*B*Real.exp (ν*T))
    simpa [E] using (h1.add h2).add h3
  let J : ℝ→Wiener := fun r=>Complex.exp ((r:ℂ)*μ) •
    (actualBorelLaplaceRay U pp (r:ℂ)-actualBorelLaplaceRay U pm (r:ℂ))
  let Res := ((-(2*Real.pi:ℝ):ℂ)*Complex.I) • R
  have hEv : ∀ᶠ r : ℝ in atTop,0≤r ∧ ν+1≤r*(X/T) := by
    have hpos : 0<X/T := div_pos hX hT
    filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop ((ν+1)/(X/T))] with r hr he
    exact ⟨hr,(div_le_iff₀ hpos).1 he⟩
  have hErr : ∀ᶠ r in atTop,‖J r-Res‖≤E r := by
    filter_upwards [hEv] with r hr
    have hpRe : ((r:ℂ)*pp).re=r*(X/T) := by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hppr]
    have hmRe : ((r:ℂ)*pm).re=r*(X/T) := by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hpmr]
    have hppν : ν<((r:ℂ)*pp).re := by rw [hpRe];linarith [hr.2]
    have hpmν : ν<((r:ℂ)*pm).re := by rw [hmRe];linarith [hr.2]
    obtain ⟨hiP,hboundP⟩ := hTail pp (r:ℂ) hpp hppim hppν
    obtain ⟨hiM,hboundM⟩ := hTail pm (r:ℂ) hpm hpmim hpmν
    let TailP := ∫ t in Ioi T,rayLaplaceIntegrand U pp (r:ℂ) t
    let TailM := ∫ t in Ioi T,rayLaplaceIntegrand U pm (r:ℂ) t
    have heP : actualBorelLaplaceRay U pp (r:ℂ)=truncatedBorelLaplace U (r:ℂ) wp+TailP := by
      rw [←hepp]
      exact actual_laplace_truncation_plus_tail c C q hc3 hC hq hc pp (r:ℂ) hpp0 T hT hiP
    have heM : actualBorelLaplaceRay U pm (r:ℂ)=truncatedBorelLaplace U (r:ℂ) wm+TailM := by
      rw [←hepm]
      exact actual_laplace_truncation_plus_tail c C q hc3 hC hq hc pm (r:ℂ) hpm0 T hT hiM
    have hScaledTail (v : Wiener) (hv : ‖v‖≤ B*Real.exp (-(r*(X/T)-ν)*T)/(r*(X/T)-ν)) :
        ‖Complex.exp ((r:ℂ)*μ) • v‖≤B*Real.exp (ν*T)*Real.exp (-r*x) := by
      rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have hμre : μ.re=firstOddResonance := by simp [μ]
      rw [hμre]
      have hden : 1≤r*(X/T)-ν := by linarith [hr.2]
      have ht1 := div_le_self (show 0≤B*Real.exp (-(r*(X/T)-ν)*T) by positivity) hden
      calc
        _ ≤ Real.exp (r*firstOddResonance)*(B*Real.exp (-(r*(X/T)-ν)*T)) :=
          mul_le_mul_of_nonneg_left (hv.trans ht1) (Real.exp_nonneg _)
        _ = _ := by
          rw [←mul_assoc,mul_comm (Real.exp _) B,mul_assoc,←Real.exp_add]
          rw [mul_assoc B,←Real.exp_add]
          congr 2
          have h0 : r*(X/T)*T=r*X := by field_simp [hT.ne']
          rw [show -(r*(X/T)-ν)*T= -(r*(X/T)*T)+ν*T by ring,h0]
          unfold X
          ring
    have hTP : ‖Complex.exp ((r:ℂ)*μ) • TailP‖≤B*Real.exp (ν*T)*Real.exp (-r*x) := by
      apply hScaledTail
      have h := hboundP T hT.le
      rw [hpRe] at h
      exact h
    have hTM : ‖Complex.exp ((r:ℂ)*μ) • TailM‖≤B*Real.exp (ν*T)*Real.exp (-r*x) := by
      apply hScaledTail
      have h := hboundM T hT.le
      rw [hmRe] at h
      exact h
    have hFinite := actual_finite_lateral_jump_bound c C q hc3 hC hq hc R L r0 hL hr0 hr01 hR r x Y hr.1 hx hY hxy
    change ‖Complex.exp ((r:ℂ)*μ) • (truncatedBorelLaplace U (r:ℂ) wp-truncatedBorelLaplace U (r:ℂ) wm)-Res‖≤
      2*L*bankLogIntegral r x+4*Y*Real.exp (-r*x)*K at hFinite
    unfold J
    rw [heP,heM]
    let A := Complex.exp ((r:ℂ)*μ) • (truncatedBorelLaplace U (r:ℂ) wp-truncatedBorelLaplace U (r:ℂ) wm)-Res
    have he : Complex.exp ((r:ℂ)*μ) • ((truncatedBorelLaplace U (r:ℂ) wp+TailP)-(truncatedBorelLaplace U (r:ℂ) wm+TailM))-Res =
      A+(Complex.exp ((r:ℂ)*μ) • TailP)-(Complex.exp ((r:ℂ)*μ) • TailM) := by
      simp only [A,smul_sub,smul_add]
      abel
    rw [he]
    have hh := norm_sub_le (A+Complex.exp ((r:ℂ)*μ) • TailP) (Complex.exp ((r:ℂ)*μ) • TailM)
    have hh2 := norm_add_le A (Complex.exp ((r:ℂ)*μ) • TailP)
    change ‖A‖≤_ at hFinite
    unfold E
    linarith
  have hlim : Tendsto J atTop (nhds Res) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) hErr hE
  exact hlim

end KGActual
#print axioms KGActual.actual_infinite_lateral_borel_jump
