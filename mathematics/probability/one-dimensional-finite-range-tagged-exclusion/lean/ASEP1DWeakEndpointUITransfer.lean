import ASEP1DGenericFourthLpApprox
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem lineWeakEndpoint_normLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (χ:NNReal→LinePathL2 S ρ hρ hρ1 p hp)
    (hClip:Tendsto (fun T:NNReal=>∫a,min 1 (|χ T a|/Real.sqrt (T:ℝ))∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0))
    (hApprox:∀ε:ℝ,0<ε→∃A B:LineCylinderSpace,∀T:NNReal,0<T→
      ‖χ T-(lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ A T+
        lineCylinderIntegralL2 true S ρ hρ hρ1 p hp (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ B) T)‖
        ≤ε*Real.sqrt (T:ℝ)):
    Tendsto (fun T:NNReal=>‖χ T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let X:=fun T:NNReal=>(Real.sqrt (T:ℝ))⁻¹•χ T
  have hCl:Tendsto (fun T:NNReal=>∫a,min 1 |X T a|∂μ) atTop (𝓝 0):=by
    apply hClip.congr'
    apply Eventually.of_forall
    intro T
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (Real.sqrt (T:ℝ))⁻¹ (χ T)] with a ha
    change min 1 (|χ T a|/Real.sqrt (T:ℝ))=min 1 |X T a|
    change X T a=_ at ha
    rw [ha]
    change _=min 1 |(Real.sqrt (T:ℝ))⁻¹*χ T a|
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),div_eq_mul_inv,mul_comm]
  have H:=diffusiveUI_normConvergence μ atTop X hCl
  have hAp:∀ε:ℝ,0<ε→∃Y:NNReal→LinePathL2 S ρ hρ hρ1 p hp,∃C:ℝ,0≤C∧
      ∀ᶠT:NNReal in atTop,‖X T-Y T‖≤ε∧Integrable (fun a=>Y T a^4) μ∧(∫a,Y T a^4∂μ)≤C:=by
    intro ε hε
    obtain ⟨A,B,hAB⟩:=hApprox ε hε
    let c:=lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ B
    let G:=fun T=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ A T
    let J:=fun T=>lineCylinderIntegralL2 true S ρ hρ hρ1 p hp c T
    let Y:=fun T:NNReal=>(Real.sqrt (T:ℝ))⁻¹•(G T+J T)
    obtain ⟨C,hC,hG⟩:=lineMarkedDynkin_terminalFourth ρ hρ hρ1 S hS p hp hpos L hL hZ A
    obtain ⟨D,hD,hJ⟩:=lineSymCylinder_terminalFourth ρ hρ hρ1 S hS hsym p hp hpos L hL hZ B
    refine ⟨Y,16*(C+D),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (1:NNReal)] with T hT
    have ht:0<T:=lt_of_lt_of_le (by norm_num) hT
    have hr:0<(T:ℝ):=by exact_mod_cast ht
    have hs:0<Real.sqrt (T:ℝ):=Real.sqrt_pos.2 hr
    have h1:‖X T-Y T‖≤ε:=by
      change ‖(Real.sqrt (T:ℝ))⁻¹•χ T-(Real.sqrt (T:ℝ))⁻¹•(G T+J T)‖≤_
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
      have hab:=hAB T ht
      change ‖χ T-(G T+J T)‖≤_ at hab
      exact (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hs.le)).trans (by rw [mul_comm ε,←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul])
    have hj:Integrable (fun a=>J T a^4) μ:=by
      have e:∀ᵐa∂μ,J T a=lineCylinderIntegral true S c T a:=MemLp.coeFn_toLp (lineCylinderIntegral_memLp true S ρ hρ hρ1 p hp c T)
      have hm:=lineCylinderIntegral_memLp true S ρ hρ hρ1 p hp c T
      obtain ⟨K,hK⟩:=c.2.2.1
      have hI:Integrable (fun a=>(lineCylinderIntegral true S c T a)^4) μ:=by
        apply Integrable.of_bound (hm.aestronglyMeasurable.pow 4) ((K*(T:ℝ))^4)
        apply Eventually.of_forall
        intro a
        change |(lineCylinderIntegral true S c T a)^4|≤_
        rw [abs_pow]
        have B:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=K) (f:=fun v=>c.1 (lineObserved true S a v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact hK _)
        rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg (NNReal.coe_nonneg T)] at B
        exact pow_le_pow_left₀ (abs_nonneg _) B 4
      have E:(fun a=>(J T a)^4)=ᵐ[μ](fun a=>(lineCylinderIntegral true S c T a)^4):=e.mono (fun a ha=>by change J T a^4=_;rw [ha])
      exact hI.congr E.symm
    have hJB:(∫a,J T a^4∂μ)≤D*((T:ℝ)^2+(T:ℝ)):=by
      have e:∀ᵐa∂μ,J T a=lineCylinderIntegral true S c T a:=MemLp.coeFn_toLp (lineCylinderIntegral_memLp true S ρ hρ hρ1 p hp c T)
      rw [integral_congr_ae (e.mono (fun a ha=>by change J T a^4=_;rw [ha]))]
      exact hJ T
    obtain ⟨hY,hYB⟩:=fourthLp_sumScale μ (G T) (J T) (hG T).1 hj (Real.sqrt (T:ℝ))⁻¹
    refine ⟨h1,hY,?_⟩
    change (∫a,Y T a^4∂μ)≤_ at hYB
    apply hYB.trans
    have hCB:=add_le_add (hG T).2 hJB
    have ht':1≤(T:ℝ):=by exact_mod_cast hT
    have ht2:(T:ℝ)^2+(T:ℝ)≤2*(T:ℝ)^2:=by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ht')]
    have hSum:(∫a,G T a^4∂μ)+(∫a,J T a^4∂μ)≤(C+D)*(2*(T:ℝ)^2):=
      hCB.trans (by rw [←add_mul];exact mul_le_mul_of_nonneg_left ht2 (add_nonneg hC hD))
    refine (mul_le_mul_of_nonneg_left hSum (by positivity:0≤8*(Real.sqrt (T:ℝ))⁻¹^4)).trans ?_
    rw [inv_pow,show (Real.sqrt (T:ℝ))^4=(T:ℝ)^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt hr.le]]
    field_simp
    ring_nf
    exact le_rfl
  have hh:=H hAp
  apply hh.congr'
  apply Eventually.of_forall
  intro T
  change ‖(Real.sqrt (T:ℝ))⁻¹•χ T‖=‖χ T‖/Real.sqrt (T:ℝ)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),div_eq_mul_inv,mul_comm]
#print axioms lineWeakEndpoint_normLimit
end
end ASEP1D
