import ASEP1DActualRankTerminalUI
import ASEP1DActualPhysicalJointCharacteristic
import ASEP1DTerminalHeightComponentsL2
import ASEP1DGenericAsymptoticUIStructure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalTerminal_UI_and_proxyL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let v:=taggedVelocity S ρ p
    let a:=v-heightCharacteristic S ρ p
    let X:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*actualPhysicalCentered S ρ p ω t
    let Y:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*actualRankInitialProxy S ρ a ω t
    (∀t,MemLp (X t) 2 μ)∧asymptoticSquareUI μ atTop X∧
    Tendsto (fun t:NNReal=>∫ω,(X t ω-Y t ω)^2∂μ) atTop (𝓝 0):=by
  intro μ v a X Y
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let R:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*(actualOrderRank S ω t:ℝ)
  let I:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)
  let D:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*heightOffCharacteristicDifference S p ρ v ω t
  let A:=fun t:NNReal=>fun ω=>(Real.sqrt (t:ℝ))⁻¹*heightTerminalEnvelope ρ ⌊v*t⌋ (actualLabOccupation S ω t)
  let U:=fun t:NNReal=>fun _ :ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>(Real.sqrt (t:ℝ))⁻¹
  let Z:=fun t:NNReal=>fun ω=>|R t ω|+|I t ω|+|D t ω|+|A t ω|+|U t ω|
  have hR(t:NNReal):MemLp (R t) 2 μ:=(actualRank_memLp S hS ρ hρ hρ1 p hp hpos t).const_mul _
  have hI4(t:NNReal):MemLp (I t) 4 μ:=(actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).1.const_mul _
  have hI(t:NNReal):MemLp (I t) 2 μ:=(hI4 t).mono_exponent (by norm_num)
  have hD(t:NNReal):MemLp (D t) 2 μ:=(heightOffCharacteristic_memLp S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos v t).const_mul _
  have hA(t:NNReal):MemLp (A t) 2 μ:=(heightTerminalEnvelope_memLp S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos t ⌊v*t⌋).1.const_mul _
  have hU(t:NNReal):MemLp (U t) 2 μ:=memLp_const _
  have hZL(t:NNReal):MemLp (Z t) 2 μ:=((((hR t).abs.add (hI t).abs).add (hD t).abs).add (hA t).abs).add (hU t).abs
  have hRI:=actualRank_terminalUI ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  have hII:asymptoticSquareUI μ atTop I:=by
    apply asymptoticSquareUI_of_approx μ atTop I hI
    intro ε he
    refine ⟨I,3*(|a|+1)^2,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (1:NNReal)] with t ht
    refine ⟨hI t,by simp [he.le],asepGenericL4Fourth _ (hI4 t),?_⟩
    have ht1:(1:ℝ)≤t:=NNReal.coe_le_coe.mpr ht
    have ht0:(0:ℝ)<t:=by linarith
    unfold I
    simp_rw [mul_pow]
    rw [integral_const_mul,inv_pow,show (Real.sqrt (t:ℝ))^4=(t:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt ht0.le]]
    have H:=(actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).2
    have H1:=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (sq_nonneg (t:ℝ)))
    have H2:|a| *(t:ℝ)+1≤(|a|+1)*(t:ℝ):=by nlinarith
    have H3:=pow_le_pow_left₀ (show 0≤|a| *(t:ℝ)+1 by positivity) H2 2
    apply H1.trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H3 (by norm_num:0≤(3:ℝ))) (inv_nonneg.mpr (sq_nonneg (t:ℝ)))).trans_eq
    rw [mul_pow];field_simp
  have hD0:Tendsto (fun t:NNReal=>∫ω,(D t ω)^2∂μ) atTop (𝓝 0):=by
    have H:=heightOffCharacteristic_L2Limit S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos hgen L hL hZ v
    apply H.congr
    intro t
    unfold D
    simp_rw [mul_pow]
    rw [integral_const_mul,inv_pow,Real.sq_sqrt (NNReal.coe_nonneg _),div_eq_mul_inv,mul_comm]
  have htInv:Tendsto (fun t:NNReal=>(t:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hA0:Tendsto (fun t:NNReal=>∫ω,(A t ω)^2∂μ) atTop (𝓝 0):=by
    have H:Tendsto (fun t:NNReal=>(t:ℝ)⁻¹*heightTerminalEnvelopeMomentBound ρ) atTop (𝓝 0):=by simpa using htInv.mul_const (heightTerminalEnvelopeMomentBound ρ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · exact Eventually.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _
    · exact Eventually.of_forall fun t=>by
        unfold A
        simp_rw [mul_pow]
        rw [integral_const_mul,inv_pow,Real.sq_sqrt (NNReal.coe_nonneg _)]
        exact mul_le_mul_of_nonneg_left (heightTerminalEnvelope_memLp S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos t ⌊v*t⌋).2 (inv_nonneg.mpr (NNReal.coe_nonneg _))
  have hU0:Tendsto (fun t:NNReal=>∫ω,(U t ω)^2∂μ) atTop (𝓝 0):=by
    apply htInv.congr
    intro t
    unfold U
    rw [integral_const,inv_pow,Real.sq_sqrt (NNReal.coe_nonneg _)]
    simp
  have hDI:=asymptoticSquareUI_of_L2zero μ atTop D hD hD0
  have hAI:=asymptoticSquareUI_of_L2zero μ atTop A hA hA0
  have hUI:=asymptoticSquareUI_of_L2zero μ atTop U hU hU0
  have hZI:asymptoticSquareUI μ atTop Z:=
    asymptoticSquareUI_add μ atTop _ _ (fun t=>(((hR t).abs.add (hI t).abs).add (hD t).abs).add (hA t).abs) (fun t=>(hU t).abs)
      (asymptoticSquareUI_add μ atTop _ _ (fun t=>((hR t).abs.add (hI t).abs).add (hD t).abs) (fun t=>(hA t).abs)
        (asymptoticSquareUI_add μ atTop _ _ (fun t=>(hR t).abs.add (hI t).abs) (fun t=>(hD t).abs)
          (asymptoticSquareUI_add μ atTop _ _ (fun t=>(hR t).abs) (fun t=>(hI t).abs) (asymptoticSquareUI_abs μ atTop _ hRI) (asymptoticSquareUI_abs μ atTop _ hII))
          (asymptoticSquareUI_abs μ atTop _ hDI)) (asymptoticSquareUI_abs μ atTop _ hAI)) (asymptoticSquareUI_abs μ atTop _ hUI)
  have hDom(t:NNReal):∀ᵐω∂μ,|X t ω|≤2*Z t ω:=by
    filter_upwards [physicalTerminalEnvelope_AE S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos t,actualInitialRayHeight_AE S hS ρ hρ hρ1 p hp a] with ω hP hI
    have hs:=abs_sub_le (actualCenteredHeight S ρ p ω ⌊v*t⌋ t) (actualCenteredHeight S ρ p ω ⌊a*t⌋ 0) (initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t))
    have hD':|actualCenteredHeight S ρ p ω ⌊v*t⌋ t|≤|heightOffCharacteristicDifference S p ρ v ω t|+|initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)|+1:=by
      have H:=abs_sub_le (actualCenteredHeight S ρ p ω ⌊v*t⌋ t) (actualCenteredHeight S ρ p ω ⌊a*t⌋ 0) 0
      have H2:=abs_sub_le (actualCenteredHeight S ρ p ω ⌊a*t⌋ 0) (initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)) 0
      simp only [sub_zero] at H H2
      change |actualCenteredHeight S ρ p ω ⌊v*t⌋ t|≤|actualCenteredHeight S ρ p ω ⌊v*t⌋ t-actualCenteredHeight S ρ p ω ⌊a*t⌋ 0|+|initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)|+1
      linarith [hI t]
    have hP':|actualPhysicalCentered S ρ p ω t|≤2*(|(actualOrderRank S ω t:ℝ)|+|initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)|+|heightOffCharacteristicDifference S p ρ v ω t|+heightTerminalEnvelope ρ ⌊v*t⌋ (actualLabOccupation S ω t)+1):=by
      change |actualPhysicalCentered S ρ p ω t|≤(4/3)*(|(actualOrderRank S ω t:ℝ)|+|actualCenteredHeight S ρ p ω ⌊v*t⌋ t|+heightTerminalEnvelope ρ ⌊v*t⌋ (actualLabOccupation S ω t)+ρ/4) at hP
      have hA0:=Real.sqrt_nonneg (heightTerminalEnvelopeSq ρ ⌊v*t⌋ (actualLabOccupation S ω t)).toReal
      unfold heightTerminalEnvelope at *
      linarith [abs_nonneg (actualOrderRank S ω t:ℝ),abs_nonneg (initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)),abs_nonneg (heightOffCharacteristicDifference S p ρ v ω t)]
    unfold X Z R I D A U
    simp_rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (t:ℝ)))]
    rw [abs_of_nonneg (show 0≤heightTerminalEnvelope ρ ⌊v*t⌋ (actualLabOccupation S ω t) from Real.sqrt_nonneg _)]
    have H:=mul_le_mul_of_nonneg_left hP' (inv_nonneg.mpr (Real.sqrt_nonneg (t:ℝ)))
    convert H using 1 <;> ring
  have hX(t:NNReal):MemLp (X t) 2 μ:=by
    apply ((hZL t).const_mul 2).mono' ((measurable_const.mul (actualPhysicalCentered_measurable S ρ p t)).aestronglyMeasurable)
    simpa only [Real.norm_eq_abs] using hDom t
  have hXI:=asymptoticSquareUI_dom μ atTop X Z hX hZL hZI 2 (by norm_num) (Eventually.of_forall fun t=>(hDom t).mono fun ω h=>h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
  refine ⟨hX,hXI,?_⟩
  have hY(t:NNReal):MemLp (Y t) 2 μ:=by simpa [Y,R,I,actualRankInitialProxy,mul_add,Pi.add_apply] using (hR t).add (hI t)
  let hErr:=fun t:NNReal=>fun ω=>X t ω-Y t ω
  have hErrM(t:NNReal):MemLp (hErr t) 2 μ:=by change MemLp (X t-Y t) 2 μ;exact (hX t).sub (hY t)
  have hErrDom(t:NNReal):∀ᵐω∂μ,|hErr t ω|≤3*|Z t ω|:=by
    filter_upwards [hDom t] with ω h
    have H:=abs_sub_le (X t ω) 0 (Y t ω)
    simp only [sub_zero,zero_sub,abs_neg] at H
    have H1:|Y t ω|≤|R t ω|+|I t ω|:=by
      simpa [Y,R,I,actualRankInitialProxy,mul_add] using abs_add_le (R t ω) (I t ω)
    have H2:|Y t ω|≤Z t ω:=by unfold Z;linarith [abs_nonneg (D t ω),abs_nonneg (A t ω),abs_nonneg (U t ω)]
    change |X t ω-Y t ω|≤3*|Z t ω|
    have H3:|X t ω-Y t ω|≤3*Z t ω:=by linarith
    exact H3.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hErrUI:=asymptoticSquareUI_dom μ atTop hErr Z hErrM hZL hZI 3 (by norm_num) (Eventually.of_forall hErrDom)
  change Tendsto (fun t:NNReal=>∫ω,hErr t ω^2∂μ) atTop (𝓝 0)
  apply asymptoticSquareUI_L2zero_of_prob μ atTop hErr hErrM hErrUI
  intro ε he
  have H:=actualPhysicalProxy_limit ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm ε he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall fun _=>bot_le
  · filter_upwards [eventually_gt_atTop (0:NNReal)] with t ht
    have ht0:(0:ℝ)<t:=by exact_mod_cast ht
    apply measure_mono
    intro ω h
    refine ⟨t,le_rfl,?_⟩
    change ε< |X t ω-Y t ω| at h
    unfold X Y at h
    rw [←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),←div_eq_inv_mul] at h
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr ht0)).mp h
#print axioms physicalTerminal_UI_and_proxyL2
end
end ASEP1D
