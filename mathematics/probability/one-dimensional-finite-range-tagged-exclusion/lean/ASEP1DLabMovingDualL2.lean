import ASEP1DLabPiecewiseDualL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem labMovingDual_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:NNReal→LineCylinderSpace) (hMeas:Measurable (fun q:ℝ×(ℤ→Bool)=>(F q.1.toNNReal).1 q.2))
    (K:ℝ) (hK:0≤K) (hLip:∀s t:NNReal,∀η,|(F s).1 η-(F t).1 η|≤K*|(s:ℝ)-(t:ℝ)|)
    (C:ℝ) (hC:0≤C)
    (hDual:∀t (G:LineCylinderSpace),(inner ℝ (lineCylinderToLp ρ hρ hρ1 (F t)) (lineCylinderToLp ρ hρ hρ1 G))^2≤C^2*labCylinderEnergy S p L ρ hρ hρ1 G)
    (T:NNReal):
    ρ*(∫a,(∫v in (0:ℝ)..(T:ℝ),(F v.toNNReal).1 (actualLabOccupation S a v.toNNReal))^2∂pathLaw S ρ hρ hρ1 p hp)≤16*(T:ℝ)*C^2:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let U0:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>∫v in (0:ℝ)..(T:ℝ),(F v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  have hU:MemLp U0 2 μ:=by
    let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>(F v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
    have hf:Measurable (Function.uncurry f):=by
      have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
      exact hMeas.comp (measurable_snd.prodMk ((actualLabOccupation_jointMeasurable S).comp Hm))
    have hUM:Measurable U0:=by
      unfold U0
      simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
      exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))) hf.stronglyMeasurable).measurable
    obtain ⟨B,hB⟩:=(F 0).2.2.1
    have hB0:0≤B:=(abs_nonneg _).trans (hB default)
    apply MemLp.of_bound hUM.stronglyMeasurable.aestronglyMeasurable ((B+K*(T:ℝ))*(T:ℝ))
    exact Eventually.of_forall fun a=>by
      have hFb:∀v∈Ioc (0:ℝ) (T:ℝ),|f a v|≤B+K*(T:ℝ):=by
        intro v hv
        have hv0:0≤v:=hv.1.le
        have H:=hLip v.toNNReal 0 (actualLabOccupation S a v.toNNReal)
        rw [Real.coe_toNNReal _ hv0,NNReal.coe_zero,sub_zero,abs_of_nonneg hv0] at H
        have h1:|f a v|≤|f a v-(F 0).1 (actualLabOccupation S a v.toNNReal)|+|(F 0).1 (actualLabOccupation S a v.toNNReal)|:=by
          have E:=abs_add_le (f a v-(F 0).1 (actualLabOccupation S a v.toNNReal)) ((F 0).1 (actualLabOccupation S a v.toNNReal))
          rw [sub_add_cancel] at E;exact E
        exact h1.trans (by
          apply (add_le_add H (hB _)).trans
          have HH:=mul_le_mul_of_nonneg_left hv.2 hK
          linarith)
      have HH:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=B+K*(T:ℝ)) (f:=f a) (fun v hv=>by
        rw [uIoc_of_le (NNReal.coe_nonneg T)] at hv
        rw [Real.norm_eq_abs];exact hFb v hv)
      simpa only [sub_zero,abs_of_nonneg (NNReal.coe_nonneg T)] using HH
  have hUI:Integrable (fun a=>U0 a^2) μ:=by simpa only [pow_two] using hU.integrable_mul hU
  have HH(δ:ℝ)(hδ:0<δ):ρ*(∫a,U0 a^2∂μ)≤16*(T:ℝ)*C^2+ρ*2*(δ/2)^2:=by
    have hDen:0<2*((T:ℝ)*K+1):=by positivity
    obtain ⟨n,hn⟩:=(rankMeshWidth_small 0 T (zero_le _) (δ/(2*((T:ℝ)*K+1))) (div_pos hδ hDen)).exists
    let d:=rankMeshWidth 0 T n
    let τ:=rankMeshTime 0 d
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    have h0:τ 0=0:=by simp [τ,rankMeshTime]
    have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
    have hd0:0≤(d:ℝ):=NNReal.coe_nonneg d
    have hd:K*(d:ℝ)*(T:ℝ)≤δ/2:=by
      change (d:ℝ)<δ/(2*((T:ℝ)*K+1)) at hn
      have H:((d:ℝ)* (2*((T:ℝ)*K+1)))<δ:=(lt_div_iff₀ hDen).mp hn
      nlinarith
    let P:=fun i=>F (τ i)
    let U:=fun (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>∫v in (0:ℝ)..(t:ℝ),(F v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
    let W:=labPieceActual S (fun i=>(P i).1) τ (n+1)
    have Hstep:∀t a,W t a=∫v in (0:ℝ)..(t:ℝ),labPieceStepState τ (n+1) (fun i=>(P i).1) v (actualLabOccupation S a v.toNNReal):=by
      have hP:∀i,∃A:ℝ,∀η,|(P i).1 η|≤A:=fun i=>(P i).2.2.1
      choose A hA using hP
      intro t a
      exact labPieceActual_stepIntegral S (fun i=>(P i).1) (fun i=>(P i).2.1) A hA τ hτ (n+1) t a
    have hDiff(t:NNReal)(ht:t≤T)(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):|U t a-W t a|≤δ/2:=by
      let f:=fun v:ℝ=>(F v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
      let g:=fun v:ℝ=>labPieceStepState τ (n+1) (fun i=>(P i).1) v (actualLabOccupation S a v.toNNReal)
      have hMap:Measurable (fun v:ℝ=>((a,v.toNNReal):PathTime S)):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
      have hState:=(actualLabOccupation_jointMeasurable S).comp hMap
      change Measurable (fun v:ℝ=>actualLabOccupation S a v.toNNReal) at hState
      have hfM:Measurable f:=hMeas.comp (measurable_id.prodMk hState)
      have hgM:Measurable g:=(labPieceStepState_measurable τ (n+1) _ (fun i=>(P i).2.1)).comp (measurable_id.prodMk hState)
      obtain ⟨B,hB⟩:=(F 0).2.2.1
      have hB0:0≤B:=(abs_nonneg _).trans (hB default)
      have hFb:∀v∈Ioc (0:ℝ) (t:ℝ),|f v|≤B+K*(T:ℝ):=by
        intro v hv
        have hv0:0≤v:=hv.1.le
        have H:=hLip v.toNNReal 0 (actualLabOccupation S a v.toNNReal)
        rw [Real.coe_toNNReal _ hv0,NNReal.coe_zero,sub_zero,abs_of_nonneg hv0] at H
        have h1:|f v|≤|f v-(F 0).1 (actualLabOccupation S a v.toNNReal)|+|(F 0).1 (actualLabOccupation S a v.toNNReal)|:=by
          have E:=abs_add_le (f v-(F 0).1 (actualLabOccupation S a v.toNNReal)) ((F 0).1 (actualLabOccupation S a v.toNNReal))
          rw [sub_add_cancel] at E;exact E
        exact h1.trans (by
          apply (add_le_add H (hB _)).trans
          have HH:=mul_le_mul_of_nonneg_left (hv.2.trans (NNReal.coe_le_coe.mpr ht)) hK
          linarith)
      have hErr:∀v∈Ioc (0:ℝ) (t:ℝ),|f v-g v|≤K*(d:ℝ):=fun v hv=>
        labMoving_meshError F K hK hLip T n v ⟨hv.1,hv.2.trans (NNReal.coe_le_coe.mpr ht)⟩ _
      have hgb:∀v∈Ioc (0:ℝ) (t:ℝ),|g v|≤(B+K*(T:ℝ))+K*(d:ℝ):=by
        intro v hv
        have H:=abs_sub (f v) (f v-g v)
        rw [show f v-(f v-g v)=g v by ring] at H
        exact H.trans (add_le_add (hFb v hv) (hErr v hv))
      have hfI:IntervalIntegrable f volume 0 (t:ℝ):=by
        rw [intervalIntegrable_iff,uIoc_of_le (NNReal.coe_nonneg t)]
        apply Integrable.of_bound hfM.stronglyMeasurable.aestronglyMeasurable (B+K*(T:ℝ))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [Real.norm_eq_abs];exact hFb v hv
      have hgI:IntervalIntegrable g volume 0 (t:ℝ):=by
        rw [intervalIntegrable_iff,uIoc_of_le (NNReal.coe_nonneg t)]
        apply Integrable.of_bound hgM.stronglyMeasurable.aestronglyMeasurable ((B+K*(T:ℝ))+K*(d:ℝ))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [Real.norm_eq_abs];exact hgb v hv
      rw [Hstep]
      change |(∫v in 0..(t:ℝ),f v)-(∫v in 0..(t:ℝ),g v)|≤_
      rw [←intervalIntegral.integral_sub hfI hgI,←Real.norm_eq_abs]
      have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ)) (C:=K*(d:ℝ)) (f:=fun v=>f v-g v) (fun v hv=>by
        rw [uIoc_of_le (NNReal.coe_nonneg t)] at hv
        rw [Real.norm_eq_abs];exact hErr v hv)
      rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg t)] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (mul_nonneg hK hd0)).trans hd)

    have hW:=labPieceDual_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos L hL hZ P (fun _=>C) (fun _=>hC) (fun i=>hDual (τ i)) τ hτ (n+1)
    rw [hT] at hW
    have hsum:(∑i∈Finset.range (n+1),((τ (i+1):ℝ)-(τ i:ℝ))*C^2)=(T:ℝ)*C^2:=by
      rw [←Finset.sum_mul,Finset.sum_range_sub (fun i=>(τ i:ℝ)) (n+1),h0,hT,NNReal.coe_zero,sub_zero]
    rw [hsum] at hW
    have hWI:Integrable (fun a=>W T a^2) μ:=by
      have H:=labPieceActual_memLp2 S ρ hρ hρ1 p hp τ hτ (n+1) P T
      simpa only [pow_two] using H.integrable_mul H
    have hBound:∀a,U0 a^2≤2*(W T a)^2+2*(δ/2)^2:=by
      intro a
      have hf:|U0 a-W T a|≤δ/2:=hDiff T le_rfl a
      have H2: (U0 a-W T a)^2≤(δ/2)^2:=by
        rw [←sq_abs (U0 a-W T a)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hf
      nlinarith [sq_nonneg (U0 a-2*W T a)]
    have hInt:=integral_mono hUI ((hWI.const_mul 2).add (integrable_const (2*(δ/2)^2))) hBound
    change (∫a,U0 a^2∂μ)≤∫a,2*(W T a)^2+2*(δ/2)^2∂μ at hInt
    rw [integral_add (hWI.const_mul 2) (integrable_const _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at hInt
    have hM:=mul_le_mul_of_nonneg_left hInt hρ.le
    change ρ*(∫a,(W T a)^2∂μ)≤_ at hW
    linarith only [hM,hW]
  have hc:Continuous (fun δ:ℝ=>16*(T:ℝ)*C^2+ρ*2*(δ/2)^2):=by fun_prop
  have hLim:=hc.continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  change Tendsto (fun δ:ℝ=>16*(T:ℝ)*C^2+ρ*2*(δ/2)^2) (𝓝[>] 0) (𝓝 (16*(T:ℝ)*C^2+ρ*2*(0/2)^2)) at hLim
  rw [show 16*(T:ℝ)*C^2+ρ*2*(0/2)^2=16*(T:ℝ)*C^2 by ring] at hLim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim (by filter_upwards [self_mem_nhdsWithin] with d hd;exact HH d hd)
#print axioms labMovingDual_terminalL2
end
end ASEP1D
