import ASEP1DLabMovingApprox
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem labMovingDual_physicalMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:NNReal→LineCylinderSpace) (hMeas:Measurable (fun q:ℝ×(ℤ→Bool)=>(F q.1.toNNReal).1 q.2))
    (K:ℝ) (hK:0≤K) (hLip:∀s t:NNReal,∀η,|(F s).1 η-(F t).1 η|≤K*|(s:ℝ)-(t:ℝ)|)
    (C:ℝ) (hC:0≤C)
    (hDual:∀t (G:LineCylinderSpace),(inner ℝ (lineCylinderToLp ρ hρ hρ1 (F t)) (lineCylinderToLp ρ hρ hρ1 G))^2≤C^2*labCylinderEnergy S p L ρ hρ hρ1 G)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |∫v in (0:ℝ)..(t:ℝ),(F v.toNNReal).1 (actualLabOccupation S a v.toNNReal)|}≤
      ENNReal.ofReal (768*(T:ℝ)*C^2/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hDen:0<2*((T:ℝ)*K+1):=by positivity
  obtain ⟨n,hn⟩:=(rankMeshWidth_small 0 T (zero_le _) (ε/(2*((T:ℝ)*K+1))) (div_pos hε hDen)).exists
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have hd0:0≤(d:ℝ):=NNReal.coe_nonneg d
  have hd:K*(d:ℝ)*(T:ℝ)≤ε/2:=by
    change (d:ℝ)<ε/(2*((T:ℝ)*K+1)) at hn
    have H:((d:ℝ)* (2*((T:ℝ)*K+1)))<ε:=(lt_div_iff₀ hDen).mp hn
    nlinarith
  let P:=fun i=>F (τ i)
  let U:=fun (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>∫v in (0:ℝ)..(t:ℝ),(F v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  let W:=labPieceActual S (fun i=>(P i).1) τ (n+1)
  have Hstep:∀t a,W t a=∫v in (0:ℝ)..(t:ℝ),labPieceStepState τ (n+1) (fun i=>(P i).1) v (actualLabOccupation S a v.toNNReal):=by
    have hP:∀i,∃A:ℝ,∀η,|(P i).1 η|≤A:=fun i=>(P i).2.2.1
    choose A hA using hP
    intro t a
    exact labPieceActual_stepIntegral S (fun i=>(P i).1) (fun i=>(P i).2.1) A hA τ hτ (n+1) t a
  have hDiff(t:NNReal)(ht:t≤T)(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):|U t a-W t a|≤ε/2:=by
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
  have hInc:{a|∃t:NNReal,t≤T∧ε < |U t a|}⊆{a|∃t:NNReal,t≤T∧ε/2 < |W t a|}:=by
    intro a h
    obtain ⟨t,ht,ha⟩:=h
    refine ⟨t,ht,?_⟩
    have H:=abs_add_le (U t a-W t a) (W t a)
    rw [sub_add_cancel] at H
    linarith [hDiff t ht a]
  have H:=labPieceDual_physicalMaximal S hS hSym ρ hρ hρ1 p hp hpos L hL hZ P (fun _=>C) (fun _=>hC) (fun i=>hDual (τ i)) τ hτ (n+1) T (ε/2) (by positivity)
  have hsum:(∑i∈Finset.range (n+1),((τ (i+1):ℝ)-(τ i:ℝ))*C^2)=(T:ℝ)*C^2:=by
    rw [←Finset.sum_mul,Finset.sum_range_sub (fun i=>(τ i:ℝ)) (n+1),h0,hT,NNReal.coe_zero,sub_zero]
  rw [hsum] at H
  apply (mul_le_mul_left' (measure_mono hInc) _).trans
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl
#print axioms labMovingDual_physicalMaximal
end
end ASEP1D
