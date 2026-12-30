import ASEP1DLabResidualEnergyBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labFuture_anti:Antitone labFuture:=by
  intro s t hst
  unfold labFuture
  apply MeasurableSpace.generateFrom_le
  intro A hA
  obtain ⟨l,hlt,hm,rfl⟩:=hA
  exact MeasurableSpace.measurableSet_generateFrom ⟨l,fun x hx=>hst.trans (hlt x hx),hm,rfl⟩
theorem labForward_countableMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (T:NNReal) (ε:ℝ) (hε:0<ε) (times:ℕ→{t:NNReal//t≤T}):
    (labMixtureLaw S ρ hρ hρ1 p hp) {a|∃n:ℕ,ε < |labForwardResidual S p R L F 0 (times n).1 a|}≤
      ENNReal.ofReal ((T:ℝ)*(∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1)/ε^2):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let M:=fun t:NNReal=>labForwardResidual S p R L F 0 t
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hMp(t:NNReal):@Measurable _ _ (labPast t) _ (M t):=labForwardResidual_past S p R L F hM 0 t (zero_le t)
  have hLp(t:NNReal):MemLp (M t) 2 μ:=MemLp.of_bound ((hMp t).mono (labPast_le t) le_rfl).stronglyMeasurable.aestronglyMeasurable (2*C+J*((t:ℝ)-0)) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labForwardResidual_bound S p hp 0 t (zero_le t) R L hR (by omega) F C hC a)
  have hMar:∀t:{t:NNReal//t≤T},∀B,@MeasurableSet _ (labPast t.1) B→∫a in B,M T a-M t.1 a∂μ=0:=by
    intro t B hB
    have H:=labForwardResidual_weightZero S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC t.1 T t.2 (B.indicator (fun _=>1))
      (measurable_const.indicator hB) 1 (by norm_num) (fun a=>by by_cases ha:a∈B<;>simp [ha])
    let E:=labForwardResidual S p R L F t.1 T
    change (∫a,B.indicator (fun _=>(1:ℝ)) a*E a∂μ)=0 at H
    have he:(fun a=>B.indicator (fun _=>(1:ℝ)) a*E a)=B.indicator E:=by ext a;by_cases ha:a∈B<;>simp [ha]
    rw [he,integral_indicator (labPast_le t.1 B hB)] at H
    have hEq:∀ᵐa∂μ,M T a-M t.1 a=E a:=(labForwardResidual_addAE S hS ρ hρ hρ1 p hp 0 t.1 T (zero_le _) t.2 R L hR (by omega) hZ F hF hM C hC).mono fun a ha=>by change M t.1 a+E a=M T a at ha;linarith
    rw [integral_congr_ae (ae_restrict_of_ae hEq)]
    exact H
  have H:=actualPalmL2CountableTimeMaximal μ (fun t:{t:NNReal//t≤T}=>labPast t.1) (fun t u htu=>labPast_mono htu) (fun t=>labPast_le t.1) (fun t=>M t.1) (M T) (fun t=>hLp t.1) (hLp T) (fun t=>(hMp t.1).stronglyMeasurable) hMar ε hε times
  have hE:=(labResidual_energyBoth S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC 0 T (zero_le T)).1
  simp only [NNReal.coe_zero,sub_zero] at hE
  exact H.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE (sq_nonneg ε)))
theorem labBackward_countableMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (T:NNReal) (ε:ℝ) (hε:0<ε) (times:ℕ→{t:NNReal//t≤T}):
    (labMixtureLaw S ρ hρ hρ1 p hp) {a|∃n:ℕ,ε < |labBackwardResidual S p R L F (times n).1 T a|}≤
      ENNReal.ofReal ((T:ℝ)*(∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1)/ε^2):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let M:=fun t:{t:NNReal//t≤T}=>labBackwardResidual S p R L F t.1 T
  let J:ℝ:=(∑z∈S,reversedLineRate p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hMp(t:{t:NNReal//t≤T}):@Measurable _ _ (labFuture t.1) _ (M t):=labBackwardResidual_future S p R L F hM t.1 T t.2
  have hLp(t:{t:NNReal//t≤T}):MemLp (M t) 2 μ:=MemLp.of_bound ((hMp t).mono (labFuture_le t.1) le_rfl).stronglyMeasurable.aestronglyMeasurable (2*C+J*((T:ℝ)-(t.1:ℝ))) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labBackwardResidual_bound S p hp t.1 T t.2 R L hR (by omega) F C hC a)
  let z:{t:NNReal//t≤T}:=⟨0,zero_le _⟩
  have hMar:∀t:{t:NNReal//t≤T},∀B,@MeasurableSet _ (labFuture t.1) B→∫a in B,M z a-M t a∂μ=0:=by
    intro t B hB
    have H:=labBackwardResidual_eventZero S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC 0 t.1 (zero_le _) B hB
    let E:=labBackwardResidual S p R L F 0 t.1
    change (∫a,B.indicator (fun _=>(1:ℝ)) a*E a∂μ)=0 at H
    have he:(fun a=>B.indicator (fun _=>(1:ℝ)) a*E a)=B.indicator E:=by ext a;by_cases ha:a∈B<;>simp [ha]
    rw [he,integral_indicator (labFuture_le t.1 B hB)] at H
    have hEq:∀ᵐa∂μ,M z a-M t a=E a:=(labBackwardResidual_addAE S hS ρ hρ hρ1 p hp 0 t.1 T (zero_le _) t.2 R L hR (by omega) hZ F hF hM C hC).mono fun a ha=>by change E a+M t a=M z a at ha;linarith
    rw [integral_congr_ae (ae_restrict_of_ae hEq)]
    exact H
  let I:=OrderDual {t:NNReal//t≤T}
  let ms:=fun t:I=>labFuture (OrderDual.ofDual t).1
  have hmono:Monotone ms:=fun t u htu=>labFuture_anti (show (OrderDual.ofDual u).1≤(OrderDual.ofDual t).1 from htu)
  have H:=actualPalmL2CountableTimeMaximal (ι:=I) μ ms hmono (fun t=>labFuture_le (OrderDual.ofDual t).1) (fun t=>M (OrderDual.ofDual t)) (M z) (fun t=>hLp (OrderDual.ofDual t)) (hLp z) (fun t=>(hMp (OrderDual.ofDual t)).stronglyMeasurable) (fun t=>hMar (OrderDual.ofDual t)) ε hε (fun n=>OrderDual.toDual (times n))
  have hE:=(labResidual_energyBoth S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC 0 T (zero_le T)).2
  simp only [NNReal.coe_zero,sub_zero] at hE
  exact H.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE (sq_nonneg ε)))
#print axioms labFuture_anti
#print axioms labForward_countableMaximal
#print axioms labBackward_countableMaximal
end
end ASEP1D
