import ASEP1DMeshStopGeneratorBound
import ASEP1DAnchorReadyShortHold
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def ambientMeshStopTime (S:Finset ℤ) (G:Set (ℤ→Bool)) (T:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):NNReal:=
  meshStopTime (fun a t=>actualAmbientOrderEnvAdapted S t a) (fun η=>η∈G) T n a
theorem ambientMeshStopTime_measurable (S:Finset ℤ) (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n:ℕ):
    Measurable (ambientMeshStopTime S G T n):=by
  unfold ambientMeshStopTime meshStopTime
  apply (measurable_of_countable (rankMeshTime 0 (rankMeshWidth 0 T n))).comp
  apply gridStop_measurable
  intro i hi
  exact ((actualAmbientOrderEnvAdapted_measurable S _).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl) hG
theorem ambientMeshStopTime_le (S:Finset ℤ) (G:Set (ℤ→Bool)) (T:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    ambientMeshStopTime S G T n a≤T:=meshStopTime_le _ _ _ _ _
theorem ambientState_realTimeMeasurable (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    Measurable (fun v:ℝ=>actualAmbientOrderEnvAdapted S v.toNNReal a):=by
  have hm:Measurable (fun v:ℝ=>((a,v.toNNReal):PathTime S)):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
  have H:Measurable (fun q:PathTime S=>actualAmbientOrderEnvAdapted S q.2 q.1):=actualAmbientOrderEnvAdapted_jointMeasurable S
  change Measurable ((fun q:PathTime S=>actualAmbientOrderEnvAdapted S q.2 q.1) ∘ (fun v:ℝ=>((a,v.toNNReal):PathTime S)))
  exact H.comp hm
theorem ambientMeshStop_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n:ℕ)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B):
    (∫a in B,F (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S G T n a) a)-F (actualAmbientOrderEnvAdapted S 0 a) ∂pathLaw S ρ hρ hρ1 p hp)=
      ∫a in B,(∫v in 0..(ambientMeshStopTime S G T n a:ℝ),orderEnvGenerator S p R L F (actualAmbientOrderEnvAdapted S v.toNNReal a)) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  let good:=fun i a=>actualAmbientOrderEnvAdapted S (τ i) a∈G
  let J:=orderEnvGenerator S p R L F
  let g:=fun i a=>∫v in (τ i:ℝ)..(τ (i+1):ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal a)
  let M:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hJ(i:ℕ):Integrable (g i) μ:=by
    apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (fun a v=>J (actualAmbientOrderEnvAdapted S v a)) ((orderEnvGenerator_measurable S p R L F hM).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)) (τ i) (τ (i+1)) (hτ (Nat.le_succ i))).stronglyMeasurable.aestronglyMeasurable (M*|((τ (i+1):NNReal):ℝ)-(τ i:ℝ)|)
    exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by simpa [Real.norm_eq_abs,M,J] using orderEnvGenerator_bound S p hp R L hR hL F C hC _)
  have hGood:∀i≤n+1,MeasurableSet {a|good i a}:=fun i hi=>((actualAmbientOrderEnvAdapted_measurable S _).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl) hG
  have H:=ambientCylinder_gridStop_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC τ hτ (n+1) G hG B (h0.symm ▸ hB)
  dsimp only at H
  change (∫a in B,F (actualAmbientOrderEnvAdapted S (τ (gridStop good (n+1) a)) a)-F (actualAmbientOrderEnvAdapted S (τ 0) a) ∂μ)=∑i∈Finset.range (n+1),∫a in B∩{a|gridAlive good i a},g i a ∂μ at H
  rw [h0,←gridStopPrefix_expectation μ good g (n+1) B hGood (fun i hi=>hJ i)] at H
  have he:∀a,∑i∈Finset.range (gridStop good (n+1) a),g i a=
      ∫v in 0..(ambientMeshStopTime S G T n a:ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal a):=by
    intro a
    have hg:Measurable (fun v:ℝ=>J (actualAmbientOrderEnvAdapted S v.toNNReal a)):=(orderEnvGenerator_measurable S p R L F hM).comp (ambientState_realTimeMeasurable S a)
    have hI:∀i,IntervalIntegrable (fun v:ℝ=>J (actualAmbientOrderEnvAdapted S v.toNNReal a)) volume (τ i:ℝ) (τ (i+1):ℝ):=by
      intro i
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ i)))]
      apply Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable M
      exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact orderEnvGenerator_bound S p hp R L hR hL F C hC _
    have H:=gridStopPrefix_integral (fun v:ℝ=>J (actualAmbientOrderEnvAdapted S v.toNNReal a)) (fun i=>(τ i:ℝ)) (fun i j hij=>NNReal.coe_le_coe.mpr (hτ hij)) hI (gridStop good (n+1) a)
    change _=∫v in (τ 0:ℝ)..(ambientMeshStopTime S G T n a:ℝ),_ at H
    rw [h0,NNReal.coe_zero] at H
    exact H
  simp_rw [he] at H
  exact H
#print axioms ambientMeshStopTime_measurable
#print axioms ambientMeshStopTime_le
#print axioms ambientMeshStop_Dynkin
end
end ASEP1D
