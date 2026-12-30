import ASEP1DLabPiecewiseSymmetric
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
def labPieceActual (S:Finset ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (τ:ℕ→NNReal) (n:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range n,∫v in (τ i:ℝ)..(labTimeClip (τ i) (τ (i+1)) t:ℝ),F i (actualLabOccupation S a v.toNNReal)
theorem labActualInterval_integrable (S:Finset ℤ) (D:(ℤ→Bool)→ℝ) (hD:Measurable D) (J:ℝ) (hJ:∀η,|D η|≤J)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):
    IntervalIntegrable (fun v:ℝ=>D (actualLabOccupation S a v.toNNReal)) volume (s:ℝ) (t:ℝ):=by
  let G:=fun v:NNReal=>D (actualLabOccupation S a v)
  have hMap:Measurable (fun v:NNReal=>((a,v):PathTime S)):=measurable_const.prodMk measurable_id
  have hState:= (actualLabOccupation_jointMeasurable S).comp hMap
  change Measurable (fun v:NNReal=>actualLabOccupation S a v) at hState
  have hG:Measurable G:=hD.comp hState
  exact boundedTime_intervalIntegrable G hG J (fun v=>hJ (actualLabOccupation S a v)) s t
theorem labPieceActual_continuous (S:Finset ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    Continuous (fun t:ℝ=>labPieceActual S F τ n t.toNNReal a):=by
  unfold labPieceActual
  apply continuous_finset_sum
  intro i hi
  let g:=fun t:ℝ=>∫v in (0:ℝ)..((t.toNNReal:NNReal):ℝ),F i (actualLabOccupation S a v.toNNReal)
  have hg:Continuous g:=labEnvIntegral_continuous S (F i) (hF i) (C i) (hC i) a
  let c:=fun t:ℝ=>((labTimeClip (τ i) (τ (i+1)) t.toNNReal:NNReal):ℝ)
  have hc:Continuous c:=by unfold c labTimeClip;fun_prop
  have he:(fun t:ℝ=>∫v in (τ i:ℝ)..(labTimeClip (τ i) (τ (i+1)) t.toNNReal:ℝ),F i (actualLabOccupation S a v.toNNReal))=(fun t=>g (c t)-g (τ i:ℝ)):=by
    funext t
    unfold g c
    simp only [Real.toNNReal_coe]
    have H:=intervalIntegral.integral_add_adjacent_intervals (labActualInterval_integrable S (F i) (hF i) (C i) (hC i) a 0 (τ i)) (labActualInterval_integrable S (F i) (hF i) (C i) (hC i) a (τ i) (labTimeClip (τ i) (τ (i+1)) t.toNNReal))
    simp only [NNReal.coe_zero] at H
    linarith
  rw [he]
  exact (hg.comp hc).sub continuous_const
theorem labPieceActual_add (S:Finset ℤ) (F G:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i)) (hG:∀i,Measurable (G i)) (C D:ℕ→ℝ) (hC:∀i η,|F i η|≤C i) (hD:∀i η,|G i η|≤D i)
    (τ:ℕ→NNReal) (n:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    labPieceActual S (fun i η=>F i η+G i η) τ n t a=labPieceActual S F τ n t a+labPieceActual S G τ n t a:=by
  unfold labPieceActual
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact intervalIntegral.integral_add (labActualInterval_integrable S (F i) (hF i) (C i) (hC i) a _ _) (labActualInterval_integrable S (G i) (hG i) (D i) (hD i) a _ _)
theorem labPieceActual_symTransferAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      labPieceSymmetricIntegral S p R L F τ n t (labTrajectory S a)=labPieceActual S (fun i=>labEnvGenerator S (lineSymRate p) (R i) L (F i)) τ n t a:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let c:=fun i=>labTimeClip (τ i) (τ (i+1)) t
  have hc(i:ℕ):τ i≤c i:= (labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _).1
  let D:=fun i=>labEnvGenerator S p (R i) L (F i)
  let E:=fun i=>labEnvGenerator S (reversedLineRate p) (R i) L (F i)
  let J:=fun i=>((∑z∈S,p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))
  let K:=fun i=>((∑z∈S,reversedLineRate p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))
  have hDM(i:ℕ):Measurable (D i):=labEnvGenerator_measurable S p _ L _ (hM i)
  have hEM(i:ℕ):Measurable (E i):=labEnvGenerator_measurable S (reversedLineRate p) _ L _ (hM i)
  have hJ(i:ℕ):∀η,|D i η|≤J i:=labEnvGenerator_bound S p hp _ L (hR i) hL _ _ (hC i)
  have hK(i:ℕ):∀η,|E i η|≤K i:=labEnvGenerator_bound S (reversedLineRate p) (fun z=>hp (-z)) _ L (hR i) hL _ _ (hC i)
  have H1:∀ᵐa∂μ,∀i:ℕ,labTrajectoryIntegral (τ i) (c i) (D i) (labTrajectory S a)=∫v in (τ i:ℝ)..(c i:ℝ),D i (actualLabOccupation S a v.toNNReal):=by
    rw [ae_all_iff];intro i
    exact labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp (τ i) (c i) (hc i) (R i+2*L) (D i) (labEnvGenerator_support S p _ L hL hZ _ (hF i)) (hDM i) (J i) (hJ i)
  have H2:∀ᵐa∂μ,∀i:ℕ,labTrajectoryIntegral (τ i) (c i) (E i) (labTrajectory S a)=∫v in (τ i:ℝ)..(c i:ℝ),E i (actualLabOccupation S a v.toNNReal):=by
    rw [ae_all_iff];intro i
    exact labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp (τ i) (c i) (hc i) (R i+2*L) (E i) (labEnvGenerator_support S (reversedLineRate p) _ L hL hZ _ (hF i)) (hEM i) (K i) (hK i)
  filter_upwards [H1,H2] with a ha hb
  unfold labPieceSymmetricIntegral labPieceActual
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  change (labTrajectoryIntegral (τ i) (c i) (D i) (labTrajectory S a)+labTrajectoryIntegral (τ i) (c i) (E i) (labTrajectory S a))/2=_
  rw [ha i,hb i]
  simp_rw [labEnvGenerator_symRate]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (labActualInterval_integrable S (D i) (hDM i) (J i) (hJ i) a _ _) (labActualInterval_integrable S (E i) (hEM i) (K i) (hK i) a _ _)]
#print axioms labActualInterval_integrable
#print axioms labPieceActual_continuous
#print axioms labPieceActual_add
#print axioms labPieceActual_symTransferAE
end
end ASEP1D
