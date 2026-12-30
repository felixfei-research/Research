import ASEP1DLabPiecewiseActual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labPieceSymmetric_measurable (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i))
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal):
    Measurable (labPieceSymmetricIntegral S p R L F τ n t):=by
  let c:=fun i=>labTimeClip (τ i) (τ (i+1)) t
  have hc(i:ℕ):τ i≤c i:=(labTimeClip_bounds _ _ (hτ (Nat.le_succ i)) _).1
  unfold labPieceSymmetricIntegral
  apply Measurable.div_const
  apply Finset.measurable_sum _
  intro i hi
  exact ((labTrajectoryIntegral_past (τ i) (c i) (hc i) _ (labEnvGenerator_measurable S p (R i) L (F i) (hF i))).mono (labPast_le _) le_rfl).add
    ((labTrajectoryIntegral_past (τ i) (c i) (hc i) _ (labEnvGenerator_measurable S (reversedLineRate p) (R i) L (F i) (hF i))).mono (labPast_le _) le_rfl)
theorem labPieceSymmetric_physicalMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labPieceActual S (fun i=>labEnvGenerator S (lineSymRate p) (R i) L (F i)) τ n t a|}≤
      ENNReal.ofReal (12*labPieceEnergy S ρ hρ hρ1 p R L F τ n/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=labMixtureLaw S ρ hρ hρ1 p hp
  let G:=fun i=>labEnvGenerator S (lineSymRate p) (R i) L (F i)
  let J:=fun i=>((∑z∈S,lineSymRate p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))
  have hG(i:ℕ):Measurable (G i):=labEnvGenerator_measurable S (lineSymRate p) _ L _ (hM i)
  have hJ(i:ℕ):∀η,|G i η|≤J i:=labEnvGenerator_bound S (lineSymRate p) (lineSymRate_nonneg p hp) _ L (hR i) (by omega) _ _ (hC i)
  let U:=labPieceActual S G τ n
  let A:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show A.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  let B:={a:LabTrajectory|∃j:ℕ,ε < |labPieceSymmetricIntegral S p R L F τ n (times j).1 a|}
  have hB:MeasurableSet B:=by
    have he:{a:LabTrajectory|∃j:ℕ,ε < |labPieceSymmetricIntegral S p R L F τ n (times j).1 a|}=⋃j:ℕ,{a:LabTrajectory|ε < |labPieceSymmetricIntegral S p R L F τ n (times j).1 a|}:=by ext a;simp
    unfold B
    rw [he]
    exact MeasurableSet.iUnion fun j=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (labPieceSymmetric_measurable S p R L F hM τ hτ n (times j).1))
  have hAE:∀ᵐa∂μ,∀j:ℕ,labPieceSymmetricIntegral S p R L F τ n (times j).1 (labTrajectory S a)=U (times j).1 a:=by
    rw [ae_all_iff]
    intro j
    exact labPieceActual_symTransferAE S hS ρ hρ hρ1 p hp R hR L (by omega) hZ F hF hM C hC τ hτ n (times j).1
  have hInc:∀ᵐa∂μ,(∃t:NNReal,t≤T∧ε < |U t a|)→labTrajectory S a∈B:=by
    filter_upwards [hAE] with a ha H
    have hC':Continuous (fun t:ℝ=>U t.toNNReal a):=labPieceActual_continuous S G hG J hJ τ n a
    have hR':∀r:ℝ,0≤r→Tendsto (fun v:ℝ=>U v.toNNReal a) (𝓝[≥] r) (𝓝 (U r.toNNReal a)):=fun r hr=>(hC'.continuousAt (x:=r)).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht,ht'⟩:=(actualPalmDenseMaximalTimesHit U a T ε hR').mp H
    rw [he] at ht
    obtain ⟨j,rfl⟩:=ht
    exact ⟨j,by rw [ha j];exact ht'⟩
  have hμ:μ {a|∃t:NNReal,t≤T∧ε < |U t a|}≤μ (labTrajectory S ⁻¹' B):=measure_mono_ae hInc
  have hDom:ENNReal.ofReal ρ*μ (labTrajectory S ⁻¹' B)≤ν B:=by
    have H:=particleLabLaw_dominated S ρ hρ hρ1 p hp B
    rw [Measure.smul_apply,Measure.map_apply (labTrajectory_measurable S) hB,smul_eq_mul] at H
    exact H
  exact ((mul_le_mul_left' hμ _).trans hDom).trans (labPieceSymmetric_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n ε hε (fun j=>(times j).1))
#print axioms labPieceSymmetric_measurable
#print axioms labPieceSymmetric_physicalMaximal
end
end ASEP1D
