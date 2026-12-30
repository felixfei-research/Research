import ASEP1DLabHilbertMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 600000
theorem labPairOperator_Dynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (h:LineL2 ρ hρ hρ1) (hh:h∈(lineCylinderL2Core ρ hρ hρ1).topologicalClosure) (F:LineCylinderSpace) (t:NNReal):
    inner ℝ h (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))-inner ℝ h (lineCylinderToLp ρ hρ hρ1 F)=
      ∫v in 0..(t:ℝ),inner ℝ h (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos v.toNNReal
        (lineCylinderToLp ρ hρ hρ1 (labGeneratorLinear S p hp L hL hZ F))):=by
  obtain ⟨G,hG,hB⟩:=lineCylinderCore_seqApproxBound ρ hρ hρ1 h hh
  let P:=labPairOperator S hS hSym ρ hρ hρ1 p hp hpos
  let J:=lineCylinderToLp ρ hρ hρ1
  let A:=labGeneratorLinear S p hp L hL hZ F
  let f:=fun n (v:ℝ)=>inner ℝ (J (G n)) (P v.toNNReal (J A))
  let g:=fun (v:ℝ)=>inner ℝ h (P v.toNNReal (J A))
  obtain ⟨_,⟨C,hC⟩,_⟩:=A.2
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  let ν:=volume.restrict (Ioc (0:ℝ) (t:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have hconv(v:ℝ):Tendsto (fun n=>f n v) atTop (𝓝 (g v)):=by
    exact realInner_tendstoLeft atTop (fun n=>J (G n)) h (P v.toNNReal (J A)) hG
  have hfM(n:ℕ):AEStronglyMeasurable (f n) ν:=((labHilbertMoment_measurableCylinder S hS hSym ρ hρ hρ1 p hp hpos (G n) A).comp (show Measurable Real.toNNReal by fun_prop)).stronglyMeasurable.aestronglyMeasurable
  have hb(n:ℕ):∀ᵐv∂ν,‖f n v‖≤(‖h‖+1)*C:=Eventually.of_forall fun v=>by
    rw [Real.norm_eq_abs]
    exact (labHilbertMoment_bound S hS hSym ρ hρ hρ1 p hp hpos (J (G n)) A C hC v.toNNReal).trans (mul_le_mul_of_nonneg_right (hB n) hC0)
  have hLim:=tendsto_integral_of_dominated_convergence (μ:=ν) (fun _=>(‖h‖+1)*C) hfM (integrable_const _) hb (Eventually.of_forall hconv)
  have H(n:ℕ):inner ℝ (J (G n)) (P t (J F))-inner ℝ (J (G n)) (J F)=∫v,f n v∂ν:=by
    have H:=labPairOperator_DynkinCylinder S hS hSym ρ hρ hρ1 p hp hpos L hL hZ (G n) F t
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)] at H
    exact H
  have hL1:Tendsto (fun n=>inner ℝ (J (G n)) (P t (J F))) atTop (𝓝 (inner ℝ h (P t (J F)))):=realInner_tendstoLeft atTop (fun n=>J (G n)) h (P t (J F)) hG
  have hL2:Tendsto (fun n=>inner ℝ (J (G n)) (J F)) atTop (𝓝 (inner ℝ h (J F))):=realInner_tendstoLeft atTop (fun n=>J (G n)) h (J F) hG
  have hEq:=tendsto_nhds_unique ((hL1.sub hL2).congr' (Eventually.of_forall H)) hLim
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  exact hEq
#print axioms labPairOperator_Dynkin
end
end ASEP1D
