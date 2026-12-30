import ASEP1DLabTrueResolvent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labCylinderEnergy (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace):ℝ:=
  ∫η,labArrowSquare S p (physicalCylinderRadius F) L F.1 η∂palmMeasure ρ hρ hρ1
theorem labCylinderEnergy_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace):
    0≤labCylinderEnergy S p L ρ hρ hρ1 F:=by
  unfold labCylinderEnergy
  apply integral_nonneg
  intro η
  exact Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun u hu=>sq_nonneg _)
theorem labCylinderEnergy_sym (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace):
    labCylinderEnergy S p L ρ hρ hρ1 F=-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (labGeneratorLinear S (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F)):=by
  let R:=physicalCylinderRadius F
  have hR:0≤R:=(physicalCylinderRadius_spec F).1
  have hF:labPhysicalSupport R F.1:=orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec F).2
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  unfold labCylinderEnergy
  rw [labGenerator_energyIdentity ρ hρ hρ1 S hS p hp R L hR hL hZ F.1 hF hM C hC,labCylinder_inner_integral,labGeneratorLinear_evalRadius S (lineSymRate p) (lineSymRate_nonneg p hp) L R hL hR hZ F hF]
  have hAdj:=labEnvGenerator_adjoint ρ hρ hρ1 S hS hSym p R L hR hL hZ F.1 F.1 hF hF hM hM C C hC hC
  have hI:∀q:ℤ→ℝ,(∀z,0≤q z)→Integrable (fun η=>F.1 η*labEnvGenerator S q R L F.1 η) (palmMeasure ρ hρ hρ1):=by
    intro q hq
    exact integrable_boundedRight _ _ _ ((lineCylinder_memLp ρ hρ hρ1 F).integrable (by norm_num)) (labEnvGenerator_measurable S q R L F.1 hM) _ (labEnvGenerator_bound S q hq R L hR hL F.1 C hC)
  simp_rw [labEnvGenerator_symRate,show ∀a b c:ℝ,a*((b+c)/2)=(a*b+a*c)/2 by intros;ring]
  rw [integral_div,integral_add (hI p hp) (hI (reversedLineRate p) (fun z=>hp (-z))),←hAdj]
  ring
theorem labGraphCylinderApproximation (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(labGeneratorGraph S p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    ∃G:ℕ→LineCylinderSpace,Tendsto (fun n=>(lineCylinderToLp ρ hρ hρ1 (G n),lineCylinderToLp ρ hρ hρ1 (labGeneratorLinear S p hp L hL hZ (G n)))) atTop (𝓝 a):=by
  obtain ⟨f,hf,hlim⟩:=mem_closure_iff_seq_limit.mp ha
  have H:∀n,∃F:LineCylinderSpace,(lineCylinderToLp ρ hρ hρ1 F,lineCylinderToLp ρ hρ hρ1 (labGeneratorLinear S p hp L hL hZ F))=f n:=fun n=>hf n
  choose g hg using H
  exact ⟨g,hlim.congr' (Eventually.of_forall fun n=>(hg n).symm)⟩
#print axioms labCylinderEnergy_nonneg
#print axioms labCylinderEnergy_sym
#print axioms labGraphCylinderApproximation
end
end ASEP1D
