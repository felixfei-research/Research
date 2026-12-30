import ASEP1DLabResolventDense
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labGeneratorGraph (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Submodule ℝ (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):=
  LinearMap.range ((lineCylinderToLp ρ hρ hρ1).prod ((lineCylinderToLp ρ hρ hρ1).comp (labGeneratorLinear S p hp L hL hZ)))
theorem labGeneratorLinear_energyIdentity (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:labPhysicalSupport R F.1):
    (∫η,labArrowSquare S p R L F.1 η∂palmMeasure ρ hρ hρ1)=-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (labGeneratorLinear S p hp L hL hZ F)):=by
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  rw [labGenerator_energyIdentity ρ hρ hρ1 S hS p hp R L hR hL hZ F.1 hF hM C hC,labCylinder_inner_integral,labGeneratorLinear_evalRadius S p hp L R hL hR hZ F hF]
theorem labGeneratorGraph_dissipative (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈labGeneratorGraph S p hp L hL hZ ρ hρ hρ1):
    inner ℝ a.1 a.2≤0:=by
  obtain ⟨F,rfl⟩:=ha
  have H:=labGeneratorLinear_energyIdentity S hS ρ hρ hρ1 p hp L _ hL (physicalCylinderRadius_spec F).1 hZ F (orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec F).2)
  have H0:0≤∫η,labArrowSquare S p (physicalCylinderRadius F) L F.1 η ∂palmMeasure ρ hρ hρ1:=by
    apply integral_nonneg
    intro η
    exact Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (Finset.sum_nonneg fun u hu=>sq_nonneg _)
  change inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (labGeneratorLinear S p hp L hL hZ F))≤0
  linarith
theorem labClosedGraph_dissipative (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(labGeneratorGraph S p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    inner ℝ a.1 a.2≤0:=by
  let C:Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={a|inner ℝ a.1 a.2≤0}
  have hC:IsClosed C:=isClosed_le (continuous_fst.inner continuous_snd) continuous_const
  exact closure_minimal (fun a ha=>labGeneratorGraph_dissipative S hS ρ hρ hρ1 p hp L hL hZ a ha) hC ha
#print axioms labGeneratorLinear_energyIdentity
#print axioms labGeneratorGraph_dissipative
#print axioms labClosedGraph_dissipative
end
end ASEP1D
