import ASEP1DLabHilbertDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labTaylorGenerator_support (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (n:ℕ) (F:LineCylinderSpace) (hF:labPhysicalSupport (ambientRadius L n) F.1):
    labPhysicalSupport (ambientRadius L (n+1)) (labGeneratorLinear S p hp L hL hZ F).1:=by
  rw [labGeneratorLinear_evalRadius S p hp L _ hL (ambientRadius_nonneg L hL n) hZ F hF,←ambientRadius_succ]
  exact labEnvGenerator_support S p _ L hL hZ _ hF
theorem labTaylorGeneratorLinear_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (n:ℕ) (F:LineCylinderSpace) (hF:labPhysicalSupport (ambientRadius L n) F.1) (C:ℝ) (hC:∀η,|F.1 η|≤C):
    ∀η,|(labGeneratorLinear S p hp L (by omega) hZ F).1 η|≤ambientTaylorRate S p L*((n+1:ℕ):ℝ)*C:=by
  intro η
  have hL0:0≤L:=by omega
  rw [labGeneratorLinear_evalRadius S p hp L _ hL0 (ambientRadius_nonneg L hL0 n) hZ F hF]
  exact labTaylorGenerator_bound S p hp L hL n F.1 C hC η
theorem labCylinder_supportRadius (L:ℤ) (hL:1≤L) (F:LineCylinderSpace):
    ∃k:ℕ,labPhysicalSupport (ambientRadius L k) F.1:=by
  obtain ⟨k,hk⟩:=lineCylinder_supportRadius L hL F
  exact ⟨k,orderSupport_to_labSupport _ _ hk⟩
#print axioms labTaylorGenerator_support
#print axioms labTaylorGeneratorLinear_bound
#print axioms labCylinder_supportRadius
end
end ASEP1D
