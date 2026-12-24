import LiebActualFullMarginalPhysicalGraph

/-! Full complex Hilbert physical wavefunction marginal, with exact
realification and actual multidimensional strong weak-Sobolev norm.
This is the density-map continuity input of the main manuscript. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)

theorem actual_complex_full_root_marginal_strong_H1
    (F : ℕ→ActualFullSobolevField ν n V) (G : ActualFullSobolevField ν n V)
    (hS : Tendsto (fun k=>∫ p,‖(F k).value p-G.value p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun k=>∫ p,‖(F k).jet j p-G.jet j p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0)) :
    Tendsto (fun k=>(∫ x,((F k).rootDensity x-G.rootDensity x)^2)+
      ∑ j,∫ x,((F k).rootDensityJet j x-G.rootDensityJet j x)^2) atTop (𝓝 0) ∧
      (∀ k,actualFullMarginalWeakJet ν (F k) ∈ actualWeakSobolevGraph (volume : Measure E)
        actualFullMarginalTestValue actualFullMarginalTestJet) ∧
      actualFullMarginalWeakJet ν G ∈ actualWeakSobolevGraph (volume : Measure E)
        actualFullMarginalTestValue actualFullMarginalTestJet ∧
      Tendsto (fun k=>actualFullMarginalWeakJet ν (F k)) atTop (𝓝 (actualFullMarginalWeakJet ν G)) :=
  ⟨actual_full_Sobolev_marginal_strong_total ν F G hS hSd,
    fun k=>actual_full_marginal_mem_physical_graph ν (F k),
    actual_full_marginal_mem_physical_graph ν G,
    actual_full_marginal_physical_graph_strong ν F G hS hSd⟩

#print axioms actual_complex_full_root_marginal_strong_H1
end LiebFiniteSpinSewing

