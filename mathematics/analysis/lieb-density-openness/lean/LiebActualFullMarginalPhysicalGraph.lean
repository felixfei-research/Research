import LiebActualFullMarginalStrongContinuity

/-! Literal scalar L² weak Sobolev graph realization of the full
root-density map. The state and every actual Cartesian derivative
are in the genuine closed graph of compact smooth physical tests.
The full graph jet is continuous under physical strong convergence. -/
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)

def actualFullMarginalWeakJet (F : ActualFullSobolevField ν n V) : SobolevJet (G:=ℝ) (volume : Measure E) (n+1) :=
  let h := actual_full_Sobolev_field_weak_graph ν F
  (h.1.toLp F.rootDensity, fun j=>(h.2.1 j).toLp (F.rootDensityJet j))

def actualFullMarginalTestValue (φ : ActualScalarSmoothTest E) : L2State (G:=ℝ) (volume : Measure E) :=
  (actual_smooth_test_value_L2 volume φ).toLp φ.value
def actualFullMarginalTestJet (j : Fin (n+1)) (φ : ActualScalarSmoothTest E) : L2State (G:=ℝ) (volume : Measure E) :=
  (actual_smooth_test_direction_L2 volume φ (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1)).toLp
    (fun x=>fderiv ℝ φ.value x (Pi.single (M:=fun _ : Fin (n+1)=>ℝ) j 1))

theorem actual_full_marginal_mem_physical_graph (F : ActualFullSobolevField ν n V) :
    actualFullMarginalWeakJet ν F ∈ actualWeakSobolevGraph (volume : Measure E)
      actualFullMarginalTestValue actualFullMarginalTestJet := by
  have h := actual_full_Sobolev_field_weak_graph ν F
  apply (actual_weak_sobolev_graph_membership volume actualFullMarginalTestValue actualFullMarginalTestJet _).mpr
  intro j φ
  unfold actualFullMarginalWeakJet actualFullMarginalTestValue actualFullMarginalTestJet
  dsimp only
  rw [actual_real_L2_inner_integral,actual_real_L2_inner_integral]
  exact h.2.2.2.2 j φ

theorem actual_full_marginal_physical_graph_strong
    (F : ℕ→ActualFullSobolevField ν n V) (G : ActualFullSobolevField ν n V)
    (hS : Tendsto (fun k=>∫ p,‖(F k).value p-G.value p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun k=>∫ p,‖(F k).jet j p-G.jet j p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0)) :
    Tendsto (fun k=>actualFullMarginalWeakJet ν (F k)) atTop (𝓝 (actualFullMarginalWeakJet ν G)) := by
  obtain ⟨hM,hJ⟩ := actual_full_Sobolev_marginal_strong ν F G hS hSd
  have hF (k) := actual_full_Sobolev_field_weak_graph ν (F k)
  have hG := actual_full_Sobolev_field_weak_graph ν G
  have h1 := actual_toLp_strong_from_squared_integral volume (fun k=>(F k).rootDensity) G.rootDensity
    (fun k=>(hF k).1) hG.1 (by simpa only [Real.norm_eq_abs,sq_abs] using hM)
  have h2 (j : Fin (n+1)) := actual_toLp_strong_from_squared_integral volume (fun k=>(F k).rootDensityJet j) (G.rootDensityJet j)
    (fun k=>(hF k).2.1 j) (hG.2.1 j) (by simpa only [Real.norm_eq_abs,sq_abs] using hJ j)
  exact h1.prodMk_nhds (tendsto_pi_nhds.mpr h2)

#print axioms actual_full_marginal_mem_physical_graph
#print axioms actual_full_marginal_physical_graph_strong
end LiebFiniteSpinSewing

