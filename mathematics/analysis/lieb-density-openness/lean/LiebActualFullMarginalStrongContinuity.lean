import LiebActualFullSobolevFibreLocality

/-! Actual full retained-vector H¹ continuity of the square-root
marginal. Physical product H¹ strong convergence gives exact strong
fibre convergence in each coordinate derivative; the just-established
global fibre locality gives strong convergence of each actual norm
gradient. Finite summation yields the entire weak Sobolev jet norm. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
local notation "E" => (Fin (n+1)→ℝ)

theorem actual_full_Sobolev_marginal_strong
    (F : ℕ→ActualFullSobolevField ν n V) (G : ActualFullSobolevField ν n V)
    (hS : Tendsto (fun k=>∫ p,‖(F k).value p-G.value p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun k=>∫ p,‖(F k).jet j p-G.jet j p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0)) :
    Tendsto (fun k=>∫ x,((F k).rootDensity x-G.rootDensity x)^2) atTop (𝓝 0) ∧
      (∀ j,Tendsto (fun k=>∫ x,((F k).rootDensityJet j x-G.rootDensityJet j x)^2) atTop (𝓝 0)) := by
  let U (k : ℕ) := (F k).fibre
  let W (j : Fin (n+1)) (k : ℕ) := (F k).fibreJet j
  let u := G.fibre
  let w (j : Fin (n+1)) := G.fibreJet j
  have hF (k) := actual_full_Sobolev_field_fibre_mem ν (F k)
  obtain ⟨hu,hw⟩ := actual_full_Sobolev_field_fibre_mem ν G
  have hLoc (j) := actual_full_Sobolev_fibre_jet_locality ν G j
  have hSU : Tendsto (fun k=>∫ x,‖U k x-u x‖^2) atTop (𝓝 0) := by
    have he (k : ℕ) := (actual_Hilbert_fibre_L2_difference_square_integrable volume ν (F k).value G.value (F k).valueMem G.valueMem).2
    change ∀ k, (∫ x,‖U k x-u x‖^2)=∫ p,‖(F k).value p-G.value p‖^2 ∂(volume : Measure E).prod ν at he
    simp_rw [he]
    exact hS
  have hSW (j) : Tendsto (fun k=>∫ x,‖W j k x-w j x‖^2) atTop (𝓝 0) := by
    have he (k : ℕ) := (actual_Hilbert_fibre_L2_difference_square_integrable volume ν ((F k).jet j) (G.jet j)
      ((F k).jetMem j) (G.jetMem j)).2
    change ∀ k, (∫ x,‖W j k x-w j x‖^2)=∫ p,‖(F k).jet j p-G.jet j p‖^2 ∂(volume : Measure E).prod ν at he
    simp_rw [he]
    exact hSd j
  have hA := actual_Hilbert_norm_value_strong volume U u (fun k=>(hF k).1.aestronglyMeasurable) hu.aestronglyMeasurable
    (fun k=>(memLp_two_iff_integrable_sq_norm ((hF k).1.sub hu).aestronglyMeasurable).mp ((hF k).1.sub hu)) hSU
  have hB (j) := actual_Hilbert_norm_gradient_strong_without_pointwise volume U u (W j) (w j)
    (fun k=>(hF k).1) hu (fun k=>(hF k).2 j) (hw j) hSU (hSW j) (hLoc j)
  have hEqu (k) := (actual_full_Sobolev_field_marginal_fibre ν (F k) 0).1
  have hEquG := (actual_full_Sobolev_field_marginal_fibre ν G 0).1
  have hEqw (j k) := (actual_full_Sobolev_field_marginal_fibre ν (F k) j).2
  have hEqwG (j) := (actual_full_Sobolev_field_marginal_fibre ν G j).2
  constructor
  · apply hA.congr'
    filter_upwards [] with k
    apply integral_congr_ae
    filter_upwards [hEqu k,hEquG] with x hx hgx
    change (‖U k x‖-‖u x‖)^2=((F k).rootDensity x-G.rootDensity x)^2
    rw [hx,hgx]
  · intro j
    apply (hB j).congr'
    filter_upwards [] with k
    apply integral_congr_ae
    filter_upwards [hEqw j k,hEqwG j] with x hx hgx
    change (inner ℝ (actualHilbertDirection (U k x)) (W j k x)-
        inner ℝ (actualHilbertDirection (u x)) (w j x))^2=((F k).rootDensityJet j x-G.rootDensityJet j x)^2
    rw [hx,hgx]

theorem actual_full_Sobolev_marginal_strong_total
    (F : ℕ→ActualFullSobolevField ν n V) (G : ActualFullSobolevField ν n V)
    (hS : Tendsto (fun k=>∫ p,‖(F k).value p-G.value p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun k=>∫ p,‖(F k).jet j p-G.jet j p‖^2 ∂(volume : Measure E).prod ν) atTop (𝓝 0)) :
    Tendsto (fun k=>(∫ x,((F k).rootDensity x-G.rootDensity x)^2)+
      ∑ j,∫ x,((F k).rootDensityJet j x-G.rootDensityJet j x)^2) atTop (𝓝 0) := by
  obtain ⟨hM,hJ⟩ := actual_full_Sobolev_marginal_strong ν F G hS hSd
  have hSum : Tendsto (fun k=>∑ j,∫ x,((F k).rootDensityJet j x-G.rootDensityJet j x)^2) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun j _=>hJ j)
  simpa using hM.add hSum

#print axioms actual_full_Sobolev_marginal_strong
#print axioms actual_full_Sobolev_marginal_strong_total
end LiebFiniteSpinSewing

