import LiebActualHilbertCoordinateSobolevField

/-! Strong H¹ convergence of physical product wavefunctions implies
strong convergence of their actual square-root marginals and jets.
This is the actual continuity input for the paper's Harriman sewing. -/
set_option maxHeartbeats 2700000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]

theorem actual_Hilbert_coordinate_marginal_strong
    (F : ℕ→ActualHilbertCoordinateSobolevField ν V) (G : ActualHilbertCoordinateSobolevField ν V)
    (hS : Tendsto (fun n=>∫ z,‖(F n).value z-G.value z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ z,‖(F n).jet z-G.jet z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ t,((F n).rootDensity t-G.rootDensity t)^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t,((F n).rootDensityJet t-G.rootDensityJet t)^2) atTop (𝓝 0) := by
  let U (n : ℕ) := (F n).fibre
  let W (n : ℕ) := (F n).fibreJet
  let u := G.fibre
  let w := G.fibreJet
  have hF (n) := actual_Hilbert_coordinate_field_fibre_mem_locality ν (F n)
  obtain ⟨hu,hw,hLoc⟩ := actual_Hilbert_coordinate_field_fibre_mem_locality ν G
  have hSU : Tendsto (fun n=>∫ t,‖U n t-u t‖^2) atTop (𝓝 0) := by
    have he (n : ℕ) := (actual_Hilbert_fibre_L2_difference_square_integrable volume ν (F n).value G.value (F n).valueMem G.valueMem).2
    change ∀ n, (∫ t,‖U n t-u t‖^2)=∫ z,‖(F n).value z-G.value z‖^2 ∂(volume : Measure ℝ).prod ν at he
    simp_rw [he]
    exact hS
  have hSW : Tendsto (fun n=>∫ t,‖W n t-w t‖^2) atTop (𝓝 0) := by
    have he (n : ℕ) := (actual_Hilbert_fibre_L2_difference_square_integrable volume ν (F n).jet G.jet (F n).jetMem G.jetMem).2
    change ∀ n, (∫ t,‖W n t-w t‖^2)=∫ z,‖(F n).jet z-G.jet z‖^2 ∂(volume : Measure ℝ).prod ν at he
    simp_rw [he]
    exact hSd
  have hA := actual_Hilbert_norm_value_strong volume U u (fun n=>(hF n).1.aestronglyMeasurable) hu.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hF n).1.sub hu).aestronglyMeasurable).mp ((hF n).1.sub hu)) hSU
  have hB := actual_Hilbert_norm_gradient_strong_without_pointwise volume U u W w (fun n=>(hF n).1) hu
    (fun n=>(hF n).2.1) hw hSU hSW hLoc
  have hEqu (n) := (actual_Hilbert_coordinate_field_marginal_fibre ν (F n)).1
  have hEquG := (actual_Hilbert_coordinate_field_marginal_fibre ν G).1
  have hEqw (n) := (actual_Hilbert_coordinate_field_marginal_fibre ν (F n)).2
  have hEqwG := (actual_Hilbert_coordinate_field_marginal_fibre ν G).2
  constructor
  · apply hA.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hEqu n,hEquG] with t ht hgt
    change (‖U n t‖-‖u t‖)^2=((F n).rootDensity t-G.rootDensity t)^2
    rw [ht,hgt]
  · apply hB.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hEqw n,hEqwG] with t ht hgt
    change (inner ℝ (actualHilbertDirection (U n t)) (W n t)-
        inner ℝ (actualHilbertDirection (u t)) (w t))^2=((F n).rootDensityJet t-G.rootDensityJet t)^2
    rw [ht,hgt]

theorem actual_Hilbert_coordinate_marginal_representative_strong_uniform
    (F : ℕ→ActualHilbertCoordinateSobolevField ν V) (G : ActualHilbertCoordinateSobolevField ν V)
    (hS : Tendsto (fun n=>∫ z,‖(F n).value z-G.value z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ z,‖(F n).jet z-G.jet z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0)) :
    ∃ a : ℕ→ℝ→ℝ,∃ b : ℝ→ℝ,
      (∀ n,Continuous (a n) ∧ MemLp (a n) 2 ∧ a n=ᵐ[volume] (F n).rootDensity ∧
        HasACIntervalRepresentation (a n) (F n).rootDensityJet) ∧
      Continuous b ∧ MemLp b 2 ∧ b=ᵐ[volume] G.rootDensity ∧ HasACIntervalRepresentation b G.rootDensityJet ∧
      Tendsto (fun n=>∫ t,(a n t-b t)^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t,((F n).rootDensityJet t-G.rootDensityJet t)^2) atTop (𝓝 0) ∧
      (∀ ε>0,∀ᶠ n in atTop,∀ t,|a n t-b t|<ε) := by
  choose a hAn hAc haM haDM haEq haRep haMass haK using fun n=>actual_Hilbert_coordinate_field_marginal_AC ν (F n)
  obtain ⟨b,hBn,hBc,hbM,hbDM,hbEq,hbRep,hbMass,hbK⟩ := actual_Hilbert_coordinate_field_marginal_AC ν G
  obtain ⟨hA,hD⟩ := actual_Hilbert_coordinate_marginal_strong ν F G hS hSd
  have hS' : Tendsto (fun n=>∫ t,(a n t-b t)^2) atTop (𝓝 0) := by
    apply hA.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [haEq n,hbEq] with t ht hgt
    rw [ht,hgt]
  refine ⟨a,b,fun n=>⟨hAc n,haM n,haEq n,haRep n⟩,hBc,hbM,hbEq,hbRep,hS',hD,?_⟩
  have hB (n t) := actual_AC_L2_marginal_sup (fun t=>a n t-b t)
    (fun t=>(F n).rootDensityJet t-G.rootDensityJet t)
    ((haM n).sub hbM) ((haDM n).sub hbDM)
    (actual_AC_interval_representation_sub (a n) ((F n).rootDensityJet) b G.rootDensityJet
      (haDM n) hbDM (haRep n) hbRep) t
  have hLimit : Tendsto (fun n=>Real.sqrt (∫ t,(a n t-b t)^2)+
      Real.sqrt (∫ t,((F n).rootDensityJet t-G.rootDensityJet t)^2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto _).comp hS').add ((Real.continuous_sqrt.tendsto _).comp hD)
  intro ε hε
  filter_upwards [hLimit.eventually (Iio_mem_nhds hε)] with n hn t
  exact (hB n t).trans_lt hn

#print axioms actual_Hilbert_coordinate_marginal_strong
#print axioms actual_Hilbert_coordinate_marginal_representative_strong_uniform
end LiebFiniteSpinSewing

