import LiebActualHilbertMarginalStrongContinuity

/-! Actual complex Hilbert-valued physical wavefunctions are read in
their realification with identical norms, scalar directional derivative
and real part of the complex inner product. No finite-spin restriction
on the value space is needed in this marginal argument. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]

theorem actual_complex_field_rootJet_real_part (F : ActualHilbertCoordinateSobolevField ν V) (t : ℝ) :
    F.rootDensityJet t= (F.rootDensity t)⁻¹*∫ y,(inner ℂ (F.value (t,y)) (F.jet (t,y))).re ∂ν := by
  unfold ActualHilbertCoordinateSobolevField.rootDensityJet
  simp_rw [real_inner_eq_re_inner ℂ]
  rfl

theorem actual_complex_wavefunction_marginal_AC (F : ActualHilbertCoordinateSobolevField ν V) :
    let b (t : ℝ) := (Real.sqrt (∫ y,‖F.value (t,y)‖^2 ∂ν))⁻¹ *
      (∫ y,(inner ℂ (F.value (t,y)) (F.jet (t,y))).re ∂ν)
    ∃ a : ℝ→ℝ,(∀ t,0≤a t) ∧ Continuous a ∧ MemLp a 2 ∧ MemLp b 2 ∧
      a=ᵐ[volume] (fun t=>Real.sqrt (∫ y,‖F.value (t,y)‖^2 ∂ν)) ∧
      HasACIntervalRepresentation a b ∧
      (∫ t,(a t)^2)=∫ z,‖F.value z‖^2 ∂(volume : Measure ℝ).prod ν ∧
      (∫ t,(b t)^2)≤∫ z,‖F.jet z‖^2 ∂(volume : Measure ℝ).prod ν := by
  simpa only [ActualHilbertCoordinateSobolevField.rootDensity,actual_complex_field_rootJet_real_part ν F] using
    actual_Hilbert_coordinate_field_marginal_AC ν F

theorem actual_complex_wavefunction_marginal_strong_uniform
    (F : ℕ→ActualHilbertCoordinateSobolevField ν V) (G : ActualHilbertCoordinateSobolevField ν V)
    (hS : Tendsto (fun n=>∫ z,‖(F n).value z-G.value z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ z,‖(F n).jet z-G.jet z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0)) :
    ∃ a : ℕ→ℝ→ℝ,∃ b : ℝ→ℝ,
      (∀ n,Continuous (a n) ∧ MemLp (a n) 2 ∧
        a n=ᵐ[volume] (fun t=>Real.sqrt (∫ y,‖(F n).value (t,y)‖^2 ∂ν)) ∧
        HasACIntervalRepresentation (a n) ((F n).rootDensityJet)) ∧
      Continuous b ∧ MemLp b 2 ∧ b=ᵐ[volume] (fun t=>Real.sqrt (∫ y,‖G.value (t,y)‖^2 ∂ν)) ∧
      HasACIntervalRepresentation b G.rootDensityJet ∧
      Tendsto (fun n=>∫ t,(a n t-b t)^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t,((F n).rootDensityJet t-G.rootDensityJet t)^2) atTop (𝓝 0) ∧
      (∀ ε>0,∀ᶠ n in atTop,∀ t,|a n t-b t|<ε) :=
  actual_Hilbert_coordinate_marginal_representative_strong_uniform ν F G hS hSd

#print axioms actual_complex_field_rootJet_real_part
#print axioms actual_complex_wavefunction_marginal_AC
#print axioms actual_complex_wavefunction_marginal_strong_uniform
end LiebFiniteSpinSewing

