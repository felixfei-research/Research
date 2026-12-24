import LiebActualHilbertWavefunctionMarginalSobolev

/-! Strong continuity of the actual one-coordinate marginal, not
merely its existence. The actual compact-smooth approximation
witness identifies each product wavefunction's L² fibre and its
locally vanishing weak derivative. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν] [IsFiniteMeasureOnCompacts ν]

structure ActualHilbertCoordinateSobolevField (ν : Measure Y) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  value : ℝ×Y→V
  jet : ℝ×Y→V
  approx : ℕ→ℝ×Y→V
  approxJet : ℕ→ℝ×Y→V
  valueMem : MemLp value 2 ((volume : Measure ℝ).prod ν)
  jetMem : MemLp jet 2 ((volume : Measure ℝ).prod ν)
  approxContinuous : ∀ n,Continuous (approx n)
  approxJetContinuous : ∀ n,Continuous (approxJet n)
  approxCompact : ∀ n,HasCompactSupport (approx n)
  approxJetCompact : ∀ n,HasCompactSupport (approxJet n)
  approxDerivative : ∀ n t y,HasDerivAt (fun s=>approx n (s,y)) (approxJet n (t,y)) t
  approxStrong : Tendsto (fun n=>∫ z,‖approx n z-value z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0)
  approxJetStrong : Tendsto (fun n=>∫ z,‖approxJet n z-jet z‖^2 ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0)

def ActualHilbertCoordinateSobolevField.fibre {ν : Measure Y} (F : ActualHilbertCoordinateSobolevField ν V) := actualHilbertFibreL2 ν F.value
def ActualHilbertCoordinateSobolevField.fibreJet {ν : Measure Y} (F : ActualHilbertCoordinateSobolevField ν V) := actualHilbertFibreL2 ν F.jet
def ActualHilbertCoordinateSobolevField.rootDensity {ν : Measure Y} (F : ActualHilbertCoordinateSobolevField ν V) (t : ℝ) :=
  Real.sqrt (∫ y,‖F.value (t,y)‖^2 ∂ν)
def ActualHilbertCoordinateSobolevField.rootDensityJet {ν : Measure Y} (F : ActualHilbertCoordinateSobolevField ν V) (t : ℝ) :=
  (F.rootDensity t)⁻¹*(∫ y,inner ℝ (F.value (t,y)) (F.jet (t,y)) ∂ν)

theorem actual_Hilbert_coordinate_field_fibre_mem_locality (F : ActualHilbertCoordinateSobolevField ν V) :
    MemLp F.fibre 2 ∧ MemLp F.fibreJet 2 ∧ ∀ᵐ t ∂volume,F.fibre t=0→F.fibreJet t=0 := by
  have hFM (n) : MemLp (F.approx n) 2 ((volume : Measure ℝ).prod ν) :=
    (F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n)
  have hDM (n) : MemLp (F.approxJet n) 2 ((volume : Measure ℝ).prod ν) :=
    (F.approxJetContinuous n).memLp_of_hasCompactSupport (F.approxJetCompact n)
  obtain ⟨hu,hU,hSU⟩ := actual_Hilbert_fibre_L2_strong_approximation volume ν F.approx F.value hFM F.valueMem
    (fun n=>(actual_compact_Hilbert_wavefield_fibre_continuous ν (F.approx n) (F.approxContinuous n) (F.approxCompact n)).aestronglyMeasurable) F.approxStrong
  obtain ⟨hw,hW,hSW⟩ := actual_Hilbert_fibre_L2_strong_approximation volume ν F.approxJet F.jet hDM F.jetMem
    (fun n=>(actual_compact_Hilbert_wavefield_fibre_continuous ν (F.approxJet n) (F.approxJetContinuous n) (F.approxJetCompact n)).aestronglyMeasurable) F.approxJetStrong
  exact ⟨hu,hw,actual_Hilbert_Sobolev_approximation_locality_general _ _ F.fibre F.fibreJet hU hu hW hw
    (fun n t=>actual_compact_Hilbert_wavefield_fibre_derivative ν (F.approx n) (F.approxJet n)
      (F.approxContinuous n) (F.approxJetContinuous n) (F.approxCompact n) (F.approxJetCompact n) (F.approxDerivative n) t) hSU hSW⟩

theorem actual_Hilbert_coordinate_field_marginal_fibre (F : ActualHilbertCoordinateSobolevField ν V) :
    F.rootDensity=ᵐ[volume] (fun t=>‖F.fibre t‖) ∧
      F.rootDensityJet=ᵐ[volume] (fun t=>inner ℝ (actualHilbertDirection (F.fibre t)) (F.fibreJet t)) := by
  constructor
  · filter_upwards [actual_Hilbert_fibre_L2_ae volume ν F.value F.valueMem] with t ht
    change Real.sqrt (∫ y,‖F.value (t,y)‖^2 ∂ν)=‖actualHilbertFibreL2 ν F.value t‖
    rw [←actual_Hilbert_fibre_L2_norm ν F.value t ht,Real.sqrt_sq (norm_nonneg _)]
  · filter_upwards [actual_Hilbert_fibre_L2_ae volume ν F.value F.valueMem,actual_Hilbert_fibre_L2_ae volume ν F.jet F.jetMem] with t hf hd
    exact (actual_Hilbert_fibre_gradient_ratio ν F.value F.jet t hf hd).symm

theorem actual_Hilbert_coordinate_field_marginal_AC (F : ActualHilbertCoordinateSobolevField ν V) :
    ∃ a : ℝ→ℝ,(∀ t,0≤a t) ∧ Continuous a ∧ MemLp a 2 ∧ MemLp F.rootDensityJet 2 ∧
      a=ᵐ[volume] F.rootDensity ∧ HasACIntervalRepresentation a F.rootDensityJet ∧
      (∫ t,(a t)^2)=∫ z,‖F.value z‖^2 ∂(volume : Measure ℝ).prod ν ∧
      (∫ t,(F.rootDensityJet t)^2)≤∫ z,‖F.jet z‖^2 ∂(volume : Measure ℝ).prod ν :=
  actual_Hilbert_wavefunction_marginal_sobolev ν F.approx F.approxJet F.value F.jet
    F.approxContinuous F.approxJetContinuous F.approxCompact F.approxJetCompact
    F.approxDerivative F.valueMem F.jetMem F.approxStrong F.approxJetStrong

#print axioms actual_Hilbert_coordinate_field_fibre_mem_locality
#print axioms actual_Hilbert_coordinate_field_marginal_fibre
#print axioms actual_Hilbert_coordinate_field_marginal_AC
end LiebFiniteSpinSewing

