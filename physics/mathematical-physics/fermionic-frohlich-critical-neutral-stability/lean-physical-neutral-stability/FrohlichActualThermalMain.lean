import FrohlichActualThermalFekete
/-! The literal real spectral infimum of the canonical neutral
self-adjoint Hamiltonian has the finite thermodynamic limit of Theorem 1.
The zero-electron extension is only a convention for the natural sequence. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT LondonLower LondonOperator

theorem actual_neutral_ground_energy_spectrum_inf (q:ℕ)(hq:0<q)(α:ℝ)(hα:0≤α)(n:ℕ)(hn:0<n):
    letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
    actualNeutralGroundEnergy q α hα n=sInf (londonRealSpectrum (actualNeutralFrohlichHamiltonian (Fin n) q α hα)):=by
  letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let S:=londonRealSpectrum (actualNeutralFrohlichHamiltonian (Fin n) q α hα)
  have H:IsGLB S (actualNeutralGroundEnergy q α hα n):=actual_neutral_ground_energy_isGLB q hq α hα n hn
  have hNE:S.Nonempty:=by
    by_contra hn
    have H0:S=∅:=Set.not_nonempty_iff_eq_empty.mp hn
    have h:=H.2 (show actualNeutralGroundEnergy q α hα n+1∈lowerBounds S by simp [H0])
    linarith
  exact H.unique (isGLB_csInf hNE ⟨_,H.1⟩)

def actualNeutralInfSpectrumSequence (q:ℕ)(α:ℝ)(hα:0≤α)(n:ℕ):ℝ:=
  if hn:0<n then
    letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
    sInf (londonRealSpectrum (actualNeutralFrohlichHamiltonian (Fin n) q α hα))
  else 0

theorem actual_neutral_inf_sequence_eq (q:ℕ)(hq:0<q)(α:ℝ)(hα:0≤α):
    actualNeutralInfSpectrumSequence q α hα=actualNeutralGroundEnergy q α hα:=by
  funext n
  by_cases hn:0<n
  · letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
    rw [actualNeutralInfSpectrumSequence,dif_pos hn]
    exact (actual_neutral_ground_energy_spectrum_inf q hq α hα n hn).symm
  · simp [actualNeutralInfSpectrumSequence,actualNeutralGroundEnergy,hn]

theorem actual_neutral_physical_thermodynamic_theorem (q:ℕ)(hq:0<q)(α:ℝ)(hα:0<α):
    Tendsto (fun n:ℕ=>actualNeutralInfSpectrumSequence q α hα.le n/(n:ℝ)) atTop
      (𝓝 (sInf (positiveEnergyRatios (actualNeutralInfSpectrumSequence q α hα.le))))∧
    -(fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2))≤
      sInf (positiveEnergyRatios (actualNeutralInfSpectrumSequence q α hα.le))∧
    (∀n m,actualNeutralInfSpectrumSequence q α hα.le (n+m)≤
      actualNeutralInfSpectrumSequence q α hα.le n+actualNeutralInfSpectrumSequence q α hα.le m):=by
  rw [actual_neutral_inf_sequence_eq q hq α hα.le]
  exact ⟨(actual_neutral_thermodynamic_limit q hq α hα).1,
    (actual_neutral_thermodynamic_limit q hq α hα).2,actual_neutral_ground_energy_subadditive q hq α hα.le⟩

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_neutral_ground_energy_spectrum_inf
#print axioms NeutralFrohlichFock.actual_neutral_physical_thermodynamic_theorem
