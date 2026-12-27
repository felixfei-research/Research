import FrohlichActualLabelEnergy
/-! The original electron-number ground-energy sequence is genuinely
subadditive, not just a sequence on unrelated disjoint label types. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT LondonLower LondonOperator

def actualNeutralGroundEnergy (q:ℕ)(α:ℝ)(hα:0≤α)(n:ℕ):ℝ:=
  if h:0<n then
    letI : Nonempty (Fin n):=⟨⟨0,h⟩⟩
    actualNeutralSpectralBottom (Fin n) q α hα
  else 0

theorem actual_neutral_ground_energy_zero (q:ℕ)(α:ℝ)(hα:0≤α):
    actualNeutralGroundEnergy q α hα 0=0:=by simp [actualNeutralGroundEnergy]

theorem actual_neutral_ground_energy_pos (q:ℕ)(α:ℝ)(hα:0≤α)(n:ℕ)(hn:0<n):
    letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
    actualNeutralGroundEnergy q α hα n=actualNeutralSpectralBottom (Fin n) q α hα:=by
  simp [actualNeutralGroundEnergy,hn]

theorem actual_neutral_ground_energy_subadditive (q:ℕ)(hq:0<q)(α:ℝ)(hα:0≤α)(n m:ℕ):
    actualNeutralGroundEnergy q α hα (n+m)≤actualNeutralGroundEnergy q α hα n+actualNeutralGroundEnergy q α hα m:=by
  by_cases hn:0<n
  · by_cases hm:0<m
    · letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
      letI : Nonempty (Fin m):=⟨⟨0,hm⟩⟩
      letI : Nonempty (Fin (n+m)):=⟨⟨0,by omega⟩⟩
      rw [actual_neutral_ground_energy_pos q α hα n hn,actual_neutral_ground_energy_pos q α hα m hm,
          actual_neutral_ground_energy_pos q α hα (n+m) (by omega)]
      rw [←relabel_spectral_bottom_exact (q:=q) (finSumFinEquiv (m:=n) (n:=m)) α hα]
      exact actual_neutral_spectral_bottom_sum_subadditive (α:=α) (hα:=hα) hq
    · have hm':m=0:=by omega
      simp [hm',actual_neutral_ground_energy_zero]
  · have hn':n=0:=by omega
    simp [hn',actual_neutral_ground_energy_zero]

theorem actual_neutral_ground_energy_isGLB (q:ℕ)(hq:0<q)(α:ℝ)(hα:0≤α)(n:ℕ)(hn:0<n):
    letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
    IsGLB (londonRealSpectrum (actualNeutralFrohlichHamiltonian (Fin n) q α hα))
      (actualNeutralGroundEnergy q α hα n):=by
  letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  rw [actual_neutral_ground_energy_pos q α hα n hn]
  exact actual_neutral_frohlich_core_spectral_bottom (α:=α) (hα:=hα) hq

theorem actual_neutral_ground_energy_linear_lower (q:ℕ)(hq:0<q)(α:ℝ)(hα:0<α)(n:ℕ):
    -(fullCanonicalStability actualOrdinarySpinLTConstant q*(α+α^2))*(n:ℝ)≤actualNeutralGroundEnergy q α hα.le n:=by
  by_cases hn:0<n
  · letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
    have H: IsGLB (londonRealSpectrum (actualNeutralFrohlichHamiltonian (Fin n) q α hα.le))
      (actualNeutralGroundEnergy q α hα.le n):=actual_neutral_ground_energy_isGLB q hq α hα.le n hn
    have h:=H.2 (actual_neutral_Frohlich_real_spectrum_lower (ι:=Fin n) (hα:=hα.le) hq hα)
    simpa [Fintype.card_fin,neg_mul] using h
  · have hn':n=0:=by omega
    simp [hn',actual_neutral_ground_energy_zero]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_neutral_ground_energy_subadditive
#print axioms NeutralFrohlichFock.actual_neutral_ground_energy_isGLB
#print axioms NeutralFrohlichFock.actual_neutral_ground_energy_linear_lower
