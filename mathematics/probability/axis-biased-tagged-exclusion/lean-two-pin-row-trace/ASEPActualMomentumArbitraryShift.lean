import ASEPActualMomentumShiftCommutation
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def spectralShiftN (m:ℤ) (v:MomentumL2) : MomentumL2 := (spectralMonomial_memLp v m).toLp _

theorem spectralShiftN_ae (m:ℤ) (v:MomentumL2):
    (spectralShiftN m v:MomentumCircle→ℂ)=ᵐ[AddCircle.haarAddCircle] fun t=>fourier m t*v t:=
  (spectralMonomial_memLp v m).coeFn_toLp

theorem spectrumToOrbit_shiftN (m:ℤ) (v:MomentumL2) (k:ℤ):
    spectrumToOrbit (spectralShiftN m v) k=spectrumToOrbit v (k-m):=by
  unfold spectrumToOrbit
  rw [fourierBasis_repr,fourierBasis_repr,fourierCoeff,fourierCoeff]
  apply integral_congr_ae
  filter_upwards [spectralShiftN_ae m v] with t ht
  rw [ht];simp only [smul_eq_mul]
  rw [←mul_assoc,←fourier_add,show -k+m=-(k-m) by ring]

def actualOrbitShiftN (m:ℤ) (u:OrbitSeq) : OrbitSeq := spectrumToOrbit (spectralShiftN m (momentumSpectrum u))
theorem actualOrbitShiftN_val (m:ℤ) (u:OrbitSeq) (k:ℤ):actualOrbitShiftN m u k=u (k-m):=by
  rw [actualOrbitShiftN,spectrumToOrbit_shiftN,spectrumToOrbit_inverse]

theorem bandSpectrum_shiftN (m:ℤ) (δ:ℝ) (v:MomentumL2):
    bandSpectrum δ (spectralShiftN m v)=spectralShiftN m (bandSpectrum δ v):=by
  apply Lp.ext
  filter_upwards [bandSpectrum_ae δ (spectralShiftN m v),spectralShiftN_ae m (bandSpectrum δ v),
    bandSpectrum_ae δ v,spectralShiftN_ae m v] with t ha hb hc hd
  rw [ha,hb,hc]
  by_cases ht:t∈momentumBand δ
  · simp [Set.indicator_of_mem ht,hd]
  · simp [Set.indicator_of_notMem ht]

theorem actualOrbitProjectionShiftN (δ:ℝ) (m:ℤ) (u:OrbitSeq):
    actualOrbitMomentumProjection δ (actualOrbitShiftN m u)=actualOrbitShiftN m (actualOrbitMomentumProjection δ u):=by
  unfold actualOrbitMomentumProjection actualOrbitShiftN
  rw [momentumSpectrum_inverse,momentumSpectrum_inverse,bandSpectrum_shiftN]

#print axioms actualOrbitProjectionShiftN
end
end ASEPTwoPin
