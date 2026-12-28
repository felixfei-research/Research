import ASEPActualGlobalMomentumProjection
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem spectralMonomial_memLp (v:MomentumL2) (m:ℤ) :
    MemLp (fun t:MomentumCircle=>fourier m t*v t) 2 AddCircle.haarAddCircle:=by
  apply (Lp.memLp v).mono
  · exact (fourier m).continuous.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro t
    rw [norm_mul,fourier_apply,Circle.norm_coe,one_mul]

def spectralShift (v:MomentumL2) : MomentumL2 :=
  (spectralMonomial_memLp v 1).toLp _

theorem spectralShift_ae (v:MomentumL2):
    (spectralShift v:MomentumCircle→ℂ)=ᵐ[AddCircle.haarAddCircle] fun t=>fourier 1 t*v t:=
  (spectralMonomial_memLp v 1).coeFn_toLp

theorem spectrumToOrbit_shift (v:MomentumL2) (k:ℤ):
    spectrumToOrbit (spectralShift v) k=spectrumToOrbit v (k-1):=by
  unfold spectrumToOrbit
  rw [fourierBasis_repr,fourierBasis_repr,fourierCoeff,fourierCoeff]
  apply integral_congr_ae
  filter_upwards [spectralShift_ae v] with t ht
  rw [ht]
  simp only [smul_eq_mul]
  rw [←mul_assoc,←fourier_add,show -k+1=-(k-1) by ring]

def actualOrbitShift (u:OrbitSeq) : OrbitSeq := spectrumToOrbit (spectralShift (momentumSpectrum u))
theorem actualOrbitShift_val (u:OrbitSeq) (k:ℤ):actualOrbitShift u k=u (k-1):=by
  rw [actualOrbitShift,spectrumToOrbit_shift,spectrumToOrbit_inverse]

theorem momentumSpectrum_inverse (v:MomentumL2):momentumSpectrum (spectrumToOrbit v)=v:=by
  simp [momentumSpectrum,spectrumToOrbit]

theorem bandSpectrum_shift (δ:ℝ) (v:MomentumL2):
    bandSpectrum δ (spectralShift v)=spectralShift (bandSpectrum δ v):=by
  apply Lp.ext
  filter_upwards [bandSpectrum_ae δ (spectralShift v),spectralShift_ae (bandSpectrum δ v),
    bandSpectrum_ae δ v,spectralShift_ae v] with t ha hb hc hd
  rw [ha,hb,hc]
  by_cases ht:t∈momentumBand δ
  · simp [Set.indicator_of_mem ht,hd]
  · simp [Set.indicator_of_notMem ht]

theorem actualOrbitProjectionShift (δ:ℝ) (u:OrbitSeq):
    actualOrbitMomentumProjection δ (actualOrbitShift u)=actualOrbitShift (actualOrbitMomentumProjection δ u):=by
  unfold actualOrbitMomentumProjection actualOrbitShift
  rw [momentumSpectrum_inverse,momentumSpectrum_inverse,bandSpectrum_shift]

theorem bandSpectrum_sub (δ:ℝ) (v w:MomentumL2):
    bandSpectrum δ (v-w)=bandSpectrum δ v-bandSpectrum δ w:=by
  apply Lp.ext
  filter_upwards [bandSpectrum_ae δ (v-w),Lp.coeFn_sub (bandSpectrum δ v) (bandSpectrum δ w),
    bandSpectrum_ae δ v,bandSpectrum_ae δ w,Lp.coeFn_sub v w] with t ha hb hc hd he
  rw [ha,hb]
  change (momentumBand δ).indicator (⇑(v-w)) t=(bandSpectrum δ v) t-(bandSpectrum δ w) t
  rw [hc,hd]
  by_cases ht:t∈momentumBand δ
  · simp only [Set.indicator_of_mem ht]; exact he
  · simp [Set.indicator_of_notMem ht]

theorem actualOrbitProjectionSub (δ:ℝ) (u w:OrbitSeq):
    actualOrbitMomentumProjection δ (u-w)=actualOrbitMomentumProjection δ u-actualOrbitMomentumProjection δ w:=by
  unfold actualOrbitMomentumProjection momentumSpectrum spectrumToOrbit
  rw [map_sub,bandSpectrum_sub,map_sub]

theorem actualOrbitDerivativeCommute (δ:ℝ) (u:OrbitSeq):
    actualOrbitMomentumProjection δ (actualOrbitShift u-u)=
      actualOrbitShift (actualOrbitMomentumProjection δ u)-actualOrbitMomentumProjection δ u:=by
  rw [actualOrbitProjectionSub,actualOrbitProjectionShift]

#print axioms spectrumToOrbit_shift
#print axioms actualOrbitDerivativeCommute
end
end ASEPTwoPin
