import ASEPActualCircleBandMeasure
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev OrbitSeq := lp (fun _:ℤ=>ℂ) 2
abbrev MomentumL2 := Lp ℂ 2 (AddCircle.haarAddCircle : Measure MomentumCircle)

def momentumSpectrum (u:OrbitSeq) : MomentumL2 := fourierBasis.repr.symm u
def spectrumToOrbit (v:MomentumL2) : OrbitSeq := fourierBasis.repr v

theorem spectrumToOrbit_inverse (u:OrbitSeq) : spectrumToOrbit (momentumSpectrum u)=u:=by
  simp [spectrumToOrbit,momentumSpectrum]

theorem actualSpectrumParseval (u:OrbitSeq) :
    (∫ t:MomentumCircle,‖momentumSpectrum u t‖^2 ∂AddCircle.haarAddCircle)=∑' k:ℤ,‖u k‖^2 :=by
  rw [←tsum_sq_fourierCoeff]
  apply tsum_congr;intro k
  rw [←fourierBasis_repr]
  have hh:=congrArg (fun v:OrbitSeq=>v k) (spectrumToOrbit_inverse u)
  change fourierBasis.repr (momentumSpectrum u) k=u k at hh
  rw [hh]

def bandSpectrum (δ:ℝ) (v:MomentumL2) : MomentumL2 :=
  ((Lp.memLp v).indicator (momentumBand_measurable δ)).toLp ((momentumBand δ).indicator v)

def actualOrbitMomentumProjection (δ:ℝ) (u:OrbitSeq) : OrbitSeq :=
  spectrumToOrbit (bandSpectrum δ (momentumSpectrum u))

theorem bandSpectrum_ae (δ:ℝ) (v:MomentumL2) :
    (bandSpectrum δ v : MomentumCircle→ℂ)=ᵐ[AddCircle.haarAddCircle] (momentumBand δ).indicator v:=
  ((Lp.memLp v).indicator (momentumBand_measurable δ)).coeFn_toLp

theorem actualProjectedCoeff (δ:ℝ) (u:OrbitSeq) (k:ℤ) :
    actualOrbitMomentumProjection δ u k=
      ∫ t:MomentumCircle in momentumBand δ, fourier (-k) t*(momentumSpectrum u t) ∂AddCircle.haarAddCircle:=by
  unfold actualOrbitMomentumProjection spectrumToOrbit
  rw [fourierBasis_repr,fourierCoeff]
  have he: (fun t:MomentumCircle=>fourier (-k) t • bandSpectrum δ (momentumSpectrum u) t)
      =ᵐ[AddCircle.haarAddCircle] (fun t:MomentumCircle=>(momentumBand δ).indicator (fun x=>fourier (-k) x*momentumSpectrum u x) t):=by
    filter_upwards [bandSpectrum_ae δ (momentumSpectrum u)] with t ht
    rw [ht];by_cases h:t∈momentumBand δ
    · simp [Set.indicator_of_mem h,smul_eq_mul]
    · simp [Set.indicator_of_notMem h]
  rw [integral_congr_ae he,integral_indicator (momentumBand_measurable δ)]

#print axioms actualSpectrumParseval
#print axioms actualProjectedCoeff
end
end ASEPTwoPin
