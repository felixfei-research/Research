import ASEPFiniteRangeActualPositiveMassDualBound
import ASEPActualPalmGraphSymmetricPairCauchy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualArrowRealPolarization (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (a f:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    (actualPalmGraphSymmetricPair a.1 f.1).re=
      -(inner ℂ (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos a)
          (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos f)).re/2:=by
  let G:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
  have h1:‖G a‖^2=2*actualPalmGraphEnergy a.1:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos a.1 a.2
  have h2:‖G f‖^2=2*actualPalmGraphEnergy f.1:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos f.1 f.2
  have h3:‖G (a+f)‖^2=2*actualPalmGraphEnergy (a+f).1:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos (a+f).1 (a+f).2
  rw [map_add,norm_add_sq (𝕜:=ℂ)] at h3
  have h4:=actualPalmGraphEnergyPolarization a.1 f.1 1
  simp only [one_smul,norm_one,one_pow,one_mul] at h4
  change ‖G a‖^2+2*(inner ℂ (G a) (G f)).re+‖G f‖^2=2*actualPalmGraphEnergy (a.1+f.1) at h3
  linarith

theorem asepFiniteRangeActualArrowPolarization (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (a f:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    inner ℂ (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos a)
          (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos f)=
      -(inner ℂ a.1.1 f.1.2+inner ℂ a.1.2 f.1.1):=by
  let G:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
  have h1:=asepFiniteRangeActualArrowRealPolarization ρ hρ hρ1 D hD p hp hpos a f
  have h2:=asepFiniteRangeActualArrowRealPolarization ρ hρ hρ1 D hD p hp hpos a (Complex.I • f)
  change (actualPalmGraphSymmetricPair a.1 (Complex.I • f.1)).re=-(inner ℂ (G a) (G (Complex.I • f))).re/2 at h2
  rw [map_smul,inner_smul_right] at h2
  unfold actualPalmGraphSymmetricPair at h1 h2
  change ((inner ℂ a.1.1 (Complex.I • f.1.2)+inner ℂ a.1.2 (Complex.I • f.1.1))/2).re=_ at h2
  rw [inner_smul_right,inner_smul_right] at h2
  apply Complex.ext
  · simp [Complex.div_re,Complex.add_re] at h1 ⊢
    linarith
  · simp [Complex.div_re,Complex.add_re,Complex.mul_re] at h2
    simp
    linarith

#print axioms asepFiniteRangeActualArrowRealPolarization
#print axioms asepFiniteRangeActualArrowPolarization
end
end ASEPTwoPin
