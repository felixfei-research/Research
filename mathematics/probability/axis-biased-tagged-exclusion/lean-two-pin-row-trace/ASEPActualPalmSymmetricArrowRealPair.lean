import ASEPActualPalmMovingPackedWeakTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmGraphSymmetricArrowRealPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a f:(actualPalmCylinderGraph ρ p).topologicalClosure):
    (actualPalmGraphSymmetricPair a.1 f.1).re=
      -(inner ℂ (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos a)
          (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos f)).re/2:=by
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  have h1:‖G a‖^2=2*actualPalmGraphEnergy a.1:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos a.1 a.2
  have h2:‖G f‖^2=2*actualPalmGraphEnergy f.1:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos f.1 f.2
  have h3:‖G (a+f)‖^2=2*actualPalmGraphEnergy (a+f).1:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos (a+f).1 (a+f).2
  rw [map_add,norm_add_sq (𝕜:=ℂ)] at h3
  have h4:=actualPalmGraphEnergyPolarization a.1 f.1 1
  simp only [one_smul,norm_one,one_pow,one_mul] at h4
  change ‖G a‖^2+2*(inner ℂ (G a) (G f)).re+‖G f‖^2=2*actualPalmGraphEnergy (a.1+f.1) at h3
  linarith

theorem actualPalmGraphGeneratorRealSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a f:(actualPalmCylinderGraph ρ p).topologicalClosure):
    (inner ℂ a.1.1 f.1.2).re=(actualPalmGraphSkewPair a.1 f.1).re-
      (inner ℂ (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos a)
          (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos f)).re/2:=by
  rw [←neg_neg ((inner ℂ (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos a)
          (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos f)).re/2)]
  have h:=actualPalmGraphSymmetricArrowRealPair ρ hρ hρ1 p hp hpos a f
  unfold actualPalmGraphSkewPair actualPalmGraphSymmetricPair at *
  simp [Complex.div_re,Complex.add_re,Complex.sub_re] at *
  linarith

#print axioms actualPalmGraphSymmetricArrowRealPair
#print axioms actualPalmGraphGeneratorRealSplit
end
end ASEPTwoPin
