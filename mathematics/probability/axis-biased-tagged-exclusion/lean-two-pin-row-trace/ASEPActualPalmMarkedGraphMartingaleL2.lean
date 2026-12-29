import ASEPActualPalmMarkedGraphMartingaleDistance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem actualPalmRealLpSquareIntegral {α:Type*} [MeasurableSpace α] (μ:Measure α) (f:α→ℝ) (hf:MemLp f 2 μ):
    ‖hf.toLp f‖^2=∫a,f a^2 ∂μ:=by
  rw [Lp.norm_def,eLpNorm_congr_ae hf.coeFn_toLp,MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs]
  simp_rw [Real.rpow_two,sq_abs]
  rw [show (2:ℝ)⁻¹=1/2 by norm_num]
  rw [←Real.sqrt_eq_rpow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]

def actualPalmMarkedCylinderMartingaleL2Vector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (T:NNReal):
    Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g T).toLp _

theorem actualPalmMarkedCylinderMartingaleL2Distance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
    let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp W h hh,actualPalmCylinderGeneratorLp ρ p W h hh)
    ‖actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos V g T-
      actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos W h T‖^2=
      2*(T:ℝ)*actualPalmGraphEnergy (q-r):=by
  dsimp only
  unfold actualPalmMarkedCylinderMartingaleL2Vector
  rw [←MemLp.toLp_sub,actualPalmRealLpSquareIntegral]
  exact actualPalmMarkedCylinderMartingaleDistance ρ hρ hρ1 p hp hpos V W g h hg hh hRg hRh T

#print axioms actualPalmRealLpSquareIntegral
#print axioms actualPalmMarkedCylinderMartingaleL2Distance
end
end ASEPTwoPin
