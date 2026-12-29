import ASEPActualPalmMarkedEnvironmentMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

theorem actualPalmMarkedEnvDynkinIncrementBound (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    |actualPalmMarkedEnvDynkinIncrement ρ p V g s d a|≤
      2*‖actualPalmMarkedEnvCylinder ρ V g‖+(d:ℝ)*‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖:=by
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  have H:∀t:NNReal,|(F.1 (actualPalmMarkedJointRegularization a t)).re|≤‖F‖:=fun _=>
    (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
  have HG:=actualPalmMarkedSupIntegratedBound G s d a
  unfold actualPalmMarkedEnvDynkinIncrement
  dsimp only
  calc
    _≤|(F.1 (actualPalmMarkedJointRegularization a (s+d))).re|+|(F.1 (actualPalmMarkedJointRegularization a s)).re|+
      |actualPalmMarkedSupIntegrated G s d a|:= (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
    _≤_:=by linarith [H (s+d),H s,HG]

theorem actualPalmMarkedEnvMartingaleBoundAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      |actualPalmMarkedEnvMartingale ρ p V g t a|≤
      2*‖actualPalmMarkedEnvCylinder ρ V g‖+(t:ℝ)*‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖:=by
  filter_upwards [actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a ha
  intro t
  unfold actualPalmMarkedEnvMartingale
  dsimp only
  rw [ha t]
  simpa [actualPalmMarkedEnvDynkinIncrement] using actualPalmMarkedEnvDynkinIncrementBound ρ p V g 0 t a

theorem actualPalmMarkedEnvMartingaleSquareIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (fun a=>actualPalmMarkedEnvMartingale ρ p V g t a ^2) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let B:=2*‖actualPalmMarkedEnvCylinder ρ V g‖+(t:ℝ)*‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖
  have hB:0≤B:=by positivity
  apply Integrable.of_bound ((actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g t).aestronglyMeasurable.pow 2) (B^2)
  filter_upwards [actualPalmMarkedEnvMartingaleBoundAE ρ hρ hρ1 p hp hpos V g] with a ha
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:=ha t
  have h1:=abs_nonneg (actualPalmMarkedEnvMartingale ρ p V g t a)
  change |actualPalmMarkedEnvMartingale ρ p V g t a|≤B at H
  change actualPalmMarkedEnvMartingale ρ p V g t a ^ 2≤B^2
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg hB h1),sq_abs (actualPalmMarkedEnvMartingale ρ p V g t a)]

theorem actualPalmMarkedEnvMartingaleL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    MemLp (actualPalmMarkedEnvMartingale ρ p V g t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (memLp_two_iff_integrable_sq (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g t).aestronglyMeasurable).mpr
    (actualPalmMarkedEnvMartingaleSquareIntegrable ρ hρ hρ1 p hp hpos V g t)

#print axioms actualPalmMarkedEnvDynkinIncrementBound
#print axioms actualPalmMarkedEnvMartingaleBoundAE
#print axioms actualPalmMarkedEnvMartingaleSquareIntegrable
#print axioms actualPalmMarkedEnvMartingaleL2
end
end ASEPTwoPin
