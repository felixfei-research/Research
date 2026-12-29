import ASEPFiniteRangeMarkedEnvironmentMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

theorem asepFiniteRangeMarkedEnvDynkinIncrementBound (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    |asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a|≤
      2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+(d:ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖:=by
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  have H:∀t:NNReal,|(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re|≤‖F‖:=fun _=>
    (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
  have HG:=asepFiniteRangeMarkedSupIntegratedBound D G s d a
  unfold asepFiniteRangeMarkedEnvDynkinIncrement
  dsimp only
  calc
    _≤|(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re|+|(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re|+
      |asepFiniteRangeMarkedSupIntegrated D G s d a|:= (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
    _≤_:=by linarith [H (s+d),H s,HG]

theorem asepFiniteRangeMarkedEnvMartingaleBoundAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      |asepFiniteRangeMarkedEnvMartingale D ρ p V g t a|≤
      2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+(t:ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖:=by
  filter_upwards [asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a ha
  intro t
  unfold asepFiniteRangeMarkedEnvMartingale
  dsimp only
  rw [ha t]
  simpa [asepFiniteRangeMarkedEnvDynkinIncrement] using asepFiniteRangeMarkedEnvDynkinIncrementBound D ρ p V g 0 t a

theorem asepFiniteRangeMarkedEnvMartingaleSquareIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p V g t a ^2) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let B:=2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+(t:ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖
  have hB:0≤B:=by positivity
  apply Integrable.of_bound ((asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g t).aestronglyMeasurable.pow 2) (B^2)
  filter_upwards [asepFiniteRangeMarkedEnvMartingaleBoundAE D ρ hρ hρ1 p hp hpos V g] with a ha
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:=ha t
  have h1:=abs_nonneg (asepFiniteRangeMarkedEnvMartingale D ρ p V g t a)
  change |asepFiniteRangeMarkedEnvMartingale D ρ p V g t a|≤B at H
  change asepFiniteRangeMarkedEnvMartingale D ρ p V g t a ^ 2≤B^2
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg hB h1),sq_abs (asepFiniteRangeMarkedEnvMartingale D ρ p V g t a)]

theorem asepFiniteRangeMarkedEnvMartingaleL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    MemLp (asepFiniteRangeMarkedEnvMartingale D ρ p V g t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (memLp_two_iff_integrable_sq (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g t).aestronglyMeasurable).mpr
    (asepFiniteRangeMarkedEnvMartingaleSquareIntegrable D ρ hρ hρ1 p hp hpos V g t)

#print axioms asepFiniteRangeMarkedEnvDynkinIncrementBound
#print axioms asepFiniteRangeMarkedEnvMartingaleBoundAE
#print axioms asepFiniteRangeMarkedEnvMartingaleSquareIntegrable
#print axioms asepFiniteRangeMarkedEnvMartingaleL2
end
end ASEPTwoPin
