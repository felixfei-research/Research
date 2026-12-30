import ASEPGenericJ1ExtendedDistance
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepJ1BoundedDistance (x y:ASEPJ1Path):ENNReal:=min 1 (asepJ1RawDistance x y)
theorem asepJ1BoundedDistanceTriangle (x y z:ASEPJ1Path):asepJ1BoundedDistance x z≤asepJ1BoundedDistance x y+asepJ1BoundedDistance y z:=by
  unfold asepJ1BoundedDistance
  by_cases h:asepJ1RawDistance x y≤1
  · rw [min_eq_right h]
    by_cases h':asepJ1RawDistance y z≤1
    · rw [min_eq_right h']
      exact (min_le_right _ _).trans (asepJ1RawDistanceTriangle x y z)
    · rw [min_eq_left (le_of_not_ge h')]
      exact (min_le_left _ _).trans (le_add_self)
  · rw [min_eq_left (le_of_not_ge h)]
    exact (min_le_left _ _).trans (le_self_add)
instance :PseudoEMetricSpace ASEPJ1Path where
  edist:=asepJ1BoundedDistance
  edist_self x:=by simp [asepJ1BoundedDistance,asepJ1RawDistanceSelf]
  edist_comm x y:=by rw [asepJ1BoundedDistance,asepJ1BoundedDistance,asepJ1RawDistanceComm x y]
  edist_triangle:=asepJ1BoundedDistanceTriangle
instance :PseudoMetricSpace ASEPJ1Path:=PseudoEMetricSpace.toPseudoMetricSpace (fun x y=>ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
instance :MeasurableSpace ASEPJ1Path:=borel _
instance :BorelSpace ASEPJ1Path:=⟨rfl⟩
theorem asepJ1DistControl (x y:ASEPJ1Path)(l:ASEPJ1TimeChange)(d:ℝ)(hd:0≤d)
    (ht:∀t:ASEPBrownianInterval,|(l t:ℝ)-(t:ℝ)|≤d)(hx:∀k t,|x.eval k t-y.eval k (l t)|≤d):
    dist x y≤d:=by
  change (asepJ1BoundedDistance x y).toReal≤d
  have H:asepJ1BoundedDistance x y≤ENNReal.ofReal d:=(min_le_right _ _).trans ((iInf_le _ l).trans (asepJ1CostControl x y l d hd ht hx))
  simpa [ENNReal.toReal_ofReal hd] using (ENNReal.toReal_mono ENNReal.ofReal_ne_top H)
theorem asepJ1DistUniformControl (x y:ASEPJ1Path)(d:ℝ)(hd:0≤d)(hx:∀k t,|x.eval k t-y.eval k t|≤d):dist x y≤d:=
  asepJ1DistControl x y (OrderIso.refl _) d hd (by simp [hd]) hx
def asepJ1ContinuousPath (x:ASEPBrownianVectorPath):ASEPJ1Path:=⟨asepContinuousVectorEval x⟩
theorem asepJ1ContinuousPathLipschitz:LipschitzWith 1 asepJ1ContinuousPath:=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  exact asepJ1DistUniformControl _ _ _ dist_nonneg (asepContinuousVectorEvalBound x y)
#print axioms asepJ1BoundedDistanceTriangle
#print axioms asepJ1DistControl
#print axioms asepJ1DistUniformControl
#print axioms asepJ1ContinuousPathLipschitz
end
end ASEPTwoPin
