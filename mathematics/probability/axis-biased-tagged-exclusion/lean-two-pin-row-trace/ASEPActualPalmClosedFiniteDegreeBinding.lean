import ASEPActualPalmTotalShiftGapFactor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmClosedGraphSecondUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ p).topologicalClosure) (he:a.1=b.1):a.2=b.2:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S] at ha hb
  have ha':= (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous a).mp ha
  have hb':= (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous b).mp hb
  rw [he] at ha'
  have h:UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0:=uniqueDiffOn_Ici _ _ (by simp)
  exact (ha'.derivWithin h).symm.trans (hb'.derivWithin h)

theorem actualPalmClosedGraphFiniteDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure) (hA:actualDegreeAtMost m a.1):
    a∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=by
  let b:GlobalCloudL2×GlobalCloudL2:=(a.1,actualPalmFiniteDegreeGeneratorChoice ρ hρ hρ1 p hp hpos m a.1 hA)
  have hb:b∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=actualPalmFiniteDegreeGeneratorChoiceGraph _ _ _ _ _ _ _ _ _
  have hb':b∈(actualPalmCylinderGraph ρ p).topologicalClosure:=actualPalmDegreeGraphClosedSubset ρ p m hb
  have he:a=b:=Prod.ext rfl (actualPalmClosedGraphSecondUnique ρ hρ hρ1 p hp hpos a b ha hb' rfl)
  rwa [he]

#print axioms actualPalmClosedGraphSecondUnique
#print axioms actualPalmClosedGraphFiniteDegree
end
end ASEPTwoPin
