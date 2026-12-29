import ASEPFiniteRangeZeroSumSourceDual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeDriftWeight (ρ:ℝ) (q:Site→ℝ) (k:Fin 2) (z:Site):ℂ:=
  (-Real.sqrt (ρ*(1-ρ))*q z*(actualPalmSiteAxis k z:ℝ):ℝ)

def asepFiniteRangeDriftCloud (ρ:ℝ) (S:Finset Site) (q:Site→ℝ) (k:Fin 2):GlobalCloudL2:=
  asepFiniteDegreeOneSource S squeezeSite (asepFiniteRangeDriftWeight ρ q k)

theorem asepFiniteRangeDriftWeightSum (ρ:ℝ) (S:Finset Site) (q:Site→ℝ) (k:Fin 2):
    ∑z∈S,asepFiniteRangeDriftWeight ρ q k z=
      (-Real.sqrt (ρ*(1-ρ))*asepFiniteRangeRateMean S q k:ℝ):=by
  unfold asepFiniteRangeDriftWeight asepFiniteRangeRateMean
  rw [←Complex.ofReal_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem asepFiniteRangeMeanNeutralDriftTrueDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (S:Finset Site) (q:Site→ℝ) (k:Fin 2) (hq:asepFiniteRangeRateMean S q k=0):
    ∃K:ℝ,0≤K∧∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      ‖inner ℂ a.1 (asepFiniteRangeDriftCloud ρ S q k)‖≤K*Real.sqrt (actualPalmGraphEnergy a):=by
  apply asepFiniteDegreeOneZeroSumSourceTrueDual ρ hρ hρ1 p hp hpos hx hy S squeezeSite (asepFiniteRangeDriftWeight ρ q k)
  rw [asepFiniteRangeDriftWeightSum,hq,mul_zero,Complex.ofReal_zero]

theorem asepFiniteRangeMatchedDriftDifferenceTrueDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (S:Finset Site) (hS:asepFiniteRangeUnitSupport⊆S) (q:Site→ℝ) (M:ℝ) (k:Fin 2):
    let v:=asepFiniteRangeRateMean S q
    let d:=fun z=>q z-asepMatchedNearestRate v M z
    ∃K:ℝ,0≤K∧∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      ‖inner ℂ a.1 (asepFiniteRangeDriftCloud ρ S d k)‖≤K*Real.sqrt (actualPalmGraphEnergy a):=
  asepFiniteRangeMeanNeutralDriftTrueDual ρ hρ hρ1 p hp hpos hx hy S _ k
    (asepFiniteRangeMeanNeutralDifference q S hS M k)

#print axioms asepFiniteRangeDriftWeight
#print axioms asepFiniteRangeDriftCloud
#print axioms asepFiniteRangeDriftWeightSum
#print axioms asepFiniteRangeMeanNeutralDriftTrueDual
#print axioms asepFiniteRangeMatchedDriftDifferenceTrueDual
end
end ASEPTwoPin
