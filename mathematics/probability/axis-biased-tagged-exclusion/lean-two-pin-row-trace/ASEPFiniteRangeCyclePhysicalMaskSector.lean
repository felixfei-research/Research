import ASEPFiniteRangeCycleOutsidePairEnergyExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeInsideCycleMaskPair {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (ρ:ℝ) (L:Site→Fin 3) (f g:(Site→Bool)→ℂ):ℂ:=
  ∑t:ι,∑m:({j:ι//j≠t})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
    asepFiniteRangeCyclePhysicalPairAt v e (v t) f g
      (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) L))

def asepFiniteRangeInsideCycleMaskEnergy {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (ρ:ℝ) (L:Site→Fin 3) (f:(Site→Bool)→ℂ):ℝ:=
  ∑t:ι,∑m:({j:ι//j≠t})→Bool,actualBernoulliProductWeight ρ m*
    asepFiniteRangeCyclePhysicalEnergyAt v e (v t) f
      (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) L))

def asepFiniteRangeOutsideCycleMaskPair {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (ρ:ℝ) (L:Site→Fin 3) (b:Site) (f g:(Site→Bool)→ℂ):ℂ:=
  ∑m:ι→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
    asepFiniteRangeCyclePhysicalPairAt v e b f g
      (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) L))

def asepFiniteRangeOutsideCycleMaskEnergy {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (ρ:ℝ) (L:Site→Fin 3) (b:Site) (f:(Site→Bool)→ℂ):ℝ:=
  ∑m:ι→Bool,actualBernoulliProductWeight ρ m*
    asepFiniteRangeCyclePhysicalEnergyAt v e b f
      (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) L))

theorem asepFiniteRangeCyclePhysicalMaskSector {ι:Type*} [Fintype ι]
    (e:ι≃ι):
    ∃C:ℝ,0≤C∧
      (∀(v:ι↪Site) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (L:Site→Fin 3) (hL:∀x,L x≠2)
      (f g:(Site→Bool)→ℂ),
      ‖asepFiniteRangeInsideCycleMaskPair v e ρ L f g‖≤
        C*Real.sqrt (asepFiniteRangeInsideCycleMaskEnergy v e ρ L f)*Real.sqrt (asepFiniteRangeInsideCycleMaskEnergy v e ρ L g))∧
      (∀(v:ι↪Site) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (L:Site→Fin 3) (b:Site) (hb:¬∃i,v i=b) (hL:∀x,L x=2↔x=b)
      (f g:(Site→Bool)→ℂ),
      ‖asepFiniteRangeOutsideCycleMaskPair v e ρ L b f g‖≤
        C*Real.sqrt (asepFiniteRangeOutsideCycleMaskEnergy v e ρ L b f)*Real.sqrt (asepFiniteRangeOutsideCycleMaskEnergy v e ρ L b g)):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangePhysicalCycleBlockSector e
  refine ⟨C,hC,?_,?_⟩
  · intro v ρ hρ hρ1 L hL f g
    have H1:=(H v L 0 ρ hρ hρ1 f g).1
    dsimp only at H1
    rw [asepFiniteRangeInsideCyclePairExact v e L hL,asepFiniteRangeInsideCycleEnergyExact v e L hL,
      asepFiniteRangeInsideCycleEnergyExact v e L hL] at H1
    exact H1
  · intro v ρ hρ hρ1 L b hb hL f g
    have H1:=(H v L b ρ hρ hρ1 f g).2
    dsimp only at H1
    rw [asepFiniteRangeOutsideCyclePairExact v e L b hb hL,asepFiniteRangeOutsideCycleEnergyExact v e L b hb hL,
      asepFiniteRangeOutsideCycleEnergyExact v e L b hb hL] at H1
    exact H1

#print axioms asepFiniteRangeCyclePhysicalMaskSector
end
end ASEPTwoPin
