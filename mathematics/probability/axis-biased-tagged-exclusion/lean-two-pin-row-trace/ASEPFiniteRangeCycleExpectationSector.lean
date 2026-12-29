import ASEPFiniteRangeCycleOutsideExpectation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteMaskRealExpectation (K:Finset Site) (b:Site) (ρ:ℝ) (F:(Site→Bool)→ℝ):ℝ:=
  ∑m:({x:Site//x∈K.erase b})→Bool,actualBernoulliProductWeight ρ m*F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeAbsoluteMaskLabels K b m))

theorem asepFiniteRangeAbsoluteMaskRealExpectationEq (K:Finset Site) (b:Site) (ρ:ℝ) (F:(Site→Bool)→ℝ):
    asepFiniteRangeAbsoluteMaskRealExpectation K b ρ F=(asepFiniteRangeAbsoluteMaskExpectation K b ρ (fun η=>(F η:ℂ))).re:=by
  unfold asepFiniteRangeAbsoluteMaskRealExpectation asepFiniteRangeAbsoluteMaskExpectation
  simp only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re]

theorem asepFiniteRangeCycleInsideEnergyExpectationSplit {ι:Type*} [Fintype ι]
    (v:ι↪Site) (K:Finset Site) (hK:∀i,v i∈K) (e:ι≃ι) (ρ:ℝ) (f:(Site→Bool)→ℂ):
    letI:=asepFiniteRangeCycleOutsideSiteFintype v K
    (∑t,asepFiniteRangeAbsoluteMaskRealExpectation K (v t) ρ (asepFiniteRangeCyclePhysicalEnergyAt v e (v t) f))=
      ∑n:ASEPFiniteRangeCycleOutsideSites v K→Bool, actualBernoulliProductWeight ρ n*
        asepFiniteRangeInsideCycleMaskEnergy v e ρ (asepFiniteRangeCycleOutsideMaskLabels v K n) f:=by
  letI:=asepFiniteRangeCycleOutsideSiteFintype v K
  have H:=asepFiniteRangeCycleInsideExpectationSplit v K hK ρ (fun t η=>(asepFiniteRangeCyclePhysicalEnergyAt v e (v t) f η:ℂ))
  have Hr:=congrArg Complex.re H
  simp only [Complex.re_sum,Complex.re_ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re] at Hr
  simp_rw [asepFiniteRangeAbsoluteMaskRealExpectationEq]
  unfold asepFiniteRangeInsideCycleMaskEnergy
  simpa only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re] using Hr

theorem asepFiniteRangeCycleOutsideEnergyExpectationSplit {ι:Type*} [Fintype ι]
    (v:ι↪Site) (K:Finset Site) (b:Site) (hK:∀i,v i∈K) (hb:¬∃i,v i=b)
    (e:ι≃ι) (ρ:ℝ) (f:(Site→Bool)→ℂ):
    letI:=asepFiniteRangeCycleOutsideSiteFintype v (K.erase b)
    asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b f)=
      ∑n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool,actualBernoulliProductWeight ρ n*
        asepFiniteRangeOutsideCycleMaskEnergy v e ρ (asepFiniteRangeCycleOutsideTaggedLabels v K b n) b f:=by
  letI:=asepFiniteRangeCycleOutsideSiteFintype v (K.erase b)
  have H:=asepFiniteRangeCycleOutsideExpectationSplit v K b hK hb ρ (fun η=>(asepFiniteRangeCyclePhysicalEnergyAt v e b f η:ℂ))
  have Hr:=congrArg Complex.re H
  simp only [Complex.re_sum,Complex.re_ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re] at Hr
  rw [asepFiniteRangeAbsoluteMaskRealExpectationEq]
  unfold asepFiniteRangeOutsideCycleMaskEnergy
  simpa only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re] using Hr

theorem asepFiniteRangeCycleExpectationSector {ι:Type*} [Fintype ι] (e:ι≃ι):
    ∃C:ℝ,0≤C∧
      (∀(v:ι↪Site) (K:Finset Site) (hK:∀i,v i∈K) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (f g:(Site→Bool)→ℂ),
      ‖∑t,asepFiniteRangeAbsoluteMaskExpectation K (v t) ρ (asepFiniteRangeCyclePhysicalPairAt v e (v t) f g)‖≤
        C*Real.sqrt (∑t,asepFiniteRangeAbsoluteMaskRealExpectation K (v t) ρ (asepFiniteRangeCyclePhysicalEnergyAt v e (v t) f))*
          Real.sqrt (∑t,asepFiniteRangeAbsoluteMaskRealExpectation K (v t) ρ (asepFiniteRangeCyclePhysicalEnergyAt v e (v t) g)))∧
      (∀(v:ι↪Site) (K:Finset Site) (b:Site) (hK:∀i,v i∈K) (hb:¬∃i,v i=b) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (f g:(Site→Bool)→ℂ),
      ‖asepFiniteRangeAbsoluteMaskExpectation K b ρ (asepFiniteRangeCyclePhysicalPairAt v e b f g)‖≤
        C*Real.sqrt (asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b f))*
          Real.sqrt (asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b g))):=by
  obtain ⟨C,hC,HI,HO⟩:=asepFiniteRangeCyclePhysicalMaskSector e
  refine ⟨C,hC,?_,?_⟩
  · intro v K hK ρ hρ hρ1 f g
    letI:=asepFiniteRangeCycleOutsideSiteFintype v K
    rw [asepFiniteRangeCycleInsideExpectationSplit v K hK,asepFiniteRangeCycleInsideEnergyExpectationSplit v K hK,
      asepFiniteRangeCycleInsideEnergyExpectationSplit v K hK]
    change ‖∑n:ASEPFiniteRangeCycleOutsideSites v K→Bool,(actualBernoulliProductWeight ρ n:ℂ)*
      asepFiniteRangeInsideCycleMaskPair v e ρ (asepFiniteRangeCycleOutsideMaskLabels v K n) f g‖≤_
    apply asepFiniteRangeComplexSectorWeightedFiniteSum _ _ _ _ _ _ hC
    · intro n _;exact actualPalmBernoulliWeightNonneg ρ hρ hρ1 n
    · intro n _;exact asepFiniteRangeInsideCycleMaskEnergyNonneg v e ρ hρ hρ1 _ f
    · intro n _;exact asepFiniteRangeInsideCycleMaskEnergyNonneg v e ρ hρ hρ1 _ g
    · intro n _;exact HI v ρ hρ hρ1 _ (asepFiniteRangeCycleOutsideMaskLabelsNoTag v K n) f g
  · intro v K b hK hb ρ hρ hρ1 f g
    letI:=asepFiniteRangeCycleOutsideSiteFintype v (K.erase b)
    rw [asepFiniteRangeCycleOutsideExpectationSplit v K b hK hb,asepFiniteRangeCycleOutsideEnergyExpectationSplit v K b hK hb,
      asepFiniteRangeCycleOutsideEnergyExpectationSplit v K b hK hb]
    change ‖∑n:ASEPFiniteRangeCycleOutsideSites v (K.erase b)→Bool,(actualBernoulliProductWeight ρ n:ℂ)*
      asepFiniteRangeOutsideCycleMaskPair v e ρ (asepFiniteRangeCycleOutsideTaggedLabels v K b n) b f g‖≤_
    apply asepFiniteRangeComplexSectorWeightedFiniteSum _ _ _ _ _ _ hC
    · intro n _;exact actualPalmBernoulliWeightNonneg ρ hρ hρ1 n
    · intro n _;exact asepFiniteRangeOutsideCycleMaskEnergyNonneg v e ρ hρ hρ1 _ b f
    · intro n _;exact asepFiniteRangeOutsideCycleMaskEnergyNonneg v e ρ hρ hρ1 _ b g
    · intro n _;exact HO v ρ hρ hρ1 _ b hb (asepFiniteRangeCycleOutsideTaggedLabelsTag v K b n) f g

#print axioms asepFiniteRangeCycleInsideEnergyExpectationSplit
#print axioms asepFiniteRangeCycleOutsideEnergyExpectationSplit
#print axioms asepFiniteRangeCycleExpectationSector
end
end ASEPTwoPin
