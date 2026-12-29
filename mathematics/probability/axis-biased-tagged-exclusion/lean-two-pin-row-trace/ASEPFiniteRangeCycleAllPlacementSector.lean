import ASEPFiniteRangeCyclePlacementTestSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeSectorTwoGroup (A B:ℂ) (E F U W C:ℝ)
    (hC:0≤C) (hE:0≤E) (hF:0≤F) (hU:0≤U) (hW:0≤W)
    (hA:‖A‖≤C*Real.sqrt E*Real.sqrt F) (hB:‖B‖≤C*Real.sqrt U*Real.sqrt W):
    ‖A+B‖≤C*Real.sqrt (E+U)*Real.sqrt (F+W):=by
  have HH(t:Bool) (ht:t∈(Finset.univ:Finset Bool)):
      ‖(if t then A else B)‖≤C*Real.sqrt (if t then E else U)*Real.sqrt (if t then F else W):=by
    cases t
    · simpa using hB
    · simpa using hA
  have H:=asepFiniteRangeComplexSectorFiniteSum (Finset.univ:Finset Bool) (fun t=>if t then A else B)
    (fun t=>if t then E else U) (fun t=>if t then F else W) C hC
    (fun t ht=>by cases t <;> simp [hE,hU]) (fun t ht=>by cases t <;> simp [hF,hW]) HH
  simpa [Fintype.sum_bool,add_comm] using H

theorem asepFiniteRangeAbsoluteMaskRealEnergyNonneg {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (K:Finset Site) (b:Site) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (f:(Site→Bool)→ℂ):
    0≤asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b f):=by
  unfold asepFiniteRangeAbsoluteMaskRealExpectation asepFiniteRangeCyclePhysicalEnergyAt
  exact Finset.sum_nonneg fun m _=>mul_nonneg (actualPalmBernoulliWeightNonneg ρ hρ hρ1 m) (Finset.sum_nonneg fun i _=>sq_nonneg _)

theorem asepFiniteRangeCycleAllPlacementSector {ι:Type*} [Fintype ι] (e:ι≃ι):
    ∃C:ℝ,0≤C∧∀(v:ι↪Site) (K B:Finset Site) (hK:∀i,v i∈K) (hB:∀i,v i∈B)
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (f g:(Site→Bool)→ℂ),
    ‖∑b∈B,asepFiniteRangeAbsoluteMaskExpectation K b ρ (asepFiniteRangeCyclePhysicalPairAt v e b f g)‖≤
      C*Real.sqrt (∑b∈B,asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b f))*
        Real.sqrt (∑b∈B,asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b g)):=by
  obtain ⟨C,hC,HI,HO⟩:=asepFiniteRangeCycleExpectationSector e
  refine ⟨C,hC,fun v K B hK hB ρ hρ hρ1 f g=>?_⟩
  let I:=Finset.univ.image v
  have hI:I⊆B:=by intro b hb;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hb;exact hB i
  let A:=fun b=>asepFiniteRangeAbsoluteMaskExpectation K b ρ (asepFiniteRangeCyclePhysicalPairAt v e b f g)
  let E:=fun b=>asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b f)
  let F:=fun b=>asepFiniteRangeAbsoluteMaskRealExpectation K b ρ (asepFiniteRangeCyclePhysicalEnergyAt v e b g)
  have hE:∀b,0≤E b:=fun b=>asepFiniteRangeAbsoluteMaskRealEnergyNonneg v e K b ρ hρ hρ1 f
  have hF:∀b,0≤F b:=fun b=>asepFiniteRangeAbsoluteMaskRealEnergyNonneg v e K b ρ hρ hρ1 g
  have H1:‖∑b∈I,A b‖≤C*Real.sqrt (∑b∈I,E b)*Real.sqrt (∑b∈I,F b):=by
    unfold I
    simp_rw [Finset.sum_image (fun x _ y _ h=>v.injective h)]
    exact HI v K hK ρ hρ hρ1 f g
  have H2:‖∑b∈B\I,A b‖≤C*Real.sqrt (∑b∈B\I,E b)*Real.sqrt (∑b∈B\I,F b):=by
    apply asepFiniteRangeComplexSectorFiniteSum _ _ _ _ _ hC (fun b _=>hE b) (fun b _=>hF b)
    intro b hb
    have hb':¬∃i,v i=b:=by rintro ⟨i,hi⟩;exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
    exact HO v K b hK hb' ρ hρ hρ1 f g
  have H:=asepFiniteRangeSectorTwoGroup _ _ _ _ _ _ _ hC
    (Finset.sum_nonneg fun b _=>hE b) (Finset.sum_nonneg fun b _=>hF b)
    (Finset.sum_nonneg fun b _=>hE b) (Finset.sum_nonneg fun b _=>hF b) H2 H1
  rw [Finset.sum_sdiff hI,Finset.sum_sdiff hI,Finset.sum_sdiff hI] at H
  exact H

#print axioms asepFiniteRangeSectorTwoGroup
#print axioms asepFiniteRangeCycleAllPlacementSector
end
end ASEPTwoPin
