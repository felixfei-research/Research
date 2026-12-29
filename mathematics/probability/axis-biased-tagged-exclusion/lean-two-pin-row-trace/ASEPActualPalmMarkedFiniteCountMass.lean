import ASEPActualPalmMarkedSliceMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def actualPalmCountBox (N:ℕ):Finset ActualPalmCountRegister:=
  Finset.univ.image (fun f:Fin 4→Fin N=>fun i=>(f i).val)

theorem actualPalmCountBoxMem (N:ℕ) (c:ActualPalmCountRegister):
    c∈actualPalmCountBox N↔∀i,c i<N:=by
  unfold actualPalmCountBox
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp h
    exact fun i=>(f i).2
  · intro h
    exact Finset.mem_image.mpr ⟨fun i=>⟨c i,h i⟩,Finset.mem_univ _,rfl⟩

theorem actualPalmCountBoxComplementTail (N:ℕ) (c:ActualPalmCountRegister) (hc:c∉actualPalmCountBox N):
    N≤∑i:Fin 4,c i:=by
  rw [actualPalmCountBoxMem] at hc
  push_neg at hc
  obtain ⟨i,hi⟩:=hc
  exact hi.trans (Finset.single_le_sum (fun i _=>Nat.zero_le (c i)) (Finset.mem_univ i))

theorem actualPalmMarkedCountIndicatorComplement (A:Set ActualPalmCountRegister):
    actualPalmMarkedCountIndicator A+actualPalmMarkedCountIndicator Aᶜ=actualPalmMarkedConst 1:=by
  apply Subtype.ext;apply lp.ext;funext u
  change (actualPalmMarkedCountIndicator A).1 u+(actualPalmMarkedCountIndicator Aᶜ).1 u=1
  rw [actualPalmMarkedCountIndicatorApply,actualPalmMarkedCountIndicatorApply]
  by_cases h:u.2∈A <;> simp [h]

theorem actualPalmMarkedCountIndicatorFinset (C:Finset ActualPalmCountRegister):
    (∑c∈C,actualPalmMarkedCountIndicator {c})=actualPalmMarkedCountIndicator (↑C:Set ActualPalmCountRegister):=by
  apply Subtype.ext;apply lp.ext;funext u
  rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply,actualPalmMarkedCountIndicatorApply]
  simp_rw [actualPalmMarkedCountIndicatorApply]
  simp only [Set.mem_singleton_iff,Finset.mem_coe]
  rw [Finset.sum_ite_eq]

theorem actualPalmMarkedCountMassFiniteSum (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (C:Finset ActualPalmCountRegister):
    (∑c∈C,actualPalmMarkedSliceMeasure p hp t ht u {c} univ)=actualPalmMarkedSliceMeasure p hp t ht u (↑C:Set ActualPalmCountRegister) univ:=by
  simp_rw [actualPalmMarkedSliceMass]
  rw [←ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [←Complex.re_sum]
    have he:(∑c∈C,(actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedCountIndicator {c})).1 u)=
        (actualPalmMarkedInfiniteSupSemigroup p hp t ht (∑c∈C,actualPalmMarkedCountIndicator {c})).1 u:=by
      rw [map_sum,Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
    rw [he,actualPalmMarkedCountIndicatorFinset]
  · intro c _
    apply actualPalmMarkedInfinitePositive
    intro z
    rw [actualPalmMarkedCountIndicatorApply]
    split_ifs <;> simp

theorem actualPalmMarkedCountMassComplement (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ActualPalmMarkedState) (A:Set ActualPalmCountRegister):
    actualPalmMarkedSliceMeasure p hp t ht u A univ+actualPalmMarkedSliceMeasure p hp t ht u Aᶜ univ=1:=by
  rw [actualPalmMarkedSliceMass,actualPalmMarkedSliceMass,←ENNReal.ofReal_add]
  · rw [←Complex.add_re]
    have he:(actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedCountIndicator A)).1 u+
        (actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedCountIndicator Aᶜ)).1 u=
        (actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedCountIndicator A+actualPalmMarkedCountIndicator Aᶜ)).1 u:=by
      rw [map_add];rfl
    rw [he,actualPalmMarkedCountIndicatorComplement,actualPalmMarkedInfinitePreservesConstant]
    simp
  · apply actualPalmMarkedInfinitePositive
    intro z
    rw [actualPalmMarkedCountIndicatorApply]
    split_ifs <;> simp
  · apply actualPalmMarkedInfinitePositive
    intro z
    rw [actualPalmMarkedCountIndicatorApply]
    split_ifs <;> simp

#print axioms actualPalmCountBoxMem
#print axioms actualPalmCountBoxComplementTail
#print axioms actualPalmMarkedCountIndicatorComplement
#print axioms actualPalmMarkedCountIndicatorFinset
#print axioms actualPalmMarkedCountMassFiniteSum
#print axioms actualPalmMarkedCountMassComplement
end
end ASEPTwoPin
