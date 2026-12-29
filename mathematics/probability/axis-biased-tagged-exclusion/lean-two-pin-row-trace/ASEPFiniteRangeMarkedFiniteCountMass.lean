import ASEPFiniteRangeMarkedSliceMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def asepFiniteRangeCountBox (D:Finset Site) (N:ℕ):Finset (ASEPFiniteRangeCountRegister D):=
  Finset.univ.image (fun f:{z:Site // z∈D}→Fin N=>fun i=>(f i).val)

theorem asepFiniteRangeCountBoxMem (D:Finset Site) (N:ℕ) (c:ASEPFiniteRangeCountRegister D):
    c∈asepFiniteRangeCountBox D N↔∀i,c i<N:=by
  unfold asepFiniteRangeCountBox
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp h
    exact fun i=>(f i).2
  · intro h
    exact Finset.mem_image.mpr ⟨fun i=>⟨c i,h i⟩,Finset.mem_univ _,rfl⟩

theorem asepFiniteRangeCountBoxComplementTail (D:Finset Site) (N:ℕ) (c:ASEPFiniteRangeCountRegister D) (hc:c∉asepFiniteRangeCountBox D N):
    N≤∑i:{z:Site // z∈D},c i:=by
  rw [asepFiniteRangeCountBoxMem] at hc
  push_neg at hc
  obtain ⟨i,hi⟩:=hc
  exact hi.trans (Finset.single_le_sum (fun i _=>Nat.zero_le (c i)) (Finset.mem_univ i))

theorem asepFiniteRangeMarkedCountIndicatorComplement (D:Finset Site) (A:Set (ASEPFiniteRangeCountRegister D)):
    asepFiniteRangeMarkedCountIndicator D A+asepFiniteRangeMarkedCountIndicator D Aᶜ=asepFiniteRangeMarkedConst D 1:=by
  apply Subtype.ext;apply lp.ext;funext u
  change (asepFiniteRangeMarkedCountIndicator D A).1 u+(asepFiniteRangeMarkedCountIndicator D Aᶜ).1 u=1
  rw [asepFiniteRangeMarkedCountIndicatorApply,asepFiniteRangeMarkedCountIndicatorApply]
  by_cases h:u.2∈A <;> simp [h]

theorem asepFiniteRangeMarkedCountIndicatorFinset (D:Finset Site) (C:Finset (ASEPFiniteRangeCountRegister D)):
    (∑c∈C,asepFiniteRangeMarkedCountIndicator D {c})=asepFiniteRangeMarkedCountIndicator D (↑C:Set (ASEPFiniteRangeCountRegister D)):=by
  apply Subtype.ext;apply lp.ext;funext u
  rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply,asepFiniteRangeMarkedCountIndicatorApply]
  simp_rw [asepFiniteRangeMarkedCountIndicatorApply]
  simp only [Set.mem_singleton_iff,Finset.mem_coe]
  rw [Finset.sum_ite_eq]

theorem asepFiniteRangeMarkedCountMassFiniteSum (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (C:Finset (ASEPFiniteRangeCountRegister D)):
    (∑c∈C,asepFiniteRangeMarkedSliceMeasure D p hp t ht u {c} univ)=asepFiniteRangeMarkedSliceMeasure D p hp t ht u (↑C:Set (ASEPFiniteRangeCountRegister D)) univ:=by
  simp_rw [asepFiniteRangeMarkedSliceMass]
  rw [←ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [←Complex.re_sum]
    have he:(∑c∈C,(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountIndicator D {c})).1 u)=
        (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (∑c∈C,asepFiniteRangeMarkedCountIndicator D {c})).1 u:=by
      rw [map_sum,Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
    rw [he,asepFiniteRangeMarkedCountIndicatorFinset]
  · intro c _
    apply asepFiniteRangeMarkedInfinitePositive
    intro z
    rw [asepFiniteRangeMarkedCountIndicatorApply]
    split_ifs <;> simp

theorem asepFiniteRangeMarkedCountMassComplement (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (A:Set (ASEPFiniteRangeCountRegister D)):
    asepFiniteRangeMarkedSliceMeasure D p hp t ht u A univ+asepFiniteRangeMarkedSliceMeasure D p hp t ht u Aᶜ univ=1:=by
  rw [asepFiniteRangeMarkedSliceMass,asepFiniteRangeMarkedSliceMass,←ENNReal.ofReal_add]
  · rw [←Complex.add_re]
    have he:(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountIndicator D A)).1 u+
        (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountIndicator D Aᶜ)).1 u=
        (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedCountIndicator D A+asepFiniteRangeMarkedCountIndicator D Aᶜ)).1 u:=by
      rw [map_add];rfl
    rw [he,asepFiniteRangeMarkedCountIndicatorComplement,asepFiniteRangeMarkedInfinitePreservesConstant]
    simp
  · apply asepFiniteRangeMarkedInfinitePositive
    intro z
    rw [asepFiniteRangeMarkedCountIndicatorApply]
    split_ifs <;> simp
  · apply asepFiniteRangeMarkedInfinitePositive
    intro z
    rw [asepFiniteRangeMarkedCountIndicatorApply]
    split_ifs <;> simp

#print axioms asepFiniteRangeCountBoxMem
#print axioms asepFiniteRangeCountBoxComplementTail
#print axioms asepFiniteRangeMarkedCountIndicatorComplement
#print axioms asepFiniteRangeMarkedCountIndicatorFinset
#print axioms asepFiniteRangeMarkedCountMassFiniteSum
#print axioms asepFiniteRangeMarkedCountMassComplement
end
end ASEPTwoPin
