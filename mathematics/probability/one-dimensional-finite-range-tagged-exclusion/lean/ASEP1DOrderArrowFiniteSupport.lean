import ASEP1DActualAmbientArrow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderArrowShift_bound (ζ:ℤ→Bool) (u z:ℤ):
    |orderArrowShift ζ u z|≤|z|:=by
  unfold orderArrowShift
  split_ifs with hOut hEx
  · simp
  · have hx:Classical.choose hEx∈Finset.Icc (min u (u+z)) (max u (u+z)):=(Classical.choose_spec hEx).1
    rw [Finset.mem_Icc] at hx
    by_cases hz:0≤z
    · rw [abs_of_nonneg hz,abs_le];omega
    · rw [abs_of_nonpos (by omega:z≤0),abs_le];omega
  · simp
theorem orderArrowShift_support (ζ ξ:ℤ→Bool) (u z:ℤ)
    (h:∀x∈Finset.Icc (min u (u+z)) (max u (u+z)),ζ x=ξ x):
    orderArrowShift ζ u z=orderArrowShift ξ u z:=by
  unfold orderArrowShift
  by_cases hOut:0<min u (u+z)∨max u (u+z)<0
  · rw [if_pos hOut,if_pos hOut]
  · rw [if_neg hOut,if_neg hOut]
    have he:∀x,orderArrowCandidate ζ u z x↔orderArrowCandidate ξ u z x:=by
      intro x
      by_cases hx:x∈Finset.Icc (min u (u+z)) (max u (u+z))
      · have hc:orderedIntervalCount ζ 0 x=orderedIntervalCount ξ 0 x:=by
          unfold orderedIntervalCount
          apply Finset.sum_congr rfl;intro y hy
          unfold occupationInt
          have H:ζ y=ξ y:=by
            apply h
            rw [Finset.mem_Icc] at hx ⊢
            rw [Finset.mem_Ioc] at hy
            omega
          rw [H]
        have ho:ordinaryJump ζ u (u+z) x=ordinaryJump ξ u (u+z) x:=by unfold ordinaryJump;rw [h x hx]
        simp [orderArrowCandidate,hx,hc,ho]
      · simp [orderArrowCandidate,hx]
    have hEq:(fun x=>orderArrowCandidate ζ u z x)=(fun x=>orderArrowCandidate ξ u z x):=funext fun x=>propext (he x)
    exact congrArg (fun P:ℤ→Prop=>if h:∃x,P x then Classical.choose h else 0) hEq
def orderArrowReadSet (u z:ℤ) (V:Finset ℤ):Finset ℤ:=
  {u,u+z}∪(if 0<min u (u+z)∨max u (u+z)<0 then ∅ else Finset.Icc (min u (u+z)) (max u (u+z)))∪
    V.biUnion fun x=>(Finset.Icc (-|z|) |z|).image fun d=>d+unsqueeze x
theorem orderArrowUpdate_support (η ξ:ℤ→Bool) (u z:ℤ) (V:Finset ℤ)
    (h:∀x∈orderArrowReadSet u z V,palmOccupation η x=palmOccupation ξ x):
    ∀x∈V,orderArrowUpdate η u z x=orderArrowUpdate ξ u z x:=by
  have hu:palmOccupation η u=palmOccupation ξ u:=h _ (by unfold orderArrowReadSet;simp)
  have hv:palmOccupation η (u+z)=palmOccupation ξ (u+z):=h _ (by unfold orderArrowReadSet;simp)
  have hg:(palmOccupation η u=true∧palmOccupation η (u+z)=false)↔(palmOccupation ξ u=true∧palmOccupation ξ (u+z)=false):=by rw [hu,hv]
  have hs:orderArrowShift (palmOccupation η) u z=orderArrowShift (palmOccupation ξ) u z:=by
    by_cases hn:0<min u (u+z)∨max u (u+z)<0
    · unfold orderArrowShift;rw [if_pos hn,if_pos hn]
    · apply orderArrowShift_support
      intro x hx;apply h
      unfold orderArrowReadSet
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [if_neg hn];exact hx))
  intro x hx
  have hread:palmOccupation η (orderArrowShift (palmOccupation η) u z+unsqueeze x)=palmOccupation ξ (orderArrowShift (palmOccupation η) u z+unsqueeze x):=by
    apply h
    unfold orderArrowReadSet
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨x,hx,Finset.mem_image.mpr ⟨_,?_,rfl⟩⟩
    rw [Finset.mem_Icc,←abs_le]
    exact orderArrowShift_bound _ _ _
  have h0:η x=ξ x:=by
    have H:=h (unsqueeze x) (by
      unfold orderArrowReadSet
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨0,by simp,by simp⟩⟩)
    simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using H
  unfold orderArrowUpdate
  by_cases hgate:palmOccupation η u=true∧palmOccupation η (u+z)=false
  · rw [if_pos hgate,if_pos (hg.mp hgate),←hs]
    unfold ordinaryJump
    rw [hread]
  · rw [if_neg hgate,if_neg (not_congr hg |>.mp hgate)]
    exact h0
theorem orderArrowUpdate_far (η:ℤ→Bool) (u z:ℤ) (V:Finset ℤ)
    (hOut:0<min u (u+z)∨max u (u+z)<0)
    (hV:∀x∈V,unsqueeze x≠u∧unsqueeze x≠u+z):
    ∀x∈V,orderArrowUpdate η u z x=η x:=by
  intro x hx
  unfold orderArrowUpdate
  split_ifs
  · rw [orderArrowShift,if_pos hOut]
    dsimp only [zero_add]
    unfold ordinaryJump
    rw [zero_add,if_neg (hV x hx).2,if_neg (hV x hx).1]
    simp [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]
  · rfl
#print axioms orderArrowShift_bound
#print axioms orderArrowShift_support
#print axioms orderArrowUpdate_support
#print axioms orderArrowUpdate_far
end
end ASEP1D
