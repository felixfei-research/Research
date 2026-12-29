import ASEPFiniteRangeMarkedNoSimultaneousCountJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeCountIncrementSubtype (D:Finset Site) (i:{z:Site // z∈D}) (c:ASEPFiniteRangeCountRegister D):
    asepFiniteRangeCountIncrement D i.val c=Function.update c i (c i+1):=by
  unfold asepFiniteRangeCountIncrement
  rw [dif_pos i.property]

theorem asepFiniteRangeCountSingleIncrement (D:Finset Site) (c d:(ASEPFiniteRangeCountRegister D)) (h:c≤d)
    (hs:asepFiniteRangeCountTotal D d≤asepFiniteRangeCountTotal D c+1):
    d=c∨∃! i:{z:Site // z∈D},d=asepFiniteRangeCountIncrement D i.val c:=by
  by_cases hd:d=c
  · exact Or.inl hd
  · right
    have he:∃i:{z:Site // z∈D},c i<d i:=by
      by_contra! hn
      apply hd;funext i;exact le_antisymm (hn i) (h i)
    obtain ⟨i,hi⟩:=he
    let e:{z:Site // z∈D}→ℕ:=fun j=>d j-c j
    have H:∀j,c j+e j=d j:=fun j=>Nat.add_sub_of_le (h j)
    have Hsum:asepFiniteRangeCountTotal D c+∑j:{z:Site // z∈D},e j=asepFiniteRangeCountTotal D d:=by
      unfold asepFiniteRangeCountTotal
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _=>H j
    have heSum:∑j:{z:Site // z∈D},e j≤1:=by omega
    have hei:1≤e i:=by unfold e;omega
    have hsingle:e i≤∑j:{z:Site // z∈D},e j:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    have hei':e i=1:=by omega
    have hzero:∀j:{z:Site // z∈D},j≠i→e j=0:=by
      intro j hji
      have Hpair:e i+e j≤∑k:{z:Site // z∈D},e k:=by
        have hh:({i,j}:Finset {z:Site // z∈D})⊆Finset.univ:=Finset.subset_univ _
        have H:=Finset.sum_le_sum_of_subset_of_nonneg hh (fun k _ _=>Nat.zero_le (e k))
        rw [Finset.sum_insert (by simp [Ne.symm hji]),Finset.sum_singleton] at H
        exact H
      omega
    refine ⟨i,?_,?_⟩
    · funext j
      by_cases hj:j=i
      · subst j
        have H':=H i
        rw [hei'] at H'
        rw [asepFiniteRangeCountIncrementSubtype,Function.update_self];exact H'.symm
      · have H':=H j
        rw [hzero j hj,add_zero] at H'
        rw [asepFiniteRangeCountIncrementSubtype,Function.update_of_ne hj];exact H'.symm
    · intro j hj
      by_contra hji
      have H':=congrFun hj i
      rw [asepFiniteRangeCountIncrementSubtype,Function.update_of_ne (Ne.symm hji)] at H'
      omega

theorem asepFiniteRangeMarkedCountJumpExactlyOneAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃c:(ASEPFiniteRangeCountRegister D),∃u:NNReal,u<t∧
      (∀v:NNReal,u<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)∧
      ((asepFiniteRangeMarkedCountRegularization D a t=c)∨∃! i:{z:Site // z∈D},
        asepFiniteRangeMarkedCountRegularization D a t=asepFiniteRangeCountIncrement D i.val c):=by
  filter_upwards [asepFiniteRangeMarkedSingleCountJumpAE D ρ hρ hρ1 p hp] with a ha
  intro t ht
  obtain ⟨c,u,hu,hc,hmono,hs⟩:=ha t ht
  exact ⟨c,u,hu,hc,asepFiniteRangeCountSingleIncrement D c _ hmono hs⟩

#print axioms asepFiniteRangeCountIncrementSubtype
#print axioms asepFiniteRangeCountSingleIncrement
#print axioms asepFiniteRangeMarkedCountJumpExactlyOneAE
end
end ASEPTwoPin
