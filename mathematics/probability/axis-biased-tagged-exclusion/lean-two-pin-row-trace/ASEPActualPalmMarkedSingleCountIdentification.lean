import ASEPActualPalmMarkedNoSimultaneousCountJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmCountSingleIncrement (c d:ActualPalmCountRegister) (h:c≤d)
    (hs:actualPalmCountTotal d≤actualPalmCountTotal c+1):
    d=c∨∃! i:Fin 4,d=actualPalmCountIncrement i c:=by
  by_cases hd:d=c
  · exact Or.inl hd
  · right
    have he:∃i:Fin 4,c i<d i:=by
      by_contra! hn
      apply hd;funext i;exact le_antisymm (hn i) (h i)
    obtain ⟨i,hi⟩:=he
    let e:Fin 4→ℕ:=fun j=>d j-c j
    have H:∀j,c j+e j=d j:=fun j=>Nat.add_sub_of_le (h j)
    have Hsum:actualPalmCountTotal c+∑j:Fin 4,e j=actualPalmCountTotal d:=by
      unfold actualPalmCountTotal
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _=>H j
    have heSum:∑j:Fin 4,e j≤1:=by omega
    have hei:1≤e i:=by unfold e;omega
    have hsingle:e i≤∑j:Fin 4,e j:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    have hei':e i=1:=by omega
    have hzero:∀j:Fin 4,j≠i→e j=0:=by
      intro j hji
      have Hpair:e i+e j≤∑k:Fin 4,e k:=by
        have hh:({i,j}:Finset (Fin 4))⊆Finset.univ:=Finset.subset_univ _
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
        simp [actualPalmCountIncrement,H'.symm]
      · have H':=H j
        rw [hzero j hj,add_zero] at H'
        simp [actualPalmCountIncrement,hj,H']
    · intro j hj
      by_contra hji
      have H':=congrFun hj i
      simp [actualPalmCountIncrement,Ne.symm hji] at H'
      omega

theorem actualPalmMarkedCountJumpExactlyOneAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃c:ActualPalmCountRegister,∃u:NNReal,u<t∧
      (∀v:NNReal,u<v→v<t→actualPalmMarkedCountRegularization a v=c)∧
      ((actualPalmMarkedCountRegularization a t=c)∨∃! i:Fin 4,
        actualPalmMarkedCountRegularization a t=actualPalmCountIncrement i c):=by
  filter_upwards [actualPalmMarkedSingleCountJumpAE ρ hρ hρ1 p hp] with a ha
  intro t ht
  obtain ⟨c,u,hu,hc,hmono,hs⟩:=ha t ht
  exact ⟨c,u,hu,hc,actualPalmCountSingleIncrement c _ hmono hs⟩

#print axioms actualPalmCountSingleIncrement
#print axioms actualPalmMarkedCountJumpExactlyOneAE
end
end ASEPTwoPin
