import BoseChargedOpenWord
import BoseCutoffLimit

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

theorem measurable_fixed_shifted_merge_word (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (s t : MarkShape)
    (p : Equiv.Perm (Fin (s.1+t.1))) :
    Measurable fun x : Times s.1 × Times t.1 =>
      shiftedPathKernel Q β U μ J r (joinEventsOn (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory) p) := by
  let channel (k : Fin (s.1+t.1)) :=
    (finSumFinEquiv : Fin s.1 ⊕ Fin t.1 ≃ Fin (s.1+t.1)).symm (p k)
  let time (k : Fin (s.1+t.1)) (x : Times s.1 × Times t.1) :=
    match channel k with | .inl i => x.1 i | .inr j => x.2 j
  let side (k : Fin (s.1+t.1)) :=
    match channel k with | .inl _ => true | .inr _ => false
  let mark (k : Fin (s.1+t.1)) :=
    match channel k with | .inl i => s.2 i | .inr j => t.2 j
  have ht (k : Fin (s.1+t.1)) : Continuous (time k) := by
    unfold time
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  have E (x : Times s.1 × Times t.1) :
      joinEventsOn (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory) p =
      List.ofFn (fun k => (⟨time k x,side k,mark k⟩ : Event)) := by
    unfold joinEventsOn
    congr 1
    funext k
    cases h : channel k <;> simp [time,side,mark,h,channel] at *
  simp_rw [E,shiftedPathKernel]
  apply Continuous.measurable
  unfold Matrix.trace
  apply continuous_finset_sum _
  intro i hi
  exact (continuous_const.mul (continuous_marked_word Q β U μ J _ _ continuous_const _ ht _ _)).matrix_elem i i

theorem actual_shifted_sector_measurable (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (s t : MarkShape) :
    Measurable (fun x : Times s.1 × Times t.1 =>
      shiftedBondKernel Q β U μ J r ⟨s,x.1⟩ ⟨t,x.2⟩) := by
  let P := Equiv.Perm (Fin (s.1+t.1))
  let chamber (p : P) : Set (Times s.1 × Times t.1) :=
    {x | StrictMono (mergeTimeEquiv s.1 t.1 x ∘ p)}
  have hm (p : P) : MeasurableSet (chamber p) := by
    have h : chamber p = ⋂ i : Fin (s.1+t.1), ⋂ j : Fin (s.1+t.1), ⋂ (_ : i < j),
        {x | mergeTimeEquiv s.1 t.1 x (p i) < mergeTimeEquiv s.1 t.1 x (p j)} := by
      ext x
      simp [chamber,StrictMono]
    rw [h]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
      MeasurableSet.iInter (fun _ => measurableSet_lt
       ((measurable_pi_apply (p i)).comp (mergeTimeEquiv s.1 t.1).measurable)
       ((measurable_pi_apply (p j)).comp (mergeTimeEquiv s.1 t.1).measurable))))
  let f (p : P) (x : Times s.1 × Times t.1) :=
    shiftedPathKernel Q β U μ J r (joinEventsOn ⟨s,x.1⟩ ⟨t,x.2⟩ p)
  let F := fun x => ∑ p : P, (chamber p).indicator (f p) x
  have hF : Measurable F := Finset.measurable_sum _ fun p _ =>
    (measurable_fixed_shifted_merge_word Q β U μ J r s t p).indicator (hm p)
  suffices he : F = (fun x : Times s.1 × Times t.1 => shiftedBondKernel Q β U μ J r ⟨s,x.1⟩ ⟨t,x.2⟩) by rw [←he]; exact hF
  funext x
  let z := mergeTimeEquiv s.1 t.1 x
  have hz : joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩ = z := join_eq_merge _ _
  by_cases h : Function.Injective z
  · let p := Tuple.sort z
    have hp : x ∈ chamber p := (Tuple.monotone_sort z).strictMono_of_injective (h.comp p.injective)
    unfold F shiftedBondKernel
    rw [hz,if_pos h,Finset.sum_eq_single p,Set.indicator_of_mem hp]
    · intro q _ hq
      have hn : x ∉ chamber q := by
        intro hqx
        have hh : z ∘ q = z ∘ p := Tuple.unique_monotone hqx.monotone hp.monotone
        exact hq (Equiv.ext fun i => h (congrFun hh i))
      simp [hn]
    · simp
  · unfold F shiftedBondKernel
    rw [hz,if_neg h]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hn : x ∉ chamber p := by
      intro hp
      apply h
      intro i j hij
      have he : (z ∘ p) (p.symm i) = (z ∘ p) (p.symm j) := by
        change z (p (p.symm i)) = z (p (p.symm j))
        rw [p.apply_symm_apply,p.apply_symm_apply,hij]
      exact p.symm.injective (hp.injective he)
    simp [hn]

theorem actual_shifted_bond_measurable (Q : ℕ) (β U μ J : ℝ) (r : ℤ) :
    Measurable (fun x : BondHistory × BondHistory => shiftedBondKernel Q β U μ J r x.1 x.2) := by
  let f := fun x : BondHistory × BondHistory => shiftedBondKernel Q β U μ J r x.1 x.2
  change Measurable f
  intro a ha
  have he : f ⁻¹' a = ⋃ p : MarkShape × MarkShape,
      historyPair p.1 p.2 '' {x | f (historyPair p.1 p.2 x) ∈ a} := by
    ext x
    rcases x with ⟨⟨s,u⟩,⟨t,v⟩⟩
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨(s,t),⟨(u,v),hx,rfl⟩⟩
    · intro hx
      obtain ⟨p,y,hy,hyx⟩ := mem_iUnion.mp hx
      rw [←hyx]
      exact hy
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  exact (pairEmbedding p.1 p.2).measurableSet_image.mpr
    ((actual_shifted_sector_measurable Q β U μ J r p.1 p.2) ha)

#print axioms actual_shifted_bond_measurable
end BoseTransfer
