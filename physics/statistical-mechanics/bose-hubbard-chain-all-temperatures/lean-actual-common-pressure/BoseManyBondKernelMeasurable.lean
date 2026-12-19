import BoseManyBondReindex
import BoseCutoffLimit

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

theorem actual_sector_kernel_measurable (Q : ℕ) (β U μ J : ℝ) (s t : MarkShape) :
    Measurable (fun x : Times s.1 × Times t.1 =>
      bondKernel Q β U μ J ⟨s,x.1⟩ ⟨t,x.2⟩) := by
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
    pathKernel Q β U μ J (joinEventsOn ⟨s,x.1⟩ ⟨t,x.2⟩ p)
  let F := fun x => ∑ p : P, (chamber p).indicator (f p) x
  have hF : Measurable F := Finset.measurable_sum _ fun p _ =>
    (measurable_fixed_merge_word Q β U μ J s t p).indicator (hm p)
  suffices he : F = (fun x : Times s.1 × Times t.1 => bondKernel Q β U μ J ⟨s,x.1⟩ ⟨t,x.2⟩) by rw [←he]; exact hF
  funext x
  let z := mergeTimeEquiv s.1 t.1 x
  have hz : joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩ = z := join_eq_merge _ _
  by_cases h : Function.Injective z
  · let p := Tuple.sort z
    have hp : x ∈ chamber p := (Tuple.monotone_sort z).strictMono_of_injective (h.comp p.injective)
    unfold F bondKernel
    rw [hz,if_pos h,Finset.sum_eq_single p,Set.indicator_of_mem hp]
    · intro q _ hq
      have hn : x ∉ chamber q := by
        intro hqx
        have hh : z ∘ q = z ∘ p := Tuple.unique_monotone hqx.monotone hp.monotone
        exact hq (Equiv.ext fun i => h (congrFun hh i))
      simp [hn]
    · simp
  · unfold F bondKernel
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

theorem actual_bond_kernel_measurable (Q : ℕ) (β U μ J : ℝ) :
    Measurable (fun x : BondHistory × BondHistory => bondKernel Q β U μ J x.1 x.2) := by
  let f := fun x : BondHistory × BondHistory => bondKernel Q β U μ J x.1 x.2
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
    ((actual_sector_kernel_measurable Q β U μ J p.1 p.2) ha)

#print axioms actual_bond_kernel_measurable
end BoseTransfer
