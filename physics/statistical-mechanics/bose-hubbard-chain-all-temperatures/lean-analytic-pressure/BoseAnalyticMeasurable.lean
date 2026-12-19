import BoseAnalyticCutoffs
import BoseCutoffLimit

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

lemma complex_factor_time_continuous (Q : ℕ) (z : ComplexBondParam) (i j : SiteConfig Q) :
    Continuous (fun t : ℝ => complexSiteFactor Q z t i j) := by
  by_cases h : i=j
  · subst j
    simp only [complexSiteFactor,Matrix.diagonal_apply_eq]
    exact (Complex.continuous_ofReal.neg.mul continuous_const).cexp
  · simp only [complexSiteFactor,Matrix.diagonal_apply_ne _ h]
    exact continuous_const

lemma complex_word_clock_continuous {X : Type*} [TopologicalSpace X] (Q : ℕ) (z : ComplexBondParam)
    (t : X → ℝ) (ht : Continuous t) (n : ℕ)
    (v : Fin n → X → ℝ) (hv : ∀ k, Continuous (v k)) (side mark : Fin n → Bool)
    (i j : SiteConfig Q) :
    Continuous fun x => complexHistoryWord Q z (t x) (List.ofFn fun k => ⟨v k x,side k,mark k⟩) i j := by
  induction n generalizing t i j with
  | zero => simpa only [List.ofFn_zero,complexHistoryWord] using
      (complex_factor_time_continuous Q z i j).comp (continuous_const.sub ht)
  | succ n ih =>
    simp only [List.ofFn_succ,complexHistoryWord,Matrix.mul_apply]
    apply continuous_finset_sum
    intro k _
    apply Continuous.mul
    · apply continuous_finset_sum
      intro l _
      exact (ih (v 0) (hv 0) (fun k => v k.succ) (fun k => hv k.succ)
        (fun k => side k.succ) (fun k => mark k.succ) i l).mul
        (show Continuous (fun _ : X => complexWeightedLadder Q z (side 0 == mark 0) l k) from continuous_const)
    · exact (complex_factor_time_continuous Q z k j).comp ((hv 0).sub ht)

theorem measurable_fixed_complex_merge_word (Q : ℕ) (z : ComplexBondParam) (s t : MarkShape)
    (p : Equiv.Perm (Fin (s.1+t.1))) :
    Measurable fun x : Times s.1 × Times t.1 =>
      (complexHistoryWord Q z 0 (joinEventsOn (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory) p)).trace := by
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
  simp_rw [E]
  apply Continuous.measurable
  unfold Matrix.trace
  apply continuous_finset_sum _
  intro i hi
  exact complex_word_clock_continuous Q z (fun _ => 0) continuous_const _ time ht side mark i i

theorem actual_complex_sector_measurable (Q : ℕ) (z₀ : ComplexBondParam) (s t : MarkShape) :
    Measurable (fun x : Times s.1 × Times t.1 =>
      complexCutoffHistoryKernel Q z₀ ⟨s,x.1⟩ ⟨t,x.2⟩) := by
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
    (complexHistoryWord Q z₀ 0 (joinEventsOn ⟨s,x.1⟩ ⟨t,x.2⟩ p)).trace
  let F := fun x => ∑ p : P, (chamber p).indicator (f p) x
  have hF : Measurable F := Finset.measurable_sum _ fun p _ =>
    (measurable_fixed_complex_merge_word Q z₀ s t p).indicator (hm p)
  suffices he : F = (fun x : Times s.1 × Times t.1 => complexCutoffHistoryKernel Q z₀ ⟨s,x.1⟩ ⟨t,x.2⟩) by rw [←he]; exact hF
  funext x
  let z := mergeTimeEquiv s.1 t.1 x
  have hz : joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩ = z := join_eq_merge _ _
  by_cases h : Function.Injective z
  · let p := Tuple.sort z
    have hp : x ∈ chamber p := (Tuple.monotone_sort z).strictMono_of_injective (h.comp p.injective)
    unfold F complexCutoffHistoryKernel
    rw [hz,if_pos h,Finset.sum_eq_single p,Set.indicator_of_mem hp]
    · intro q _ hq
      have hn : x ∉ chamber q := by
        intro hqx
        have hh : z ∘ q = z ∘ p := Tuple.unique_monotone hqx.monotone hp.monotone
        exact hq (Equiv.ext fun i => h (congrFun hh i))
      simp [hn]
    · simp
  · unfold F complexCutoffHistoryKernel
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

theorem actual_complex_bond_measurable (Q : ℕ) (z₀ : ComplexBondParam) :
    Measurable (fun x : BondHistory × BondHistory => complexCutoffHistoryKernel Q z₀ x.1 x.2) := by
  let f := fun x : BondHistory × BondHistory => complexCutoffHistoryKernel Q z₀ x.1 x.2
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
    ((actual_complex_sector_measurable Q z₀ p.1 p.2) ha)

#print axioms actual_complex_bond_measurable
end BoseTransfer
