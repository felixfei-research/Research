import BoseChargedUncut

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Kronecker
noncomputable section
namespace BoseTransfer
open Classical

def historyEvents {n : ℕ} (s : Bool) (x : Times n) (d : Fin n → Bool) : List Event :=
  List.ofFn fun k => ⟨x k,s,d k⟩

theorem only_outgoing_join (a : BondHistory) (h : StrictMono a.2) :
    joinEventsOn emptyBoseBondHistory a (Tuple.sort (joinTimes emptyBoseBondHistory a)) =
      historyEvents false a.2 a.1.2 := by
  have ht : Function.Injective (joinTimes emptyBoseBondHistory a) := by
    unfold joinTimes
    refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
    intro u v huv
    rcases u with i|i <;> rcases v with j|j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · exact congrArg Sum.inr (h.injective huv)
  apply chronological_eq_of_same_events (joined_pairwise _ _ ht)
  · rw [historyEvents,List.pairwise_ofFn]
    exact fun _ _ hij => h hij
  · intro e
    rw [joined_membership,historyEvents,List.mem_ofFn]
    constructor
    · rintro (⟨i,_⟩ | ⟨i,hi⟩)
      · exact Fin.elim0 i
      · exact ⟨i,hi.symm⟩
    · rintro ⟨i,hi⟩
      exact Or.inr ⟨i,hi.symm⟩

theorem only_incoming_join (a : BondHistory) (h : StrictMono a.2) :
    joinEventsOn a emptyBoseBondHistory (Tuple.sort (joinTimes a emptyBoseBondHistory)) =
      historyEvents true a.2 a.1.2 := by
  have ht : Function.Injective (joinTimes a emptyBoseBondHistory) := by
    unfold joinTimes
    refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
    intro u v huv
    rcases u with i|i <;> rcases v with j|j
    · exact congrArg Sum.inl (h.injective huv)
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  apply chronological_eq_of_same_events (joined_pairwise _ _ ht)
  · rw [historyEvents,List.pairwise_ofFn]
    exact fun _ _ hij => h hij
  · intro e
    rw [joined_membership,historyEvents,List.mem_ofFn]
    constructor
    · rintro (⟨i,hi⟩ | ⟨i,_⟩)
      · exact ⟨i,hi.symm⟩
      · exact Fin.elim0 i
    · rintro ⟨i,hi⟩
      exact Or.inl ⟨i,hi.symm⟩

def pairedShiftReadout (Q : ℕ) (r : ℤ) : Mat (PairConfig Q Q) →L[ℝ] ℝ :=
  traceCLM.comp ((LinearMap.mulLeft ℝ (siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r)).toContinuousLinearMap)

theorem pairedShiftReadout_positive (Q : ℕ) (r : ℤ) (X : Mat (PairConfig Q Q))
    (hX : EntryNonneg X) : 0 ≤ pairedShiftReadout Q r X := by
  change 0 ≤ ((siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r) * X).trace
  apply Finset.sum_nonneg
  intro i _
  apply mul_entry_nonneg _ hX i i
  intro u v
  change 0 ≤ siteBoundaryShift Q r u.1 v.1 * siteBoundaryShift Q r u.2 v.2
  exact mul_nonneg (by unfold siteBoundaryShift; split <;> norm_num)
    (by unfold siteBoundaryShift; split <;> norm_num)

theorem shifted_square_as_pairWord (Q : ℕ) (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (r : ℤ) (es : List Event) :
    shiftedPathKernel Q β U μ J r es ^ 2 = pairedShiftReadout Q r (pairWord Q Q β U μ J 0 es) := by
  change ((siteBoundaryShift Q r * word Q β U μ J 0 es).trace)^2 = _
  change _ = ((siteBoundaryShift Q r ⊗ₖ siteBoundaryShift Q r) * pairWord Q Q β U μ J 0 es).trace
  rw [pow_two,← Matrix.trace_kronecker,Matrix.mul_kronecker_mul,exact_mixed_word_double _ _ _ _ _ _ hβJ]

theorem edge_bool_marked_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Mat ι)
    (B : Bool → Mat ι) (n : ℕ) (t : ℝ) (x : Times n) (d : Fin n → Bool) :
    markedTimeWord A B n t x d = edgeMarkedTimeWord A B n t x d := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [markedTimeWord,edgeMarkedTimeWord,ih]

def orientHistoryMarks {n : ℕ} (s : Bool) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  if s then Equiv.refl _ else
    Equiv.piCongrRight fun _ => ⟨Bool.not,Bool.not,fun b => Bool.not_not b,fun b => Bool.not_not b⟩

theorem history_word_pair_chronological (Q n : ℕ) (β U μ J : ℝ) (s : Bool)
    (x : Times n) (d : Fin n → Bool) :
    pairWord Q Q β U μ J 0 (historyEvents s x d) =
      edgeMarkedTimeWord (physicalA Q Q β U μ) (physicalB Q Q β J) n 1 x
        (orientHistoryMarks s d) := by
  rw [historyEvents,pairWord_abstract,abstractEventsWord_ordered,edge_bool_marked_eq]
  have h (i : Fin n) : (⟨x i,s,d i⟩ : Event).up = orientHistoryMarks s d i := by
    cases s <;> cases he : d i <;> simp [Event.up,orientHistoryMarks,he]
  exact congrArg (edgeMarkedTimeWord (physicalA Q Q β U μ) (physicalB Q Q β J) n 1 x) (funext h)

lemma endpoint_join_time_injective (a : BondHistory) (h : StrictMono a.2) (s : Bool) :
    if s then Function.Injective (joinTimes a emptyBoseBondHistory)
      else Function.Injective (joinTimes emptyBoseBondHistory a) := by
  cases s <;> simp only [Bool.false_eq_true,dif_neg,if_false,dif_pos,if_true]
  · unfold joinTimes
    refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
    intro u v huv
    rcases u with i|i <;> rcases v with j|j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · exact congrArg Sum.inr (h.injective huv)
  · unfold joinTimes
    refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
    intro u v huv
    rcases u with i|i <;> rcases v with j|j
    · exact congrArg Sum.inl (h.injective huv)
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

def cutoffEndpointKernel (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (s : Bool)
    (a : BondHistory) : ℝ :=
  if s then shiftedBondKernel Q β U μ J r a emptyBoseBondHistory
  else shiftedBondKernel Q β U μ J r emptyBoseBondHistory a

theorem cutoffEndpointKernel_eq_word (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (s : Bool) (a : BondHistory)
    (h : StrictMono a.2) :
    cutoffEndpointKernel Q β U μ J r s a =
      shiftedPathKernel Q β U μ J r (historyEvents s a.2 a.1.2) := by
  cases s
  · have ht : Function.Injective (joinTimes emptyBoseBondHistory a) := by
      simpa using endpoint_join_time_injective a h false
    simp [cutoffEndpointKernel,shiftedBondKernel,ht,only_outgoing_join a h]
  · have ht : Function.Injective (joinTimes a emptyBoseBondHistory) := by
      simpa using endpoint_join_time_injective a h true
    simp [cutoffEndpointKernel,shiftedBondKernel,ht,only_incoming_join a h]

theorem endpoint_generator (Q : ℕ) (β U μ J : ℝ) :
    physicalA Q Q β U μ + (∑ b, physicalB Q Q β J b) = (-β) • doubledH Q Q U μ (J/2) := by
  rw [Fintype.sum_bool]
  have hb (b : Bool) : physicalB Q Q β J b = (2:ℝ) • physicalB Q Q β (J/2) b := by
    rw [physicalB,physicalB,smul_smul]
    congr 1
    ring
  simp only [hb,← smul_add]
  rw [← doubledMarkSum,physical_generator]

theorem endpoint_square_actual_trace (Q : ℕ) (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (r : ℤ) (s : Bool) :
    (∫⁻ a, ENNReal.ofReal ((cutoffEndpointKernel Q β U μ J r s a)^2) ∂bondMeasure) =
      ENNReal.ofReal (pairedShiftReadout Q r (matExp ((-β) • doubledH Q Q U μ (J/2)) 1)) := by
  let f := fun a => ENNReal.ofReal ((cutoffEndpointKernel Q β U μ J r s a)^2)
  have hm' : Measurable (cutoffEndpointKernel Q β U μ J r s) := by
    have hm := actual_shifted_bond_measurable Q β U μ J r
    cases s
    · exact hm.comp (measurable_const.prodMk measurable_id)
    · exact hm.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable f := (hm'.pow_const 2).ennreal_ofReal
  change (∫⁻ a,f a ∂bondMeasure) = _
  unfold bondMeasure
  rw [lintegral_sum_measure]
  let G : (n : ℕ) → (Fin n → Bool) → ℝ≥0∞ := fun n d =>
    ∫⁻ x in timeSimplex n 1, ENNReal.ofReal (pairedShiftReadout Q r
      (edgeMarkedTimeWord (physicalA Q Q β U μ) (physicalB Q Q β J) n 1 x d))
  calc
    _ = ∑' sh : MarkShape, G sh.1 (orientHistoryMarks s sh.2) := by
      apply tsum_congr
      intro sh
      rw [lintegral_map hm (measurable_history_mk sh)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (simplex_measurable sh.1 1)] with x hx
      change ENNReal.ofReal ((cutoffEndpointKernel Q β U μ J r s ⟨sh,x⟩)^2) = _
      rw [cutoffEndpointKernel_eq_word Q β U μ J r s ⟨sh,x⟩ hx.1, shifted_square_as_pairWord Q β U μ J hβJ,
        history_word_pair_chronological]
    _ = ∑' n : ℕ, ∑ d : Fin n → Bool, G n d := by
      refine (ENNReal.tsum_sigma (fun n (d : Fin n → Bool) => G n (orientHistoryMarks s d))).trans ?_
      apply tsum_congr
      intro n
      rw [(orientHistoryMarks s).tsum_eq (G n),tsum_fintype]
    _ = _ := by
      unfold G
      rw [weighted_edgeMarked_heat_exact _ _ _ (pairedShiftReadout_positive Q r)
        (physicalA_offdiag _ _ _ _ _) (physicalB_nn _ _ _ _ hβJ),endpoint_generator]

#print axioms endpoint_square_actual_trace
#print axioms shifted_square_as_pairWord
#print axioms history_word_pair_chronological
end BoseTransfer
