import BoseHistoryRegularity

open Set MeasureTheory
open scoped ENNReal Matrix
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000

def mergeTimeEquiv (m n : ℕ) : (Times m × Times n) ≃ᵐ Times (m+n) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => ℝ) finSumFinEquiv)

theorem measurePreserving_mergeTimes (m n : ℕ) :
    MeasurePreserving (mergeTimeEquiv m n)
      ((volume : Measure (Times m)).prod (volume : Measure (Times n))) volume := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (m+n) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ℝ))

theorem join_eq_merge (a b : BondHistory) :
    joinTimes a b = mergeTimeEquiv a.1.1 b.1.1 (a.2,b.2) := by
  funext k
  change Sum.elim a.2 b.2 (finSumFinEquiv.symm k) =
    Equiv.piCongrLeft (fun _ : Fin (a.1.1+b.1.1) => ℝ) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi (fun _ : Fin a.1.1 ⊕ Fin b.1.1 => ℝ)).symm (a.2,b.2)) k
  rw [Equiv.piCongrLeft_apply_eq_cast]
  simp only [cast_eq]
  cases h : finSumFinEquiv.symm k <;> rfl

theorem ae_join_injective (s t : MarkShape) :
    ∀ᵐ x : Times s.1 × Times t.1 ∂((volume : Measure (Times s.1)).prod
      (volume : Measure (Times t.1))),
      Function.Injective (joinTimes (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory)) := by
  have h := ae_times_injective (s.1+t.1)
  rw [← (measurePreserving_mergeTimes s.1 t.1).map_eq,
    (mergeTimeEquiv s.1 t.1).measurableEmbedding.ae_map_iff] at h
  filter_upwards [h] with x hx
  rw [join_eq_merge]
  exact hx

theorem measurable_fixed_merge_word (Q : ℕ) (β U μ J : ℝ) (s t : MarkShape)
    (p : Equiv.Perm (Fin (s.1+t.1))) :
    Measurable fun x : Times s.1 × Times t.1 =>
      pathKernel Q β U μ J (joinEventsOn (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory) p) := by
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
  simp_rw [E,pathKernel]
  apply Continuous.measurable
  unfold Matrix.trace
  apply continuous_finset_sum _
  intro i hi
  exact (continuous_marked_word Q β U μ J _ _ continuous_const _ ht _ _).matrix_elem i i

end BoseTransfer
