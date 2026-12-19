import AABRepairOneChronology
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1500000

def restoreCurrentOffer (e : CompleteEdge n) (a w : ℝ) (p : RepairTape n) : RepairTape n :=
  Function.update p e (a,w)

theorem restoreCurrentOffer_measurable (e : CompleteEdge n) :
    Measurable (fun z : ℝ × RepairTape n × ℝ => restoreCurrentOffer e z.1 z.2.2 z.2.1) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i = e
  · subst i
    simpa [restoreCurrentOffer] using
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
        Measurable (fun z : ℝ × RepairTape n × ℝ => (z.1,z.2.2)))
  · simpa [restoreCurrentOffer,Function.update_of_ne h] using
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd) :
        Measurable (fun z : ℝ × RepairTape n × ℝ => z.2.1 i))

theorem restoreCurrentOffer_actual (u : RepairTape n) (e : CompleteEdge n)
    (h : Function.Injective (fun i => (u i).1)) :
    restoreCurrentOffer e (u e).1 (u e).2 (priorOffers (u e).1 u) = currentOffers (u e).1 u := by
  funext i
  by_cases he : i=e
  · subst i; simp [restoreCurrentOffer,currentOffers]
  · have hi : (u i).1 ≠ (u e).1 := fun H => he (h H)
    have hlt : (u i).1 < (u e).1 ↔ (u i).1 ≤ (u e).1 := ⟨le_of_lt,fun H => lt_of_le_of_ne H hi⟩
    simp [restoreCurrentOffer,Function.update_of_ne he,priorOffers,currentOffers,hlt]

theorem reservedRepairFlag_eq_of_offer_eq (η q : ℝ) (u v : RepairTape n)
    (e : CompleteEdge n) (he : u e = v e) (j r : ℕ) :
    reservedRepairFlag η q u e j r = reservedRepairFlag η q v e j r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp only [reservedRepairFlag,he,ih]

theorem wholeRepairFlag_causal (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (u : RepairTape n) (e : CompleteEdge n) {a : ℝ} (ha : a ≤ 1) (he : (u e).1 ≤ a) :
    wholeRepairFlag η q J K M D (currentOffers a u) e = wholeRepairFlag η q J K M D u e := by
  have h : currentOffers a u e = u e := by simp [currentOffers,he]
  have hearly := realEarlyBuy_current K M D u e ha he
  have hlate := reservedRepairFlag_eq_of_offer_eq η q _ _ e h 0 J
  simp only [wholeRepairFlag,h,hearly,hlate]

def wholeRepairBefore (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (a : ℝ) (u : RepairTape n) : List (PaidOffer (Fin n)) :=
  (prefixOfferEdges u a).map (repairPaidOffer u (wholeRepairFlag η q J K M D u))

theorem strictPrefix_current (u : RepairTape n) {a : ℝ} (ha : a ≤ 1) :
    prefixOfferEdges (currentOffers a u) a = prefixOfferEdges u a := by
  have H (e : CompleteEdge n) :
      (currentOffers a u e).1 < a ↔ (u e).1 < a := by
    by_cases h : (u e).1 ≤ a
    · simp [currentOffers,h]
    · have h2 : ¬(2:ℝ) < a := by linarith
      simp [currentOffers,h,h2,show ¬(u e).1<a from fun x => h x.le]
  have hm (e : CompleteEdge n) : e ∈ prefixOfferEdges (currentOffers a u) a ↔ e ∈ prefixOfferEdges u a := by
    simp only [mem_prefixOfferEdges,H]
  have ho' (v : RepairTape n) : (prefixOfferEdges v a).Pairwise (sortedKeyOrder v) :=
    (sortedOfferEdges_order v).filter _
  have ho : (prefixOfferEdges (currentOffers a u) a).Pairwise (sortedKeyOrder u) := by
    refine (ho' _).imp_of_mem ?_
    intro x y hx hy hxy
    have ex := ((mem_prefixOfferEdges _ _ _).mp ((hm x).mp hx)).le
    have ey := ((mem_prefixOfferEdges _ _ _).mp ((hm y).mp hy)).le
    simpa [sortedKeyOrder,offerClockKeys,currentOffers,ex,ey] using hxy
  have hn (l : List (CompleteEdge n)) (hl : l.Pairwise (sortedKeyOrder u)) : l.Nodup := by
    apply hl.imp
    intro x y h he
    subst y
    exact (lt_irrefl _) h
  exact List.Perm.eq_of_sorted (by intro i j _ _ hi hj; exact False.elim (lt_asymm hi hj))
    ho (ho' _) ((List.perm_ext_iff_of_nodup (hn _ ho) (hn _ (ho' _))).mpr hm)

theorem wholeRepairBefore_current (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (u : RepairTape n) {a : ℝ} (ha : a ≤ 1) :
    wholeRepairBefore η q J K M D a (currentOffers a u) =
      wholeRepairBefore η q J K M D a u := by
  unfold wholeRepairBefore
  rw [strictPrefix_current u ha]
  apply List.map_congr_left
  intro e he
  have h := (mem_prefixOfferEdges _ _ _).mp he
  have hue : currentOffers a u e = u e := by simp [currentOffers,h.le]
  simp [repairPaidOffer,hue,wholeRepairFlag_causal η q J K M D u e ha h.le]

#print axioms restoreCurrentOffer_actual
#print axioms wholeRepairBefore_current
