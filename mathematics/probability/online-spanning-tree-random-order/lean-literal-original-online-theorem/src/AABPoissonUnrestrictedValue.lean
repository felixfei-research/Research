import AABPoissonCausalHistory
import AABPoissonComparisonCosts
import AABPoissonCanonicalRepairMarks
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1500000
open Classical

def unrestrictedDecision {n : ℕ} (h : ℝ) (A : PoissonCountCausalRule n)
    (p : UnboundedPoissonTape n) (j : ℕ) (i : Fin (p j).1) : Bool :=
  let z := shiftedPoissonOffer j ((p j).2 i)
  decide (z.1 < h) && A.accepts z p

def unrestrictedSpend {n : ℕ} (h : ℝ) (A : PoissonCountCausalRule n)
    (p : UnboundedPoissonTape n) : ℝ≥0∞ :=
  ∑' j, ∑ i : Fin (p j).1, if unrestrictedDecision h A p j i then
    ENNReal.ofReal (shiftedPoissonOffer j ((p j).2 i)).2.2 else 0

def unrestrictedNumber {n : ℕ} (h : ℝ) (A : PoissonCountCausalRule n)
    (p : UnboundedPoissonTape n) : ℝ≥0∞ :=
  ∑' j, ∑ i : Fin (p j).1, if unrestrictedDecision h A p j i then 1 else 0

def unrestrictedGraph {n : ℕ} (h : ℝ) (A : PoissonCountCausalRule n)
    (p : UnboundedPoissonTape n) : SimpleGraph (Fin n) :=
  ⨆ j, ⨆ i : Fin (p j).1, if unrestrictedDecision h A p j i then
    singletonEdge ((p j).2 i).2.1.val.1 ((p j).2 i).2.1.val.2 else ⊥

/-- Each accepted paid offer is counted, ruling out multiple purchases of one edge. -/
def unrestrictedAdmissible {n : ℕ} (hn : 2≤n) (h : ℝ) (A : PoissonCountCausalRule n) : Prop :=
  ∀ᵐ p ∂unboundedPoissonTapeLaw n hn,
    (unrestrictedGraph h A p).IsTree ∧ unrestrictedNumber h A p = ((n-1:ℕ):ℝ≥0∞)

def genuinePoissonUnrestrictedValue {n : ℕ} (hn : 2≤n) (h : ℝ) : ℝ≥0∞ :=
  ⨅ A : PoissonCountCausalRule n, ⨅ (_ : unrestrictedAdmissible hn h A),
    ∫⁻ p, unrestrictedSpend h A p ∂unboundedPoissonTapeLaw n hn

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem shiftedPoissonOffer_measurable_local {n : ℕ} (j : ℕ) :
    Measurable (shiftedPoissonOffer (n:=n) j) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_const.add (measurable_snd.comp measurable_snd)))

theorem unrestrictedSpend_measurable {n : ℕ} (hn : 2≤n) (h : ℝ) (A : PoissonCountCausalRule n) :
    Measurable (unrestrictedSpend h A) := by
  unfold unrestrictedSpend
  apply Measurable.ennreal_tsum
  intro j
  let D (k : ℕ) (p : UnboundedPoissonTape n) (v : Fin k → CheapPhysicalOffer n) :=
    ∑ i : Fin k, let z := shiftedPoissonOffer j (v i)
      if (decide (z.1 < h) && A.accepts z p) then ENNReal.ofReal z.2.2 else 0
  have hD (k : ℕ) : Measurable (fun q : (Fin k → CheapPhysicalOffer n) × UnboundedPoissonTape n =>
    D k q.2 q.1) := by
    unfold D
    apply Finset.measurable_sum
    intro i _
    let z (q : (Fin k → CheapPhysicalOffer n) × UnboundedPoissonTape n) :=
      shiftedPoissonOffer j (q.1 i)
    have hz : Measurable z := (shiftedPoissonOffer_measurable_local j).comp
      ((measurable_pi_apply i).comp measurable_fst)
    change Measurable (fun q => if (decide ((z q).1 < h) && A.accepts (z q) q.2) then
      ENNReal.ofReal (z q).2.2 else 0)
    have hs : MeasurableSet {q | (z q).1 < h ∧ A.accepts (z q) q.2 = true} :=
      (measurableSet_Iio.preimage (measurable_fst.comp hz)).inter
        (measurableSet_singleton true |>.preimage
          (A.accepts_measurable.comp (hz.prodMk measurable_snd)))
    simpa only [Bool.and_eq_true, decide_eq_true_eq,Set.mem_setOf_eq] using
      ((measurable_snd.comp (measurable_snd.comp hz)).ennreal_ofReal.piecewise hs
        (measurable_const : Measurable (fun _ => (0:ℝ≥0∞))))
  let e : CompleteEdge n := Classical.choice (Fintype.card_pos_iff.mp (completeEdge_card_pos hn))
  let sz (q : PoissonRectangleSample (CheapPhysicalOffer n)) := q.1
  have hsz : Measurable sz := by
    intro U _
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((fun _ : Fin k→CheapPhysicalOffer n => k) ⁻¹' U)
    exact measurable_const (by assumption)
  let W (k : ℕ) (q : PoissonRectangleSample (CheapPhysicalOffer n)) : Fin k→CheapPhysicalOffer n :=
    if h : q.1=k then h ▸ q.2 else fun _ => (0,e,0)
  have hW (k : ℕ) : Measurable (W k) := by
    intro U hU
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro l
    change MeasurableSet ((fun v : Fin l→CheapPhysicalOffer n => W k ⟨l,v⟩) ⁻¹' U)
    by_cases H : l=k
    · subst l
      simpa [W] using hU
    · simpa [W,H] using (measurable_const (a:=fun _ : Fin k => (0,e,0)) hU :
        MeasurableSet ((fun _ : Fin l→CheapPhysicalOffer n => fun _ : Fin k => (0,e,0)) ⁻¹' U))
  have hm : Measurable (fun p : UnboundedPoissonTape n =>
      D (sz (p j)) p (W (sz (p j)) (p j))) :=
    poisson_measurable_finite_choice (fun p : UnboundedPoissonTape n => sz (p j))
      (fun k => (measurableSet_singleton k).preimage (hsz.comp (measurable_pi_apply j)))
      (fun k p => D k p (W k (p j)))
      (fun k => (hD k).comp (((hW k).comp (measurable_pi_apply j)).prodMk measurable_id))
  convert hm using 1
  funext p
  simp [D,sz,W,unrestrictedDecision]

#print axioms unrestrictedSpend_measurable
end AABFluid
