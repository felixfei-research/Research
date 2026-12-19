import AABPoissonHorizonOutcome
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

/-- A single independent seed and a jointly measurable decision using only the current
mark and strict count history. The seed may encode an entire random tape. -/
structure PoissonSeededCountCausalRule (R : Type*) [MeasurableSpace R] (n : ℕ) where
  decide : R × (CheapPhysicalOffer n × (PoissonHistoryQuery n → ℕ)) → Bool
  measurable_decide : Measurable decide

def PoissonSeededCountCausalRule.sectionRule {R : Type*} [MeasurableSpace R] {n : ℕ}
    (A : PoissonSeededCountCausalRule R n) (r : R) : PoissonCountCausalRule n where
  decide := fun q => A.decide (r,q)
  measurable_decide := A.measurable_decide.comp (measurable_const.prodMk measurable_id)

theorem seeded_accepts_joint_measurable {R : Type*} [MeasurableSpace R] {n : ℕ}
    (A : PoissonSeededCountCausalRule R n) :
    Measurable (fun q : R × (CheapPhysicalOffer n × UnboundedPoissonTape n) =>
      (A.sectionRule q.1).accepts q.2.1 q.2.2) := by
  exact A.measurable_decide.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (poissonStrictPastCounts_joint.comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).comp measurable_snd))))

theorem seeded_unrestrictedWeighted_measurable {R : Type*} [MeasurableSpace R] {n : ℕ} (hn : 2≤n) (h : ℝ) (A : PoissonSeededCountCausalRule R n)
    (w : CheapPhysicalOffer n → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun p : R × UnboundedPoissonTape n => unrestrictedWeighted h (A.sectionRule p.1) w p.2) := by
  unfold unrestrictedWeighted
  apply Measurable.ennreal_tsum
  intro j
  let D (k : ℕ) (p : R × UnboundedPoissonTape n) (v : Fin k → CheapPhysicalOffer n) :=
    ∑ i : Fin k, let z := shiftedPoissonOffer j (v i)
      if (decide (z.1 < h) && (A.sectionRule p.1).accepts z p.2) then w z else 0
  have hD (k : ℕ) : Measurable (fun q : (Fin k → CheapPhysicalOffer n) × (R × UnboundedPoissonTape n) =>
    D k q.2 q.1) := by
    unfold D
    apply Finset.measurable_sum
    intro i _
    let z (q : (Fin k → CheapPhysicalOffer n) × (R × UnboundedPoissonTape n)) :=
      shiftedPoissonOffer j (q.1 i)
    have hz : Measurable z := (shiftedPoissonOffer_measurable_local j).comp
      ((measurable_pi_apply i).comp measurable_fst)
    change Measurable (fun q => if (decide ((z q).1 < h) && (A.sectionRule q.2.1).accepts (z q) q.2.2) then
      w (z q) else 0)
    have hs : MeasurableSet {q | (z q).1 < h ∧ (A.sectionRule q.2.1).accepts (z q) q.2.2 = true} :=
      (measurableSet_Iio.preimage (measurable_fst.comp hz)).inter
        (measurableSet_singleton true |>.preimage
          ((seeded_accepts_joint_measurable A).comp
            ((measurable_fst.comp measurable_snd).prodMk (hz.prodMk (measurable_snd.comp measurable_snd)))))
    simpa only [Bool.and_eq_true, decide_eq_true_eq,Set.mem_setOf_eq] using
      ((hw.comp hz).piecewise hs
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
  have hm : Measurable (fun p : R × UnboundedPoissonTape n =>
      D (sz (p.2 j)) p (W (sz (p.2 j)) (p.2 j))) :=
    poisson_measurable_finite_choice (fun p : R × UnboundedPoissonTape n => sz (p.2 j))
      (fun k => (measurableSet_singleton k).preimage (hsz.comp ((measurable_pi_apply j).comp measurable_snd)))
      (fun k p => D k p (W k (p.2 j)))
      (fun k => (hD k).comp (((hW k).comp ((measurable_pi_apply j).comp measurable_snd)).prodMk measurable_id))
  convert hm using 1
  funext p
  simp [D,sz,W,unrestrictedDecision]

theorem seeded_unrestrictedNumber_measurable {R : Type*} [MeasurableSpace R] {n : ℕ} (hn : 2≤n) (h : ℝ)
    (A : PoissonSeededCountCausalRule R n) : Measurable (fun p : R × UnboundedPoissonTape n => unrestrictedNumber h (A.sectionRule p.1) p.2) :=
  seeded_unrestrictedWeighted_measurable hn h A (fun _ => 1) measurable_const

theorem seeded_unrestrictedGraph_adj_measurable {R : Type*} [MeasurableSpace R] {n : ℕ} (hn : 2≤n) (h : ℝ)
    (A : PoissonSeededCountCausalRule R n) (u v : Fin n) :
    MeasurableSet {p : R × UnboundedPoissonTape n | (unrestrictedGraph h (A.sectionRule p.1) p.2).Adj u v} := by
  let S (z : CheapPhysicalOffer n) : Prop := (singletonEdge z.2.1.val.1 z.2.1.val.2).Adj u v
  let w (z : CheapPhysicalOffer n) : ℝ≥0∞ := if S z then 1 else 0
  have hw : Measurable w :=
    ((measurable_of_finite _ : Measurable (fun e : CompleteEdge n =>
      if (singletonEdge e.val.1 e.val.2).Adj u v then (1:ℝ≥0∞) else 0)).comp
        (measurable_fst.comp measurable_snd))
  have he : {p : R × UnboundedPoissonTape n | (unrestrictedGraph h (A.sectionRule p.1) p.2).Adj u v} =
      {p : R × UnboundedPoissonTape n | 0 < unrestrictedWeighted h (A.sectionRule p.1) w p.2} := by
    ext p
    unfold unrestrictedGraph unrestrictedWeighted
    simp only [Set.mem_setOf_eq,SimpleGraph.iSup_adj]
    rw [pos_iff_ne_zero,Ne,ENNReal.tsum_eq_zero,not_forall]
    simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le _), not_forall,
      Finset.mem_univ,true_implies]
    apply exists_congr
    intro j
    apply exists_congr
    intro i
    cases H : unrestrictedDecision h (A.sectionRule p.1) p.2 j i <;> simp [H,w,S,shiftedPoissonOffer]
  rw [he]
  exact measurableSet_lt measurable_const (seeded_unrestrictedWeighted_measurable hn h A w hw)

attribute [local irreducible] unrestrictedGraph

theorem seeded_unrestrictedGraph_measurable {R : Type*} [MeasurableSpace R] {n : ℕ} (hn : 2≤n) (h : ℝ)
    (A : PoissonSeededCountCausalRule R n) : Measurable (fun p : R × UnboundedPoissonTape n => unrestrictedGraph h (A.sectionRule p.1) p.2) := by
  apply measurable_to_countable'
  intro G
  have E : (fun p : R × UnboundedPoissonTape n => unrestrictedGraph h (A.sectionRule p.1) p.2) ⁻¹' {G} = ⋂ u : Fin n, ⋂ v : Fin n,
      {p : R × UnboundedPoissonTape n | (unrestrictedGraph h (A.sectionRule p.1) p.2).Adj u v ↔ G.Adj u v} := by
    ext p
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_iInter,Set.mem_setOf_eq]
    exact ⟨fun h u v => h ▸ Iff.rfl,fun h => SimpleGraph.ext (funext fun u => funext fun v => propext (h u v))⟩
  rw [E]
  apply MeasurableSet.iInter
  intro u
  apply MeasurableSet.iInter
  intro v
  by_cases H : G.Adj u v
  · simpa [H] using seeded_unrestrictedGraph_adj_measurable hn h A u v
  · rw [show {p : R × UnboundedPoissonTape n | (unrestrictedGraph h (A.sectionRule p.1) p.2).Adj u v ↔ G.Adj u v} =
       {p : R × UnboundedPoissonTape n | (unrestrictedGraph h (A.sectionRule p.1) p.2).Adj u v}ᶜ by ext p; simp [H]]
    exact (seeded_unrestrictedGraph_adj_measurable hn h A u v).compl


def poissonSeededAdmissible {R : Type*} [MeasurableSpace R] (ρ : Measure R) {n : ℕ}
    (hn : 2≤n) (h : ℝ) (A : PoissonSeededCountCausalRule R n) : Prop :=
  ∀ᵐ p ∂ρ.prod (unboundedPoissonTapeLaw n hn),
    (unrestrictedGraph h (A.sectionRule p.1) p.2).IsTree ∧
      unrestrictedNumber h (A.sectionRule p.1) p.2 = ((n-1:ℕ):ℝ≥0∞)

def genuinePoissonSeededValue {R : Type*} [MeasurableSpace R] (ρ : Measure R) {n : ℕ}
    (hn : 2≤n) (h : ℝ) : ℝ≥0∞ :=
  ⨅ A : PoissonSeededCountCausalRule R n, ⨅ (_ : poissonSeededAdmissible ρ hn h A),
    ∫⁻ p, unrestrictedSpend h (A.sectionRule p.1) p.2 ∂ρ.prod (unboundedPoissonTapeLaw n hn)

theorem independent_seed_preserves_poisson_unrestricted_value {R : Type*} [MeasurableSpace R]
    (ρ : Measure R) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 2≤n) (h : ℝ) :
    genuinePoissonSeededValue ρ hn h = genuinePoissonUnrestrictedValue hn h := by
  let P := unboundedPoissonTapeLaw n hn
  haveI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  have h_event (A : PoissonSeededCountCausalRule R n) :
      MeasurableSet {p : R × UnboundedPoissonTape n |
        (unrestrictedGraph h (A.sectionRule p.1) p.2).IsTree ∧
        unrestrictedNumber h (A.sectionRule p.1) p.2 = ((n-1:ℕ):ℝ≥0∞)} :=
    ((Set.to_countable {g : SimpleGraph (Fin n) | g.IsTree}).measurableSet.preimage
      (seeded_unrestrictedGraph_measurable hn h A)).inter
      ((measurableSet_singleton _).preimage (seeded_unrestrictedNumber_measurable hn h A))
  have h_cost (A : PoissonSeededCountCausalRule R n) :
      Measurable (fun p : R × UnboundedPoissonTape n => unrestrictedSpend h (A.sectionRule p.1) p.2) :=
    seeded_unrestrictedWeighted_measurable hn h A (fun z => ENNReal.ofReal z.2.2)
      (measurable_snd.comp measurable_snd).ennreal_ofReal
  apply le_antisymm
  · unfold genuinePoissonUnrestrictedValue
    apply le_iInf
    intro A
    apply le_iInf
    intro ha
    let D : PoissonSeededCountCausalRule R n :=
      ⟨A.decide ∘ Prod.snd,A.measurable_decide.comp measurable_snd⟩
    have H (r : R) : D.sectionRule r = A := by cases A; rfl
    have hD : poissonSeededAdmissible ρ hn h D := by
      apply (Measure.ae_prod_iff_ae_ae (h_event D)).mpr
      exact ae_of_all ρ fun r => by simpa only [H] using ha
    unfold genuinePoissonSeededValue
    refine (iInf_le_of_le D (iInf_le _ hD)).trans_eq ?_
    rw [lintegral_prod _ (h_cost D).aemeasurable]
    simp [H]
  · unfold genuinePoissonSeededValue
    apply le_iInf
    intro A
    apply le_iInf
    intro ha
    have hD : ∀ᵐ r ∂ρ, unrestrictedAdmissible hn h (A.sectionRule r) :=
      (Measure.ae_prod_iff_ae_ae (h_event A)).mp ha
    rw [lintegral_prod _ (h_cost A).aemeasurable]
    calc
      _ = ∫⁻ (_ : R),genuinePoissonUnrestrictedValue hn h ∂ρ := by
        rw [lintegral_const,measure_univ,mul_one]
      _ ≤ _ := lintegral_mono_ae (hD.mono fun _ hr => iInf_le_of_le _ (iInf_le _ hr))

#print axioms independent_seed_preserves_poisson_unrestricted_value
#print axioms seeded_unrestrictedGraph_measurable
#print axioms seeded_unrestrictedNumber_measurable
end AABFluid
