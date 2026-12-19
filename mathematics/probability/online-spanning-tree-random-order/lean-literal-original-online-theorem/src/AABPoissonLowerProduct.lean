import AABPoissonLowerLedger
import AABPoissonUpperValue
import AABPoissonAuxiliaryRandomization
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def physicalCountsToCode {n : ℕ} {code : CheapPhysicalOffer n → ℕ → Bool}
    (hc : Measurable code) (C : PhysicalCountQuery n → ℕ) (a : FiniteBoolQuery) : ℕ :=
  C ⟨finiteBoolQuerySet code a,finiteBoolQuerySet_measurable hc a⟩

theorem poissonPriceSplitCounts_measurable {n : ℕ} (cap : ℝ) (i : Fin 2) :
    Measurable (poissonPriceSplitCounts (n:=n) cap i) :=
  measurable_pi_lambda _ fun q =>
    (poissonTapeCount_measurable _ (q.2.property.inter
      (poissonPriceSplit_measurable _ q.1 i))).comp (measurable_pi_apply q.1)

theorem actual_lower_decoded_expensive_cheap_product {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hh1 : h≤1) (hM : 0<M)
    {code : CheapPhysicalOffer n → ℕ → Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery → ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hd : Measurable D) :
    let P := unboundedPoissonTapeLaw n hn
    let S := poissonPriceSplitCounts (M/n) 1
    let T := D ∘ physicalCountsToCode hc ∘ lowerCheapCount h M ∘ poissonPriceSplitCounts (M/n) 0
    P.map (fun p => (S p,T p)) =
      (P.map S).prod ((poissonAuxLaw n h M).map (D ∘ tapeCountCode code)) := by
  dsimp only
  let P := unboundedPoissonTapeLaw n hn
  let S := poissonPriceSplitCounts (n:=n) (M/n) 1
  let V := poissonPriceSplitCounts (n:=n) (M/n) 0
  let T := D ∘ physicalCountsToCode hc ∘ lowerCheapCount h M
  have hB : Measurable (physicalCountsToCode hc) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (⟨_,finiteBoolQuerySet_measurable hc a⟩ : PhysicalCountQuery n)
  have hT : Measurable T := hd.comp (hB.comp (lowerCheapCount_measurable h M))
  have hS : Measurable S := poissonPriceSplitCounts_measurable _ _
  have hV : Measurable V := poissonPriceSplitCounts_measurable _ _
  haveI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  have hi := (unbounded_poisson_price_split_configurations hn (M/n)).symm.comp measurable_id hT
  have E := (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable
    (hT.comp hV).aemeasurable).mp hi
  change P.map (fun p => (S p,T (V p))) = _
  refine E.trans (congrArg (Measure.prod (P.map S)) ?_)
  change P.map ((D ∘ physicalCountsToCode hc) ∘ (lowerCheapCount h M ∘ V)) = _
  rw [← Measure.map_map (hd.comp hB) ((lowerCheapCount_measurable h M).comp hV)]
  rw [actual_poisson_lower_cheap_counts_law hn hh hh1 hM, Measure.map_map (hd.comp hB)
      (measurable_pi_lambda _ fun q => poissonTapeCount_measurable _ q.property)]
  rfl

theorem lower_seeded_decoded_equals_sorted_actual {n : ℕ} (h M : ℝ)
    (p : UnboundedPoissonTape n)
    (hs : ∀ j (i : Fin (p j).1), 0<((p j).2 i).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    {code : CheapPhysicalOffer n → ℕ → Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery → ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    let T := actualCheapPastTape h M h p
    let σ := Tuple.sort (Prod.fst ∘ T.2)
    (D ∘ physicalCountsToCode hc ∘ lowerCheapCount h M ∘ poissonPriceSplitCounts (M/n) 0) p =
      ⟨T.1,T.2 ∘ σ⟩ := by
  dsimp only [Function.comp_apply]
  rw [← physicalCountConfiguration_actualCheapPastTape h M p hs]
  change D (tapeCountCode code (actualCheapPastTape h M h p)) = _
  apply decoded_count_code_matches_sorted_tape hD
  intro i j hij
  exact (Fintype.equivFin _).symm.injective (actualCheapPastAtom_distinct (h:=h) (M:=M) (t:=h) hclock hij)

theorem lowerVirtualStep_seeded_measurable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (K : ℕ) (A : PoissonCountCausalRule n)
    (s : Ω → (PoissonHistoryQuery n → ℕ)) (hs : Measurable s)
    (I : Finset (Fin k)) (z : Ω→CheapPhysicalOffer n) (x : Ω→(Fin k→CheapPhysicalOffer n))
    (b : Ω→VirtualPartition n) (hz : Measurable z) (hx : Measurable x) (hb : Measurable b) :
    Measurable (fun p => poissonVirtualStep K (lowerSeededVirtualRule A (s p)) (I.image (x p)) (b p) (z p)) := by
  let J (p : Ω) := I.filter (fun j => (x p j).1 < (z p).1)
  have hX (j : Fin k) : Measurable (fun p => x p j) := (measurable_pi_apply j).comp hx
  have hF (L : Finset (Fin k)) : MeasurableSet {p | J p=L} := by
    rw [show {p : Ω | J p=L} = ⋂ j : Fin k, {p : Ω | j∈J p ↔ j∈L} by
      ext p; simp [Finset.ext_iff]]
    apply MeasurableSet.iInter
    intro j
    have ht : MeasurableSet {p : Ω | (x p j).1 < (z p).1} :=
      measurableSet_lt (measurable_fst.comp (hX j)) (measurable_fst.comp hz)
    have hm : MeasurableSet {p : Ω | j∈J p} := by
      by_cases hi : j∈I <;> simp [J, hi, ht]
    by_cases hl : j∈L
    · simpa [hl] using hm
    · have hne : MeasurableSet {p : Ω | j∉J p} := hm.compl
      simpa only [hl,iff_false] using hne
  have hJ (p : Ω) :
      (I.image (x p)).filter (fun w => w.1<(z p).1) = (J p).image (x p) := by
    ext w
    simp only [J,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,ht⟩
      exact ⟨j,⟨hj,ht⟩,rfl⟩
    · rintro ⟨j,⟨hj,ht⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,ht⟩
  have hd (L : Finset (Fin k)) : Measurable (fun p : Ω => lowerSeededVirtualRule A (s p) (z p) (L.image (x p)) (b p)) :=
    (lowerSeededVirtualRule_joint_tape_measurable A L).comp (hs.prodMk (hz.prodMk hx))
  have hd' : Measurable (fun p : Ω => lowerSeededVirtualRule A (s p) (z p) ((J p).image (x p)) (b p)) :=
    poisson_measurable_finite_choice J hF _ hd
  have hG : Measurable (fun p : Ω => virtualMerge (b p) K ((b p) (z p).2.1.val.1) ((b p) (z p).2.1.val.2)) := by
    have hg : Measurable (fun q : VirtualPartition n × CompleteEdge n =>
        virtualMerge q.1 K (q.1 q.2.val.1) (q.1 q.2.val.2)) := measurable_of_finite _
    exact hg.comp (hb.prodMk ((measurable_fst.comp measurable_snd).comp hz))
  have hC : MeasurableSet {p : Ω | lowerSeededVirtualRule A (s p) (z p) ((J p).image (x p)) (b p)=true} :=
    (measurableSet_singleton true).preimage hd'
  unfold poissonVirtualStep
  simp_rw [hJ]
  exact hG.piecewise hC hb

theorem lowerVirtualFold_seeded_measurable {n k : ℕ} (K : ℕ) (A : PoissonCountCausalRule n)
    (I : Finset (Fin k)) (L : List (Fin k))
    (b : ((PoissonHistoryQuery n → ℕ) × (Fin k→CheapPhysicalOffer n)) → VirtualPartition n)
    (hb : Measurable b) :
    Measurable (fun p => (L.map p.2).foldl
      (poissonVirtualStep K (lowerSeededVirtualRule A p.1) (I.image p.2)) (b p)) := by
  induction L generalizing b with
  | nil => exact hb
  | cons j L ih =>
    simp only [List.map_cons,List.foldl_cons]
    exact ih _ (lowerVirtualStep_seeded_measurable K A Prod.fst measurable_fst I _ Prod.snd b
      ((measurable_pi_apply j).comp measurable_snd) measurable_snd hb)

attribute [local irreducible] lowerSeededVirtualRule actualPoissonVirtualReplay poissonVirtualStep strictMarkedHistory
theorem lowerVirtualReplay_seeded_measurable {n k : ℕ} (K : ℕ)
    (A : PoissonCountCausalRule n) :
    Measurable (fun p : (PoissonHistoryQuery n → ℕ) × (ℝ×(Fin k→CheapPhysicalOffer n)) =>
      actualPoissonVirtualReplay K (lowerSeededVirtualRule A p.1) (strictMarkedHistory Prod.fst p.2.2 p.2.1)) := by
  let X := (PoissonHistoryQuery n → ℕ) × (ℝ×(Fin k→CheapPhysicalOffer n))
  let I (p : X) := markedFirstIndices Prod.fst p.2.2 p.2.1
  let C (p : X) (i j : Fin k) := decide (poissonChronoLe (p.2.2 i) (p.2.2 j))
  let P := Finset (Fin k) × (Fin k→Fin k→Bool)
  let select (p : X) : P := (I p, C p)
  have hf (q : P) : MeasurableSet {p : X | select p=q} := by
    have hI : MeasurableSet {p : X | I p=q.1} := (poisson_first_indices_fibers_measurable q.1).preimage measurable_snd
    have hC : MeasurableSet {p : X | C p=q.2} := by
      rw [show {p : X | C p=q.2} = ⋂ i : Fin k, ⋂ j : Fin k, {p : X | C p i j=q.2 i j}
        by ext p; simp [funext_iff]]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      have hY (v : Fin k) : Measurable (fun p : X => p.2.2 v) := (measurable_pi_apply v).comp (measurable_snd.comp measurable_snd)
      have hL : MeasurableSet {p : X | poissonChronoLe (p.2.2 i) (p.2.2 j)} :=
        (poissonChronoLe_measurable_pair n).preimage ((hY i).prodMk (hY j))
      cases e : q.2 i j with
      | false =>
        have H : MeasurableSet {p : X | ¬poissonChronoLe (p.2.2 i) (p.2.2 j)} := hL.compl
        simpa [C,e] using H
      | true => simpa [C,e] using hL
    have he : {p : X | select p=q} = {p : X | I p=q.1} ∩ {p : X | C p=q.2} := by
      ext p
      rcases q with ⟨a,b⟩
      simp [select]
      exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
    rw [he]
    exact hI.inter hC
  let F (q : P) (p : X) := ((q.1.toList.mergeSort q.2).map p.2.2).foldl
    (poissonVirtualStep K (lowerSeededVirtualRule A p.1) (q.1.image p.2.2)) (initialPartition n)
  have hF (q : P) : Measurable (F q) :=
    (lowerVirtualFold_seeded_measurable K A q.1 (q.1.toList.mergeSort q.2)
      _ measurable_const).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have he (p : X) : actualPoissonVirtualReplay K (lowerSeededVirtualRule A p.1) (strictMarkedHistory Prod.fst p.2.2 p.2.1) = F (select p) p := by
    unfold F select I C actualPoissonVirtualReplay
    rw [poissonVirtual_sorted_index_list,markedFirstIndices_image]
  simp_rw [he]
  exact poisson_measurable_finite_choice select hf F hF

private theorem lowerSeededVirtualRule_partition_irrel {n : ℕ} (A : PoissonCountCausalRule n)
    (s : PoissonHistoryQuery n → ℕ) (z : CheapPhysicalOffer n)
    (H : Finset (CheapPhysicalOffer n)) (b : VirtualPartition n) :
    lowerSeededVirtualRule A s z H b = lowerSeededVirtualRule A s z H (initialPartition n) := by
  unfold lowerSeededVirtualRule
  rfl

theorem lowerPriceScore_tape_measurable {n k : ℕ} (K : ℕ) (M : ℝ)
    (A : PoissonCountCausalRule n) :
    Measurable (fun p : (PoissonHistoryQuery n → ℕ) × (CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n)) =>
      poissonPriceScore K M (lowerSeededVirtualRule A p.1) p.2.1 (strictMarkedHistory Prod.fst p.2.2 p.2.1.1)) := by
  let X := (PoissonHistoryQuery n → ℕ) × (CheapPhysicalOffer n×(Fin k→CheapPhysicalOffer n))
  let I (p : X) := markedFirstIndices Prod.fst p.2.2 p.2.1.1
  let b (p : X) := actualPoissonVirtualReplay K (lowerSeededVirtualRule A p.1) (strictMarkedHistory Prod.fst p.2.2 p.2.1.1)
  have hb : Measurable b := (lowerVirtualReplay_seeded_measurable K A).comp
    (measurable_fst.prodMk (((measurable_fst.comp measurable_fst).comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have hI (L : Finset (Fin k)) : MeasurableSet {p : X | I p=L} :=
    (poisson_first_indices_fibers_measurable L).preimage
      (((measurable_fst.comp measurable_fst).comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  have hp (L : Finset (Fin k)) : Measurable (fun p : X => lowerSeededVirtualRule A p.1 p.2.1 (L.image p.2.2) (b p)) := by
    simp_rw [lowerSeededVirtualRule_partition_irrel A _ _ _ (b _)]
    exact lowerSeededVirtualRule_joint_tape_measurable A L
  have hd := poisson_measurable_finite_choice I hI (fun L p => lowerSeededVirtualRule A p.1 p.2.1 (L.image p.2.2) (b p)) hp
  have hh : Measurable (fun p : X => lowerSeededVirtualRule A p.1 p.2.1 (strictMarkedHistory Prod.fst p.2.2 p.2.1.1) (b p)) := by
    simpa only [I,markedFirstIndices_image] using hd
  have hw : Measurable (fun p : X => p.2.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have he : Measurable (fun p : X => p.2.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hg : MeasurableSet {q : VirtualPartition n × CompleteEdge n | q.1 q.2.val.1≠q.1 q.2.val.2} :=
    (Set.to_countable _).measurableSet
  have hset : MeasurableSet {p : X | p.2.1.2.2∈Ioc 0 (M/n) ∧
      b p p.2.1.2.1.val.1 ≠ b p p.2.1.2.1.val.2 ∧ lowerSeededVirtualRule A p.1 p.2.1 (strictMarkedHistory Prod.fst p.2.2 p.2.1.1) (b p)=true} :=
    (measurableSet_Ioc.preimage hw).inter ((hg.preimage (hb.prodMk he)).inter
      ((measurableSet_singleton true).preimage hh))
  exact hw.piecewise hset measurable_const

private theorem lower_tape_length_embedding {X : Type*} [MeasurableSpace X] (k : ℕ) :
    MeasurableEmbedding (fun x : Fin k → X => (⟨k,x⟩ : PoissonRectangleSample X)) := by
  refine ⟨fun _ _ h => by cases h; rfl, poissonRectangleSigma_inclusion_measurable k, ?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet ((fun x : Fin j→X => (⟨j,x⟩ : PoissonRectangleSample X)) ⁻¹'
    ((fun x : Fin k→X => (⟨k,x⟩ : PoissonRectangleSample X)) '' s))
  by_cases h : j=k
  · subst j
    rw [Set.preimage_image_eq _ (show Function.Injective (fun x : Fin k → X =>
      (⟨k,x⟩ : PoissonRectangleSample X)) from fun _ _ h => by cases h; rfl)]
    exact hs
  · convert MeasurableSet.empty using 1
    ext a
    constructor
    · rintro ⟨b,hb,he⟩
      exact (h (congrArg Sigma.fst he).symm).elim
    · simp

theorem lowerSeededCost_joint_measurable {n : ℕ} (A : PoissonCountCausalRule n)
    (K : ℕ) (h M B : ℝ) :
    Measurable (fun p : (PoissonHistoryQuery n → ℕ) × PoissonRectangleSample (CheapPhysicalOffer n) =>
      genuinePoissonAuxCost K h M B (lowerSeededVirtualRule A p.1) p.2) := by
  let R := (PoissonHistoryQuery n → ℕ)
  let X := CheapPhysicalOffer n
  let G (p : R × PoissonRectangleSample X) :=
    genuinePoissonAuxCost K h M B (lowerSeededVirtualRule A p.1) p.2
  intro s hs
  let E (k : ℕ) : (R × (Fin k→X)) → (R × PoissonRectangleSample X) :=
    fun p => (p.1,⟨k,p.2⟩)
  have he (k : ℕ) : MeasurableEmbedding (E k) :=
    MeasurableEmbedding.id.prodMap (lower_tape_length_embedding k)
  have hm (k : ℕ) : Measurable (G ∘ E k) := by
    have hp (i : Fin k) : Measurable (fun p : R × (Fin k→X) =>
        (p.1,p.2 i,p.2)) :=
      measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_snd)
    have hG : Measurable (fun p : R × (Fin k→X) =>
        ∑ i : Fin k, poissonPriceScore K M (lowerSeededVirtualRule A p.1) (p.2 i)
          (strictMarkedHistory Prod.fst p.2 (p.2 i).1)) :=
      Finset.measurable_sum _ fun i _ => (lowerPriceScore_tape_measurable K M A).comp (hp i)
    have hR : Measurable (fun p : R × (Fin k→X) =>
        actualPoissonVirtualReplay K (lowerSeededVirtualRule A p.1) (strictMarkedHistory Prod.fst p.2 h)) :=
      (lowerVirtualReplay_seeded_measurable K A).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hΦ : Measurable (fun b : VirtualPartition n => B*((virtualComponentCount b:ℝ)-1)/n) :=
      measurable_of_finite _
    exact hG.add (hΦ.comp hR)
  have hcover : G ⁻¹' s = ⋃ k, E k '' ((G ∘ E k) ⁻¹' s) := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨p.2.1,⟨(p.1,p.2.2),hp,by cases p with | mk r a => cases a; rfl⟩⟩
    · intro hp
      obtain ⟨k,a,ha,rfl⟩ := Set.mem_iUnion.mp hp
      exact ha
  change MeasurableSet (G ⁻¹' s)
  rw [hcover]
  exact MeasurableSet.iUnion fun k => (he k).measurableSet_image.mpr ((hm k) hs)

#print axioms lowerSeededCost_joint_measurable
#print axioms actual_lower_decoded_expensive_cheap_product
#print axioms lower_seeded_decoded_equals_sorted_actual
end AABFluid
