import AABPoissonRepairFiniteDominated
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1250000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def earlyCheapRegion (n : ℕ) (h M : ℝ) : Set (CheapPhysicalOffer n) :=
  {z | z.1<h ∧ z.2.2 ∈ Ioc 0 (M/n)}

theorem earlyCheapRegion_measurable (n : ℕ) (h M : ℝ) :
    MeasurableSet (earlyCheapRegion n h M) :=
  (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_Ioc.preimage (measurable_snd.comp measurable_snd))

def earlyCheapHistoryCount {n : ℕ} (h M : ℝ) (code : CheapPhysicalOffer n→ℕ→Bool)
    (hc : Measurable code) (hist : PoissonHistoryQuery n→ℕ) (a : FiniteBoolQuery) : ℕ :=
  ∑ j : Fin (⌈M/n⌉₊+1), hist ⟨j.val,⟨shiftedPoissonOffer j.val ⁻¹'
    (earlyCheapRegion n h M ∩ finiteBoolQuerySet code a),
    shiftedOffer_measurable j.val ((earlyCheapRegion_measurable n h M).inter
      (finiteBoolQuerySet_measurable hc a))⟩⟩

theorem earlyCheapHistoryCount_measurable {n : ℕ} (h M : ℝ) {code : CheapPhysicalOffer n→ℕ→Bool}
    (hc : Measurable code) : Measurable (earlyCheapHistoryCount h M code hc) :=
  measurable_pi_lambda _ fun _ => Finset.measurable_sum _ fun _ _ => measurable_pi_apply _

def decodedCheapBuy {n : ℕ} (K : ℕ) (h M : ℝ) (A : PoissonVirtualRule n)
    (p : CheapPhysicalOffer n × PoissonRectangleSample (CheapPhysicalOffer n)) : Bool :=
  decide (p.1.1<h ∧ 0 < poissonPriceScore K M A p.1 (strictMarkedHistory Prod.fst p.2.2 p.1.1))

theorem decodedCheapBuy_measurable {n : ℕ} (K : ℕ) (h M : ℝ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) : Measurable (decodedCheapBuy K h M A) := by
  let X := PoissonRectangleSample (CheapPhysicalOffer n)
  let I (z : CheapPhysicalOffer n × X) := z.2.1
  have hI : Measurable I := by
    apply Measurable.comp _ measurable_snd
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet ((fun _ : Fin k→CheapPhysicalOffer n => k) ⁻¹' S)
    exact measurable_const hS
  have hd (k : ℕ) : Measurable (fun p : CheapPhysicalOffer n × (Fin k→CheapPhysicalOffer n) =>
      decodedCheapBuy K h M A (p.1,⟨k,p.2⟩)) := by
    have H := poissonPriceScore_tape_measurable (k:=k) K M A hA
    have hs : MeasurableSet {p : CheapPhysicalOffer n × (Fin k→CheapPhysicalOffer n) |
        p.1.1<h ∧ 0 < poissonPriceScore K M A p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const).inter
        (measurableSet_lt measurable_const H)
    convert (measurable_const (a:=true)).piecewise hs (measurable_const (a:=false)) using 1
  let E (k : ℕ) : (Fin k→CheapPhysicalOffer n) → X := fun v => ⟨k,v⟩
  have hE (k : ℕ) : MeasurableEmbedding (E k) := by
    refine ⟨fun _ _ h => by cases h; rfl,poissonRectangleSigma_inclusion_measurable k,?_⟩
    intro S hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet ((E j) ⁻¹' (E k '' S))
    by_cases hj : j=k
    · subst j
      exact (Set.preimage_image_eq _ (show Injective (E k) from fun _ _ h => by cases h; rfl)).symm ▸ hs
    · have F : E j ⁻¹' (E k '' S) = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false,Set.mem_preimage,Set.mem_image,iff_false]
        rintro ⟨y,hy,e⟩
        exact hj ((congrArg Sigma.fst e).symm)
      rw [F]
      exact MeasurableSet.empty
  have hEmb (k : ℕ) : MeasurableEmbedding (Prod.map (id : CheapPhysicalOffer n → CheapPhysicalOffer n) (E k)) := (MeasurableEmbedding.id (α:=CheapPhysicalOffer n)).prodMap (hE k)
  obtain ⟨f,hf,hEq⟩ : ∃ f : ℕ → CheapPhysicalOffer n × X → Bool,
      (∀ k,Measurable (f k)) ∧
      (∀ k, f k ∘ Prod.map (fun z : CheapPhysicalOffer n => z) (E k) =
        fun p => decodedCheapBuy K h M A (p.1,⟨k,p.2⟩)) := by
    choose f hf hEq using fun k => (hEmb k).exists_measurable_extend (hd k) (fun _ => ⟨false⟩)
    exact ⟨f,hf,hEq⟩
  have HH := poisson_measurable_finite_choice I
    (fun k => (measurableSet_singleton k).preimage hI) f hf
  convert HH using 1
  funext p
  rcases p with ⟨z,⟨k,v⟩⟩
  exact (congrFun (hEq k) (z,v)).symm

def decodedCheapGraph {n : ℕ} (K : ℕ) (h M : ℝ) (A : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) : SimpleGraph (Fin n) :=
  selectedGraph n (List.ofFn (fun i => s.2 i) |>.filter (fun z => decodedCheapBuy K h M A (z,s)) |>.map
    (fun z => z.2.1))

theorem decodedCheapGraph_measurable {n : ℕ} (K : ℕ) (h M : ℝ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) : Measurable (decodedCheapGraph K h M A) := by
  intro U hU
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  let f (v : Fin k→CheapPhysicalOffer n) : Fin k→(CompleteEdge n×Bool) :=
    fun i => ((v i).2.1,decodedCheapBuy K h M A (v i,⟨k,v⟩))
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)).prodMk
      ((decodedCheapBuy_measurable K h M A hA).comp
        ((measurable_pi_apply i).prodMk (poissonRectangleSigma_inclusion_measurable k)))
  let g (v : Fin k→(CompleteEdge n×Bool)) :=
    selectedGraph n ((List.ofFn v).filter Prod.snd |>.map Prod.fst)
  have E (v : Fin k→CheapPhysicalOffer n) :
      decodedCheapGraph K h M A ⟨k,v⟩ = g (f v) := by
    unfold decodedCheapGraph g f
    rw [show (List.ofFn (fun i => ((v i).2.1, decodedCheapBuy K h M A (v i,⟨k,v⟩)))) =
       (List.ofFn v).map (fun z => (z.2.1, decodedCheapBuy K h M A (z,⟨k,v⟩))) by rw [List.map_ofFn]; rfl]
    rw [List.filter_map,List.map_map]
    rfl
  change MeasurableSet ((fun v : Fin k→CheapPhysicalOffer n => decodedCheapGraph K h M A ⟨k,v⟩) ⁻¹' U)
  simp_rw [E]
  exact ((measurable_of_finite g).comp hf) hU

def actualCombinedPoissonRule {n : ℕ} (K : ℕ) (η M : ℝ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (code : CheapPhysicalOffer n→ℕ→Bool) (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hd : Measurable D) :
    PoissonCountCausalRule n := by
  let h := 1-η
  let E := D ∘ earlyCheapHistoryCount h M code hc
  have HE : Measurable E := hd.comp (earlyCheapHistoryCount_measurable h M hc)
  let G := decodedCheapGraph K h M A ∘ E
  have HG : Measurable G := (decodedCheapGraph_measurable K h M A hA).comp HE
  let R := physicalCausalRepairRule η code hc D hd G HG
  refine ⟨fun q => if q.1.1<h then decodedCheapBuy K h M A (q.1,E q.2) else R.decide q,?_⟩
  exact ((decodedCheapBuy_measurable K h M A hA).comp
    (measurable_fst.prodMk (HE.comp measurable_snd))).piecewise
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const) R.measurable_decide

theorem earlyCheapHistoryCount_frozen {n : ℕ} (h M : ℝ) {code : CheapPhysicalOffer n→ℕ→Bool}
    (hc : Measurable code) (p : UnboundedPoissonTape n) {t : ℝ} (ht : h≤t) :
    earlyCheapHistoryCount h M code hc (poissonStrictPastCounts t p) =
    earlyCheapHistoryCount h M code hc (poissonStrictPastCounts h p) := by
  funext a
  unfold earlyCheapHistoryCount poissonStrictPastCounts
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext z
  change (((shiftedPoissonOffer j.val z).1<h ∧ _) ∧ _ ) ∧ z.1<t ↔
    (((shiftedPoissonOffer j.val z).1<h ∧ _) ∧ _) ∧ z.1<h
  exact ⟨fun hz => ⟨hz.1,hz.1.1.1⟩,fun hz => ⟨hz.1,hz.2.trans_le ht⟩⟩

theorem actualCombinedPoissonRule_late {n : ℕ} (K : ℕ) (η M : ℝ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (code : CheapPhysicalOffer n→ℕ→Bool) (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (p : UnboundedPoissonTape n) (z : CheapPhysicalOffer n) (ht : 1-η≤z.1)
    (hties : Function.Injective (Prod.fst ∘ (@repairStrictPastAtom n η z.1 p))) :
    let E := D (earlyCheapHistoryCount (1-η) M code hc (poissonStrictPastCounts (1-η) p))
    let s := actualRepairStrictPastTape η z.1 p
    let L := List.ofFn (s.2 ∘ Tuple.sort (Prod.fst ∘ s.2))
    (actualCombinedPoissonRule K η M A hA code hc D hd).accepts z p = true ↔
      z∈physicalRepairAcceptWindow n η ∧
        repairOfferEligible ((repairChronoReplay (repairNormalizedPrice n)
          (decodedCheapGraph K (1-η) M A E) L).1) z := by
  let G := decodedCheapGraph K (1-η) M A ∘ D ∘ earlyCheapHistoryCount (1-η) M code hc
  have HG : Measurable G := (decodedCheapGraph_measurable K (1-η) M A hA).comp
    (hd.comp (earlyCheapHistoryCount_measurable (1-η) M hc))
  have HH := physicalCausalRepairRule_eventwise η p z hc D hd hD G HG hties
  dsimp only [G,Function.comp_apply] at HH
  rw [earlyCheapHistoryCount_frozen (1-η) M hc p ht] at HH
  unfold actualCombinedPoissonRule
  change ((if z.1<1-η then _ else _) = true) ↔ _
  rw [if_neg (not_lt_of_ge ht)]
  exact HH

#print axioms actualCombinedPoissonRule_late
#print axioms actualCombinedPoissonRule
end AABFluid
