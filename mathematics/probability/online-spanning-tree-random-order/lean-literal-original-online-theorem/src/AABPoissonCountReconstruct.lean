import AABPoissonRepairWindow
import Mathlib.MeasureTheory.Constructions.Polish.Basic
open MeasureTheory ProbabilityTheory Set Function Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

abbrev FiniteBoolQuery := List (ℕ × Bool)

def finiteBoolQuerySet {X : Type*} (code : X → ℕ → Bool) (q : FiniteBoolQuery) : Set X :=
  {x | ∀ a∈q,code x a.1 = a.2}

theorem finiteBoolQuerySet_measurable {X : Type*} [MeasurableSpace X]
    {code : X → ℕ → Bool} (hc : Measurable code) (q : FiniteBoolQuery) :
    MeasurableSet (finiteBoolQuerySet code q) := by
  induction q with
  | nil => simpa [finiteBoolQuerySet] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set X))
  | cons a q ih =>
    have E : finiteBoolQuerySet code (a::q) =
        {x : X | code x a.1 = a.2} ∩ finiteBoolQuerySet code q := by
      ext x
      simp [finiteBoolQuerySet,List.mem_cons,or_imp, forall_and]
    rw [E]
    exact ((measurableSet_singleton a.2).preimage ((measurable_pi_apply a.1).comp hc)).inter ih

theorem finiteBoolQuery_isolates {X : Type*} {code : X → ℕ → Bool} (hc : Injective code)
    (s : Finset X) (x : X) :
    ∃ q : FiniteBoolQuery, x∈finiteBoolQuerySet code q ∧
      ∀ y∈s, y∈finiteBoolQuerySet code q → y=x := by
  have hd (y : X) (hy : y≠x) : ∃ j, code y j ≠ code x j := by
    by_contra! H
    exact hy (hc (funext H))
  let j (y : X) := if h : y≠x then (hd y h).choose else 0
  let q := (s.toList.map (fun y => (j y,code x (j y))))
  refine ⟨q,?_,?_⟩
  · intro a ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    rfl
  · intro y hy hq
    by_contra H
    have HH : (j y, code x (j y)) ∈ q := List.mem_map.mpr ⟨y,Finset.mem_toList.mpr hy,rfl⟩
    exact (hd y H).choose_spec (by simpa [j,H] using hq _ HH)

def orderedClockSamples {X : Type*} (c : X → ℝ) (m : ℕ) : Set (Fin m → X) :=
  {p | StrictMono (c ∘ p)}

theorem orderedClockSamples_measurable {X : Type*} [MeasurableSpace X]
    {c : X→ℝ} (hc : Measurable c) (m : ℕ) : MeasurableSet (orderedClockSamples c m) := by
  have E : orderedClockSamples c m = ⋂ i : Fin m, ⋂ j : Fin m, if i<j then
      {p | c (p i) < c (p j)} else Set.univ := by
    ext p
    simp only [orderedClockSamples,Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h i j
      split
      · exact h ‹_›
      · exact Set.mem_univ _
    · intro h i j hij
      simpa [hij] using h i j
  rw [E]; apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
  split
  · exact measurableSet_lt (hc.comp (measurable_pi_apply _)) (hc.comp (measurable_pi_apply _))
  · exact MeasurableSet.univ

def orderedClockCountCode {X : Type*} (code : X→ℕ→Bool) (c : X→ℝ) (m : ℕ)
    (p : orderedClockSamples c m) (q : FiniteBoolQuery) : ℕ :=
  poissonTapeCount (finiteBoolQuerySet code q) ⟨m,p.val⟩

theorem orderedClockCountCode_injective {X : Type*} {code : X→ℕ→Bool}
    (hcode : Injective code) (c : X→ℝ) (m : ℕ) :
    Injective (orderedClockCountCode code c m) := by
  intro p q H
  have hp : StrictMono (c ∘ p.val) := p.property
  have hq : StrictMono (c ∘ q.val) := q.property
  have hmem (i : Fin m) : ∃ j, q.val j = p.val i := by
    let s := Finset.univ.image q.val
    obtain ⟨a,ha,has⟩ := finiteBoolQuery_isolates hcode s (p.val i)
    have hn : 0 < poissonTapeCount (finiteBoolQuerySet code a) ⟨m,p.val⟩ := by
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    have HH := congrFun H a
    change poissonTapeCount (finiteBoolQuerySet code a) ⟨m,p.val⟩ =
      poissonTapeCount (finiteBoolQuerySet code a) ⟨m,q.val⟩ at HH
    rw [HH] at hn
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hn
    exact ⟨j,has _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) (Finset.mem_filter.mp hj).2⟩
  let e : Fin m → Fin m := fun i => (hmem i).choose
  have he (i : Fin m) : q.val (e i) = p.val i := (hmem i).choose_spec
  have hs : StrictMono e := by
    intro i j hij
    apply hq.lt_iff_lt.mp
    change c (q.val (e i)) < c (q.val (e j))
    rw [he,he]
    exact hp hij
  have hId : e = id := by
    let E := hs.orderIsoOfSurjective e (Finite.surjective_of_injective hs.injective)
    have I : E = OrderIso.refl (Fin m) := Subsingleton.elim _ _
    exact congrArg (fun iso : Fin m ≃o Fin m => ⇑iso) I
  apply Subtype.ext
  funext i
  exact (by simpa [hId] using (he i).symm)

theorem orderedClockCountCode_measurableEmbedding {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {code : X→ℕ→Bool} (hcm : Measurable code) (hci : Injective code)
    {c : X→ℝ} (hc : Measurable c) (m : ℕ) :
    MeasurableEmbedding (orderedClockCountCode code c m) := by
  letI := (orderedClockSamples_measurable hc m).standardBorel
  have hm : Measurable (orderedClockCountCode code c m) :=
    measurable_pi_lambda _ fun a => (poissonTapeCount_measurable _
      (finiteBoolQuerySet_measurable hcm a)).comp
        ((poissonRectangleSigma_inclusion_measurable m).comp measurable_subtype_coe)
  exact hm.measurableEmbedding (orderedClockCountCode_injective hci c m)

def tapeCountCode {X : Type*} (code : X→ℕ→Bool) (p : PoissonRectangleSample X)
    (a : FiniteBoolQuery) : ℕ := poissonTapeCount (finiteBoolQuerySet code a) p

theorem tapeCountCode_measurable {X : Type*} [MeasurableSpace X]
    {code : X→ℕ→Bool} (hc : Measurable code) : Measurable (tapeCountCode code) :=
  measurable_pi_lambda _ fun a => poissonTapeCount_measurable _ (finiteBoolQuerySet_measurable hc a)

theorem tapeCountCode_nil {X : Type*} (code : X→ℕ→Bool) (p : PoissonRectangleSample X) :
    tapeCountCode code p [] = p.1 := by simp [tapeCountCode,finiteBoolQuerySet,poissonTapeCount]

/-- A single measurable decoder, including the variable number of points.
It is exact on every tape with strictly increasing clocks; outside that
class its value is immaterial. -/
theorem count_code_measurable_ordered_reconstruction {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {code : X→ℕ→Bool} (hcm : Measurable code) (hci : Injective code)
    {c : X→ℝ} (hc : Measurable c) :
    ∃ D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample X, Measurable D ∧
      ∀ p : PoissonRectangleSample X, StrictMono (c ∘ p.2) → D (tapeCountCode code p) = p := by
  have hE (m : ℕ) : ∃ D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample X, Measurable D ∧
      D ∘ orderedClockCountCode code c m = fun p => ⟨m,p.val⟩ :=
    (orderedClockCountCode_measurableEmbedding hcm hci hc m).exists_measurable_extend
      ((poissonRectangleSigma_inclusion_measurable m).comp measurable_subtype_coe)
      (fun _ => ⟨⟨0,Fin.elim0⟩⟩)
  choose D hD hDprop using hE
  refine ⟨fun counts => D (counts []) counts, ?_, ?_⟩
  · exact poisson_measurable_finite_choice (fun counts => counts [])
      (fun m => (measurableSet_singleton m).preimage (measurable_pi_apply [])) D hD
  · intro p hp
    dsimp only
    rw [tapeCountCode_nil]
    exact congrFun (hDprop p.1) ⟨p.2,hp⟩

theorem poissonTapeCount_perm {X : Type*} (U : Set X) {m : ℕ}
    (z : Fin m→X) (σ : Equiv.Perm (Fin m)) :
    poissonTapeCount U ⟨m,z ∘ σ⟩ = poissonTapeCount U ⟨m,z⟩ := by
  unfold poissonTapeCount
  dsimp only
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa using (Finset.mem_filter.mp hj).2⟩,σ.apply_symm_apply j⟩

theorem decoded_count_code_matches_sorted_tape {X : Type*} {code : X→ℕ→Bool} {c : X→ℝ}
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample X}
    (hD : ∀ p : PoissonRectangleSample X, StrictMono (c ∘ p.2) → D (tapeCountCode code p) = p)
    (p : PoissonRectangleSample X) (h : Injective (c ∘ p.2)) :
    D (tapeCountCode code p) = ⟨p.1,p.2 ∘ Tuple.sort (c ∘ p.2)⟩ := by
  let σ := Tuple.sort (c ∘ p.2)
  have hs : StrictMono (c ∘ (p.2 ∘ σ)) :=
    (Tuple.monotone_sort (c ∘ p.2)).strictMono_of_injective (h.comp σ.injective)
  have Hc : tapeCountCode code (⟨p.1,p.2 ∘ σ⟩ : PoissonRectangleSample X) =
      tapeCountCode code p := by
    funext a
    exact poissonTapeCount_perm _ p.2 σ
  have H := hD (⟨p.1,p.2 ∘ σ⟩ : PoissonRectangleSample X) hs
  rwa [Hc] at H

theorem measure_map_count_code_from_finite_queries {X Y J : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
    (F : X→J→ℕ) (G : Y→J→ℕ) (hf : Measurable F) (hg : Measurable G)
    (h : ∀ (d : ℕ) (u : Fin d→J),
      μ.map (fun p j => F p (u j)) = ν.map (fun p j => G p (u j))) :
    μ.map F = ν.map G := by
  let P (K : Finset J) : Measure (K → ℕ) := (μ.map F).map K.restrict
  haveI : ∀ K, IsFiniteMeasure (P K) := fun _ => Measure.isFiniteMeasure_map _ _
  apply IsProjectiveLimit.unique (P := P) (fun _ => rfl)
  intro K
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let R : (Fin (Fintype.card K) → ℕ) → (K → ℕ) := fun f k => f (e.symm k)
  have hR : Measurable R := measurable_pi_lambda _ fun k => measurable_pi_apply (e.symm k)
  have hK : Measurable (K.restrict : (J → ℕ) → (K → ℕ)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply k.val
  have hf' : Measurable (fun p (j : Fin (Fintype.card K)) => F p (e j).val) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply (e j).val).comp hf
  have hg' : Measurable (fun p (j : Fin (Fintype.card K)) => G p (e j).val) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply (e j).val).comp hg
  have E := congrArg (fun m : Measure (Fin (Fintype.card K) → ℕ) => m.map R)
    (h _ (fun j => (e j).val))
  simp only [Measure.map_map hR hf', Measure.map_map hR hg'] at E
  unfold P
  rw [Measure.map_map hK hg, Measure.map_map hK hf]
  have hRF : R ∘ (fun p j => F p (e j).val) = K.restrict ∘ F := by
    funext p k
    simp [R, Function.comp_def, Finset.restrict]
  have hRG : R ∘ (fun p j => G p (e j).val) = K.restrict ∘ G := by
    funext p k
    simp [R, Function.comp_def, Finset.restrict]
  rw [hRF,hRG] at E
  exact E.symm

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : DiscreteMeasurableSpace (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def physicalRepairCountCode {n : ℕ} (C : Finset (CompleteEdge n)) (η T : ℝ)
    (N : ℕ) (code : CheapPhysicalOffer n→ℕ→Bool) (p : UnboundedPoissonTape n)
    (q : FiniteBoolQuery) : ℕ :=
  ∑ i : Fin N, poissonTapeCount
    ((shiftedPoissonOffer i.val ⁻¹' physicalRepairWindow n C η T) ∩
    ((clockFirstPhysicalLog n η ∘ shiftedPoissonOffer i.val) ⁻¹' finiteBoolQuerySet code q)) (p i.val)

theorem physicalRepairCountCode_measurable {n : ℕ} (C : Finset (CompleteEdge n)) (η T : ℝ)
    (N : ℕ) {code : CheapPhysicalOffer n→ℕ→Bool} (hcm : Measurable code) :
    Measurable (physicalRepairCountCode C η T N code) :=
  measurable_pi_lambda _ fun q => Finset.measurable_sum _ fun i _ =>
    (poissonTapeCount_measurable _ (((shiftedOffer_measurable i.val)
      (physicalRepairWindow_meas n C η T)).inter
      (((clockFirstPhysicalLog_measurable n η).comp (shiftedOffer_measurable i.val))
        (finiteBoolQuerySet_measurable hcm q)))).comp (measurable_pi_apply i.val)

theorem physical_repair_count_reconstructed_law {n : ℕ} (hn : 2≤n) (C : Finset (CompleteEdge n))
    (hC : C.Nonempty) {η T : ℝ} (hη : 0<η) (hη1 : η≤1) (hT : 0<T) :
    ∃ (N : ℕ) (code : CheapPhysicalOffer n→ℕ→Bool) (D : (FiniteBoolQuery→ℕ)→
        PoissonRectangleSample (CheapPhysicalOffer n)), Measurable code ∧ Injective code ∧
      Measurable D ∧
      (∀ p : PoissonRectangleSample (CheapPhysicalOffer n), Injective (Prod.fst ∘ p.2) →
        D (tapeCountCode code p) = ⟨p.1,p.2 ∘ Tuple.sort (Prod.fst ∘ p.2)⟩) ∧
      (unboundedPoissonTapeLaw n hn).map (D ∘ physicalRepairCountCode C η T N code) =
        (poissonRectangleLaw ((4/(n:ℝ)*C.card*T).toNNReal)
          ((janossyTimeUniform T).prod (repairWindowMarkLaw C))).map (D ∘ tapeCountCode code) := by
  letI : StandardBorelSpace (CheapPhysicalOffer n) := inferInstance
  obtain ⟨code,hcm,hci⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α:=CheapPhysicalOffer n)
  obtain ⟨D,hDm,hD⟩ := count_code_measurable_ordered_reconstruction hcm hci
    (c:=Prod.fst) measurable_fst
  obtain ⟨N,hN⟩ := physical_repair_window_marked_Poisson_count_law hn C hC hη hη1 hT
  refine ⟨N,code,D,hcm,hci,hDm,decoded_count_code_matches_sorted_tape hD,?_⟩
  haveI := janossyTimeUniform_probability hT
  haveI := repairWindow_mark_probability C hC
  let μ := poissonRectangleLaw ((4/(n:ℝ)*C.card*T).toNNReal)
    ((janossyTimeUniform T).prod (repairWindowMarkLaw C))
  haveI : IsProbabilityMeasure μ := poissonRectangleLaw_probability _ _
  have H := measure_map_count_code_from_finite_queries μ (unboundedPoissonTapeLaw n hn)
    (tapeCountCode code) (physicalRepairCountCode C η T N code)
    (tapeCountCode_measurable hcm) (physicalRepairCountCode_measurable C η T N hcm)
    (fun d u => hN d (fun i => finiteBoolQuerySet code (u i))
      (fun i => finiteBoolQuerySet_measurable hcm (u i)))
  rw [← Measure.map_map hDm (tapeCountCode_measurable hcm),
    ← Measure.map_map hDm (physicalRepairCountCode_measurable C η T N hcm)]
  exact congrArg (fun P => P.map D) H.symm

#print axioms physical_repair_count_reconstructed_law
#print axioms decoded_count_code_matches_sorted_tape
#print axioms count_code_measurable_ordered_reconstruction
#print axioms orderedClockCountCode_measurableEmbedding
end AABFluid
