import AABPoissonScoreMeasurability
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1500000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Option (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem poisson_measurable_finite_choice {P X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable P] (choice : X→P) (H : ∀ p, MeasurableSet {x | choice x=p})
    (F : P→X→Y) (hF : ∀ p, Measurable (F p)) :
    Measurable (fun x => F (choice x) x) := by
  intro s hs
  have he : (fun x => F (choice x) x) ⁻¹' s =
      ⋃ p, {x | choice x=p} ∩ (F p ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨choice x,rfl,h⟩,fun ⟨p,hp,h⟩ => hp.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun p => (H p).inter ((hF p) hs))

theorem poissonPhysicalOffer_measurable_diagonal (n : ℕ) :
    MeasurableSet {p : CheapPhysicalOffer n × CheapPhysicalOffer n | p.1=p.2} := by
  have he : {p : CheapPhysicalOffer n × CheapPhysicalOffer n | p.1=p.2} =
      {p | p.1.1=p.2.1} ∩ ({p | p.1.2.1=p.2.2.1} ∩ {p | p.1.2.2=p.2.2.2}) := by
    ext p
    simp [Prod.ext_iff]
  rw [he]
  exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_eq_fun_of_countable ((measurable_fst.comp measurable_snd).comp measurable_fst)
      ((measurable_fst.comp measurable_snd).comp measurable_snd)).inter
      (measurableSet_eq_fun ((measurable_snd.comp measurable_snd).comp measurable_fst)
        ((measurable_snd.comp measurable_snd).comp measurable_snd)))

def TapeMeasurablePoissonRule {n : ℕ} (A : PoissonVirtualRule n) : Prop :=
  ∀ k (I : Finset (Fin k)), Measurable (fun p : CheapPhysicalOffer n × ((Fin k→CheapPhysicalOffer n) × VirtualPartition n) =>
    A p.1 (I.image p.2.1) p.2.2)

theorem poissonChronoLe_measurable_pair (n : ℕ) :
    MeasurableSet {p : CheapPhysicalOffer n × CheapPhysicalOffer n | poissonChronoLe p.1 p.2} := by
  have hA : Measurable (fun p : CheapPhysicalOffer n × CheapPhysicalOffer n => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hB : Measurable (fun p : CheapPhysicalOffer n × CheapPhysicalOffer n => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hP : Measurable (fun p : CheapPhysicalOffer n × CheapPhysicalOffer n => p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hQ : Measurable (fun p : CheapPhysicalOffer n × CheapPhysicalOffer n => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hI : Measurable (fun p : CheapPhysicalOffer n × CheapPhysicalOffer n =>
      ((Fintype.equivFin (CompleteEdge n) p.1.2.1).val:ℝ)) :=
    (measurable_of_finite _ : Measurable (fun e : CompleteEdge n => ((Fintype.equivFin _ e).val:ℝ))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hJ : Measurable (fun p : CheapPhysicalOffer n × CheapPhysicalOffer n =>
      ((Fintype.equivFin (CompleteEdge n) p.2.2.1).val:ℝ)) :=
    (measurable_of_finite _ : Measurable (fun e : CompleteEdge n => ((Fintype.equivFin _ e).val:ℝ))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have he : {p : CheapPhysicalOffer n × CheapPhysicalOffer n | poissonChronoLe p.1 p.2} =
      {p | p.1.1 < p.2.1} ∪ ({p | p.1.1=p.2.1} ∩
        ({p | ((Fintype.equivFin (CompleteEdge n) p.1.2.1).val:ℝ) <
                  ((Fintype.equivFin (CompleteEdge n) p.2.2.1).val:ℝ)} ∪
        ({p | ((Fintype.equivFin (CompleteEdge n) p.1.2.1).val:ℝ) =
                  ((Fintype.equivFin (CompleteEdge n) p.2.2.1).val:ℝ)} ∩ {p | p.1.2.2 ≤ p.2.2.2}))) := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,poissonChronoLe,poissonClockKey,
      Prod.Lex.toLex_le_toLex,Nat.cast_lt,Nat.cast_inj,Fin.lt_def,Fin.ext_iff]
  rw [he]
  exact (measurableSet_lt hA hB).union
    ((measurableSet_eq_fun hA hB).inter ((measurableSet_lt hI hJ).union
      ((measurableSet_eq_fun hI hJ).inter (measurableSet_le hP hQ))))

theorem poisson_first_indices_fibers_measurable {n k : ℕ} (I : Finset (Fin k)) :
    MeasurableSet {p : ℝ × (Fin k→CheapPhysicalOffer n) | markedFirstIndices Prod.fst p.2 p.1=I} := by
  have hf (i : Fin k) : MeasurableSet {p : ℝ × (Fin k→CheapPhysicalOffer n) |
      i∈markedFirstIndices Prod.fst p.2 p.1} := by
    let f (j : Fin k) (p : ℝ × (Fin k→CheapPhysicalOffer n)) := p.2 j
    have hm j : Measurable (f j) := (measurable_pi_apply j).comp measurable_snd
    have he : {p : ℝ × (Fin k→CheapPhysicalOffer n) | i∈markedFirstIndices Prod.fst p.2 p.1} =
        {p | (f i p).1<p.1} ∩ ⋂ j : Fin k, {p | j < i → f j p≠f i p} := by
      ext p
      simp [markedFirstIndices, f]
    rw [he]
    apply (measurableSet_lt (measurable_fst.comp (hm i)) measurable_fst).inter
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j < i
    · have hne : MeasurableSet {p : ℝ × (Fin k→CheapPhysicalOffer n) | f j p≠f i p} :=
        ((poissonPhysicalOffer_measurable_diagonal n).preimage ((hm j).prodMk (hm i))).compl
      simpa only [hj,true_implies] using hne
    · simp [hj]
  rw [show {p : ℝ × (Fin k→CheapPhysicalOffer n) | markedFirstIndices Prod.fst p.2 p.1=I} =
      ⋂ j : Fin k, {p | j∈markedFirstIndices Prod.fst p.2 p.1 ↔ j∈I} by ext p; simp [Finset.ext_iff]]
  apply MeasurableSet.iInter
  intro j
  by_cases h : j∈I
  · simpa [h] using hf j
  · have hh : MeasurableSet {p : ℝ × (Fin k→CheapPhysicalOffer n) | j∉markedFirstIndices Prod.fst p.2 p.1} :=
      (hf j).compl
    simpa only [h,iff_false] using hh

theorem poissonVirtualStep_tape_measurable {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (K : ℕ) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    (I : Finset (Fin k)) (z : Ω→CheapPhysicalOffer n) (x : Ω→(Fin k→CheapPhysicalOffer n))
    (b : Ω→VirtualPartition n) (hz : Measurable z) (hx : Measurable x) (hb : Measurable b) :
    Measurable (fun p => poissonVirtualStep K A (I.image (x p)) (b p) (z p)) := by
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
  have hd (L : Finset (Fin k)) : Measurable (fun p : Ω => A (z p) (L.image (x p)) (b p)) :=
    (hA k L).comp (hz.prodMk (hx.prodMk hb))
  have hd' : Measurable (fun p : Ω => A (z p) ((J p).image (x p)) (b p)) :=
    poisson_measurable_finite_choice J hF _ hd
  have hG : Measurable (fun p : Ω => virtualMerge (b p) K ((b p) (z p).2.1.val.1) ((b p) (z p).2.1.val.2)) := by
    have hg : Measurable (fun q : VirtualPartition n × CompleteEdge n =>
        virtualMerge q.1 K (q.1 q.2.val.1) (q.1 q.2.val.2)) := measurable_of_finite _
    exact hg.comp (hb.prodMk ((measurable_fst.comp measurable_snd).comp hz))
  have hC : MeasurableSet {p : Ω | A (z p) ((J p).image (x p)) (b p)=true} :=
    (measurableSet_singleton true).preimage hd'
  unfold poissonVirtualStep
  simp_rw [hJ]
  exact hG.piecewise hC hb

theorem poissonVirtual_fold_index_list_measurable {n k : ℕ}
    (K : ℕ) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    (I : Finset (Fin k)) (L : List (Fin k)) (b : (Fin k→CheapPhysicalOffer n)→VirtualPartition n)
    (hb : Measurable b) :
    Measurable (fun x => (L.map x).foldl (poissonVirtualStep K A (I.image x)) (b x)) := by
  induction L generalizing b with
  | nil => exact hb
  | cons j L ih =>
    simp only [List.map_cons,List.foldl_cons]
    exact ih _ (poissonVirtualStep_tape_measurable K A hA I _ id b (measurable_pi_apply j) measurable_id hb)

theorem poissonVirtual_sorted_index_list {n k : ℕ} (x : Fin k→CheapPhysicalOffer n)
    (t : ℝ) :
    ((markedFirstIndices Prod.fst x t).toList.mergeSort
      (fun i j => decide (poissonChronoLe (x i) (x j)))).map x =
      poissonChronologicalOffers (strictMarkedHistory Prod.fst x t) := by
  let I := markedFirstIndices Prod.fst x t
  let cmp (i j : Fin k) := poissonChronoLe (x i) (x j)
  let L := I.toList.mergeSort (fun i j => decide (cmp i j))
  haveI : IsTotal (Fin k) cmp := ⟨fun i j => total_of poissonChronoLe (x i) (x j)⟩
  haveI : IsTrans (Fin k) cmp := ⟨fun _ _ _ h g => trans_of poissonChronoLe h g⟩
  have hp : L.Perm I.toList := List.mergeSort_perm _ _
  have hn : (L.map x).Nodup := by
    apply (List.nodup_map_iff_inj_on (l:=L) (hp.nodup_iff.mpr I.nodup_toList)).mpr
    intro i hi j hj he
    exact markedFirstIndices_inj Prod.fst x t (by simpa using hp.mem_iff.mp hi)
      (by simpa using hp.mem_iff.mp hj) he
  have ho : (L.map x).Sorted poissonChronoLe := by
    apply List.pairwise_map.mpr
    exact List.sorted_mergeSort' cmp I.toList
  have hS : (L.map x).toFinset = strictMarkedHistory Prod.fst x t := by
    rw [← markedFirstIndices_image Prod.fst x t]
    ext z
    simp [List.mem_map, hp.mem_iff, I]
  have H := (List.toFinset_sort poissonChronoLe hn).mpr ho
  rw [hS] at H
  exact H.symm

theorem actualPoissonVirtualReplay_measurable {n k : ℕ} (K : ℕ)
    (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A) :
    Measurable (fun p : ℝ×(Fin k→CheapPhysicalOffer n) =>
      actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst p.2 p.1)) := by
  let X := ℝ×(Fin k→CheapPhysicalOffer n)
  let I (p : X) := markedFirstIndices Prod.fst p.2 p.1
  let C (p : X) (i j : Fin k) := decide (poissonChronoLe (p.2 i) (p.2 j))
  let P := Finset (Fin k) × (Fin k→Fin k→Bool)
  let select (p : X) : P := (I p, C p)
  have hf (q : P) : MeasurableSet {p : X | select p=q} := by
    have hI : MeasurableSet {p : X | I p=q.1} := poisson_first_indices_fibers_measurable q.1
    have hC : MeasurableSet {p : X | C p=q.2} := by
      rw [show {p : X | C p=q.2} = ⋂ i : Fin k, ⋂ j : Fin k, {p : X | C p i j=q.2 i j}
        by ext p; simp [funext_iff]]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      have hY (v : Fin k) : Measurable (fun p : X => p.2 v) := (measurable_pi_apply v).comp measurable_snd
      have hL : MeasurableSet {p : X | poissonChronoLe (p.2 i) (p.2 j)} :=
        (poissonChronoLe_measurable_pair n).preimage ((hY i).prodMk (hY j))
      cases e : q.2 i j with
      | false =>
        have H : MeasurableSet {p : X | ¬poissonChronoLe (p.2 i) (p.2 j)} := hL.compl
        simpa [C,e] using H
      | true => simpa [C,e] using hL
    have he : {p : X | select p=q} = {p : X | I p=q.1} ∩ {p : X | C p=q.2} := by
      ext p
      rcases q with ⟨a,b⟩
      simp [select]
      exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
    rw [he]
    exact hI.inter hC
  let F (q : P) (p : X) := ((q.1.toList.mergeSort q.2).map p.2).foldl
    (poissonVirtualStep K A (q.1.image p.2)) (initialPartition n)
  have hF (q : P) : Measurable (F q) :=
    (poissonVirtual_fold_index_list_measurable K A hA q.1 (q.1.toList.mergeSort q.2)
      _ measurable_const).comp measurable_snd
  have he (p : X) : actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst p.2 p.1) = F (select p) p := by
    unfold F select I C actualPoissonVirtualReplay
    rw [poissonVirtual_sorted_index_list,markedFirstIndices_image]
  simp_rw [he]
  exact poisson_measurable_finite_choice select hf F hF

theorem poissonCoordinateScore_tape_measurable {n K k : ℕ} (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (i : Fin K) :
    Measurable (fun p : CheapPhysicalOffer n × (Fin k→CheapPhysicalOffer n) =>
      poissonCoordinateScore A i p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)) := by
  let X := CheapPhysicalOffer n × (Fin k→CheapPhysicalOffer n)
  let I (p : X) := markedFirstIndices Prod.fst p.2 p.1.1
  let b (p : X) := actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst p.2 p.1.1)
  have hb : Measurable b :=
    (actualPoissonVirtualReplay_measurable K A hA).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hI (L : Finset (Fin k)) : MeasurableSet {p : X | I p=L} :=
    (poisson_first_indices_fibers_measurable L).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let F (L : Finset (Fin k)) (p : X) := poissonVirtualStep K A (L.image p.2) (b p) p.1
  have hF (L : Finset (Fin k)) : Measurable (F L) :=
    poissonVirtualStep_tape_measurable K A hA L _ _ b measurable_fst measurable_snd hb
  have hF' : Measurable (fun p : X => F (I p) p) := poisson_measurable_finite_choice I hI F hF
  have hs : Measurable (fun p : VirtualPartition n => virtualState p K i) := measurable_of_finite _
  have he (p : X) : poissonCoordinateScore A i p.1 (strictMarkedHistory Prod.fst p.2 p.1.1) =
      virtualState (F (I p) p) K i - virtualState (b p) K i := by
    unfold poissonCoordinateScore F I b
    rw [markedFirstIndices_image]
  simp_rw [he]
  exact (hs.comp hF').sub (hs.comp hb)

theorem actualPoissonVirtual_measurable_rule_grid_error {n K : ℕ} (hn : 2≤n)
    (hK : 1≤K) {h M : ℝ} (hh : 0<h) (hM : 0<M) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) (i : Fin K) {J : ℕ} (τ : Fin J→ℝ) {ε : ℝ} (hε : 0<ε) :
    ε^2 * (poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)).real
      {s | ∃ j : Fin J, ε ≤ ‖
        virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 (τ j))) K i -
        virtualState (initialPartition n) K i -
        strictScoreCompensator (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
          Prod.fst (poissonCoordinateScore A i) (τ j) (strictMarkedHistory Prod.fst s.2 (τ j))‖}
      ≤ 2*h*M/n := by
  let ξ := cheapPhysicalClockFirstLaw n h M
  let r := cheapPoissonRate n h M
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  let g := gridRunningPoissonScore r ξ Prod.fst (poissonCoordinateScore A i) τ ε
  have hg (k : ℕ) : Measurable (fun p : CheapPhysicalOffer n × (Fin k→CheapPhysicalOffer n) =>
      g p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)) :=
    gridRunningPoissonScore_measurable r ξ Prod.fst measurable_fst (poissonPhysicalOffer_measurable_diagonal n)
      (poissonCoordinateScore A i) τ ε k (poissonCoordinateScore_tape_measurable A hA i)
  exact actualPoissonVirtual_coordinate_grid_error hn hK hh hM A i τ hε hg
    (fun k => poissonMixedScore_measurable r ξ Prod.fst measurable_fst
      (poissonPhysicalOffer_measurable_diagonal n) g k (hg k))

#print axioms actualPoissonVirtual_measurable_rule_grid_error
#print axioms actualPoissonVirtualReplay_measurable
#print axioms poissonChronoLe_measurable_pair
#print axioms poisson_first_indices_fibers_measurable
end AABFluid
