import GinibreEdgeMaxMarkGrid

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 4000000

lemma edgeGridPattern_eventually_no_mixed (points B : Set (ℝ × ℝ)) (s V t q : ℝ)
    (hB : ∀ p ∈ B, s ≤ p.2) (hfin : (points ∩ B).Finite)
    (hDistinct : Set.InjOn Prod.snd (points ∩ B)) :
    ∀ᶠ m in (atTop : Filter ℕ),
      ¬edgeGridMixedAcceptance (edgeGridPattern points B s V t q m) := by
  let I := (points ∩ B : Set (ℝ × ℝ))
  letI : Fintype I := hfin.fintype
  let v (x : I) : ℝ := x.val.2
  have hv : Function.Injective v := fun i j h => Subtype.ext (hDistinct i.property j.property h)
  let bidx (m : ℕ) (x : I) := edgeTangentialBin s m (v x)
  have hb := edgeFinite_distinct_eventually_noCollision v hv bidx
    (fun m i j h => edgeTangentialBin_width s m (v i) (v j)
      (hB i.val i.property.2) (hB j.val j.property.2) h)
  filter_upwards [hb] with m hm
  rintro ⟨j,hg,hb⟩
  obtain ⟨p,hp,hbin,hp'⟩ := (edgeGridPattern_hit_good ..).1 hg
  obtain ⟨r,hr,hbin',hr'⟩ := (edgeGridPattern_hit_bad ..).1 hb
  have he := hm (a₁ := (⟨p,hp⟩ : I)) (a₂ := (⟨r,hr⟩ : I)) (hbin.trans hbin'.symm)
  exact (not_lt_of_ge hp') (congrArg (fun x : I => x.val.1) he ▸ hr' : q < p.1)

lemma edgeGridPattern_top_some (points B : Set (ℝ × ℝ)) (hf : (points ∩ B).Finite)
    (hn : (points ∩ B).Nonempty) :
    ∃ p ∈ points ∩ B, ∀ p' ∈ points ∩ B, p'.2 ≤ p.2 := by
  obtain ⟨p,hp,hmax⟩ := hf.exists_maximalFor Prod.snd _ hn
  refine ⟨p,hp,fun p' hp' => ?_⟩
  exact le_of_not_gt (fun h => (not_lt_of_ge (hmax hp' h.le)) h)

def EdgeBoxTopReference {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (points : Ω → Set (ℝ × ℝ)) (K : ℝ → ℝ → ℂ) (a : ℝ) (B : Set (ℝ × ℝ)) : Prop :=
  (∀ S : Set (ℝ × ℝ), MeasurableSet S → S ⊆ B →
    MeasurableSet {ω | Disjoint (points ω) S} ∧
    ((ν.real {ω | Disjoint (points ω) S}:ℝ):ℂ) =
      bulkFredholmSeries (bulkHalfPlane.restrict S) (fun _ => (-1:ℂ))
      (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2)) ∧
  (∀ t q : ℝ, MeasurableSet {ω | edgeGoodTopWithin (points ω) B t q}) ∧
  ∀ᵐ ω ∂ν, ((points ω) ∩ B).Finite ∧ Set.InjOn Prod.snd ((points ω) ∩ B)

lemma edgeChart_box_good_top_measurable (n : ℕ) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) (t q : ℝ) :
    MeasurableSet {x : EdgeConfig n | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) B t q} := by
  let X (i : Fin (n+1)) (x : EdgeConfig n) := edgeChartPoint n x i
  let A (i : Fin (n+1)) :=
    {x | X i x ∈ B ∧ (X i x).2 ≤ t ∧ (X i x).1 ≤ q ∧
      ∀ j, X j x ∈ B → (X j x).2 ≤ (X i x).2}
  have he : {x : EdgeConfig n | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) B t q} =
      ⋃ i : Fin (n+1), A i := by
    ext x
    simp only [edgeGoodTopWithin,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_range,Set.mem_iUnion,A,X]
    constructor
    · rintro ⟨p,⟨⟨i,rfl⟩,hp⟩,ht,hq,hm⟩
      exact ⟨i,hp,ht,hq,fun j hj => hm _ ⟨⟨j,rfl⟩,hj⟩⟩
    · rintro ⟨i,hi,ht,hq,hm⟩
      refine ⟨_,⟨⟨i,rfl⟩,hi⟩,ht,hq,?_⟩
      rintro r ⟨⟨j,rfl⟩,hj⟩
      exact hm j hj
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  have hm (i) : Measurable (X i) := edgeChartPoint_measurable n i
  have hh : A i = (X i ⁻¹' B) ∩ {x | (X i x).2 ≤ t} ∩ {x | (X i x).1 ≤ q} ∩
    ⋂ j, ((X j ⁻¹' B)ᶜ ∪ {x | (X j x).2 ≤ (X i x).2}) := by
    ext x
    simp only [A,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iInter,
      Set.mem_union,Set.mem_compl_iff,or_iff_not_imp_left,not_not]
    tauto
  rw [hh]
  have ht : MeasurableSet {x | (X i x).2 ≤ t} :=
    measurableSet_le (measurable_snd.comp (hm i)) measurable_const
  have hq : MeasurableSet {x | (X i x).1 ≤ q} :=
    measurableSet_le (measurable_fst.comp (hm i)) measurable_const
  apply (((hm i hB).inter ht).inter hq).inter
  exact MeasurableSet.iInter (fun j => (hm j hB).compl.union
    (measurableSet_le (measurable_snd.comp (hm j)) (measurable_snd.comp (hm i))))

lemma edgePattern_acceptance_measurable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : J → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (A : Set (J → Bool)) :
    MeasurableSet {x | edgeVoidFeature E x ∈ A} := by
  have hS : {x | edgeVoidFeature E x ∈ A} =
      ⋃ w ∈ (Finset.univ.filter (fun w => w ∈ A) : Finset (J → Bool)),
        {x | edgeVoidFeature E x = w} := by
    ext x
    simp
  rw [hS]
  apply MeasurableSet.biUnion (Finset.countable_toSet _)
  intro w _
  rw [edgeVoidFeature_pattern]
  exact edgeVoidSignPattern_measurable E hE _ _

theorem edge_compact_selected_mark_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K) (hcut : EdgeCriticalDenseness P)
    (a s U V t q : ℝ) (ha : Real.sqrt 2 ≤ a) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (points : Ω → Set (ℝ × ℝ))
    (href : EdgeBoxTopReference ν points K a (edgeStripWindow s U V)) :
    Tendsto (fun n => (edgeChartProbability n a).real
      {x | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) (edgeStripWindow s U V) t q})
      atTop (𝓝 (ν.real {x | edgeGoodTopWithin (points x) (edgeStripWindow s U V) t q})) := by
  let B := edgeStripWindow s U V
  let pts (n : ℕ) (x : EdgeConfig n) := Set.range (edgeChartPoint n x)
  let J (m : ℕ) := Option (Fin (edgeTangentialBin s m V+1) × Bool)
  let Q (m : ℕ) := edgeGridQueries B s V t q m
  let E (A : (m : ℕ) → Set (J m → Bool)) (m n : ℕ) :=
    {x : EdgeConfig n | edgeGridPattern (pts n x) B s V t q m ∈ A m}
  let F (A : (m : ℕ) → Set (J m → Bool)) (m : ℕ) :=
    {x : Ω | edgeGridPattern (points x) B s V t q m ∈ A m}
  let A (m : ℕ) : Set (J m → Bool) := {p | edgeGridTopAcceptance p}
  let D (m : ℕ) : Set (J m → Bool) := {p | edgeGridMixedAcceptance p}
  let T (n : ℕ) := {x : EdgeConfig n | edgeGoodTopWithin (pts n x) B t q}
  let R := {x : Ω | edgeGoodTopWithin (points x) B t q}
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hlow (p : ℝ × ℝ) (hp : p ∈ B) : s ≤ p.2 := hp.2.1
  have hhigh (p : ℝ × ℝ) (hp : p ∈ B) : p.2 ≤ V := hp.2.2
  have hQ (m : ℕ) (i : J m) : MeasurableSet (Q m i) :=
    edgeGridQueries_measurable B hB s V t q m hlow i
  have hQB (m : ℕ) (i : J m) : Q m i ⊆ B := edgeGridQueries_subset B s V t q m i
  have hF (G : (m : ℕ) → Set (J m → Bool)) (m : ℕ) : MeasurableSet (F G m) :=
    edgePattern_acceptance_measurable (fun i : J m => {x | Disjoint (points x) (Q m i)})
      (fun i => (href.1 _ (hQ m i) (hQB m i)).1) _
  have htransfer (G : (m : ℕ) → Set (J m → Bool)) (m : ℕ) :
    Tendsto (fun n => (edgeChartProbability n a).real (E G m n)) atTop (𝓝 (ν.real (F G m))) := by
    have h := edge_compact_boolean_transfer P K H hcut a U ha (Icc s V) isCompact_Icc B
      (edge_mark_tailBox_early_support s U V)
      (fun x hx => ⟨by rw [abs_of_nonneg hx.1.1]; exact hx.1.2,hx.2⟩)
      (Q m) (hQ m) (hQB m) ν points href.1 (G m)
    have he (n : ℕ) (x : EdgeConfig n) :
        edgeVoidFeature (fun i => edgeChartNoHit n (Q m i)) x =
          edgeGridPattern (pts n x) B s V t q m := by
      funext i
      unfold edgeVoidFeature edgeGridPattern
      congr 1
      apply propext
      simp only [edgeChartNoHit,Set.mem_setOf_eq,Set.disjoint_left,pts,Set.mem_range]
      constructor
      · rintro hn p ⟨i,rfl⟩; exact hn i
      · exact fun hn i hi => hn ⟨i,rfl⟩ hi
    simpa only [E,F,he] using h
  have hBounds (n m : ℕ) :
      (edgeChartProbability n a).real (E A m n) - (edgeChartProbability n a).real (E D m n) ≤
        (edgeChartProbability n a).real (T n) ∧
      (edgeChartProbability n a).real (T n) ≤ (edgeChartProbability n a).real (E A m n) := by
    have hTop : T n ⊆ E A m n := fun x hx => (edgeGrid_top_sandwich (pts n x) B s V t q m hhigh).1 hx
    have hmix : E A m n ⊆ T n ∪ E D m n := by
      intro x hx
      have hne : (pts n x ∩ B).Nonempty := by
        obtain ⟨j,hj,_⟩ := hx.2
        obtain ⟨p,hp,_,_⟩ := (edgeGridPattern_hit_good ..).1 hj
        exact ⟨p,hp⟩
      have hf : (pts n x ∩ B).Finite := (Set.finite_range _).subset inter_subset_left
      exact (edgeGrid_top_sandwich (pts n x) B s V t q m hhigh).2 hx
        (edgeGridPattern_top_some _ _ hf hne)
    exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono hmix).trans (measureReal_union_le _ _)),
      measureReal_mono hTop⟩
  have hA : Tendsto (fun m => ν.real (F A m)) atTop (𝓝 (ν.real R)) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=ν) (fun _ => (1:ℝ))
      (F := fun m => (F A m).indicator (fun _ => (1:ℝ)))
      (f := R.indicator (fun _ => (1:ℝ)))
      (fun m => (measurable_const.indicator (hF A m)).aestronglyMeasurable)
      (integrable_const _) (fun m => by
        filter_upwards [] with x
        by_cases hx : x ∈ F A m <;> simp [hx])
      (by
        filter_upwards [href.2.2] with x hx
        have hm := edgeGridPattern_eventually_no_mixed (points x) B s V t q hlow hx.1 hx.2
        have he : ∀ᶠ m in (atTop : Filter ℕ), x ∈ F A m ↔ x ∈ R := by
          filter_upwards [hm] with m hh
          constructor
          · intro hx'
            have hne : (points x ∩ B).Nonempty := by
              obtain ⟨j,hj,_⟩ := hx'.2
              obtain ⟨p,hp,_,_⟩ := (edgeGridPattern_hit_good ..).1 hj
              exact ⟨p,hp⟩
            exact ((edgeGrid_top_sandwich (points x) B s V t q m hhigh).2 hx'
              (edgeGridPattern_top_some _ _ hx.1 hne)).resolve_right hh
          · exact (edgeGrid_top_sandwich (points x) B s V t q m hhigh).1
        apply (tendsto_const_nhds (x := R.indicator (fun _ => (1:ℝ)) x)).congr'
        filter_upwards [he] with m hm
        by_cases h : x ∈ R
        · simp [h,hm.2 h]
        · have hn : x ∉ F A m := fun hf => h (hm.1 hf)
          simp [h,hn])
    have he (m : ℕ) : (∫ x, (F A m).indicator (fun _ => (1:ℝ)) x ∂ν) = ν.real (F A m) := by
      rw [integral_indicator (hF A m),integral_const,smul_eq_mul,mul_one]
      simp [Measure.real]
    have hR : (∫ x, R.indicator (fun _ => (1:ℝ)) x ∂ν) = ν.real R := by
      rw [integral_indicator (href.2.1 t q),integral_const,smul_eq_mul,mul_one]
      simp [Measure.real]
      rfl
    simpa only [he,hR] using h
  have hD : Tendsto (fun m => ν.real (F D m)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=ν) (fun _ => (1:ℝ))
      (F := fun m => (F D m).indicator (fun _ => (1:ℝ)))
      (f := fun _ => (0:ℝ))
      (fun m => (measurable_const.indicator (hF D m)).aestronglyMeasurable)
      (integrable_const _) (fun m => by
        filter_upwards [] with x
        by_cases hx : x ∈ F D m <;> simp [hx])
      (by
        filter_upwards [href.2.2] with x hx
        have hm := edgeGridPattern_eventually_no_mixed (points x) B s V t q hlow hx.1 hx.2
        apply (tendsto_const_nhds (x := (0:ℝ))).congr'
        filter_upwards [hm] with m hm
        exact (Set.indicator_of_notMem (show x ∉ F D m from hm) _).symm)
    have he (m : ℕ) : (∫ x, (F D m).indicator (fun _ => (1:ℝ)) x ∂ν) = ν.real (F D m) := by
      rw [integral_indicator (hF D m),integral_const,smul_eq_mul,mul_one]
      simp [Measure.real]
    simpa only [he,integral_zero] using h
  change Tendsto (fun n => (edgeChartProbability n a).real (T n)) atTop (𝓝 (ν.real R))
  rw [tendsto_order]
  constructor
  · intro l hl
    have hT := hA.sub hD
    rw [sub_zero] at hT
    obtain ⟨m,hm⟩ := (hT.eventually (Ioi_mem_nhds hl)).exists
    filter_upwards [((htransfer A m).sub (htransfer D m)).eventually (Ioi_mem_nhds hm)] with n hn
    exact lt_of_lt_of_le hn (hBounds n m).1
  · intro u hu
    obtain ⟨m,hm⟩ := (hA.eventually (Iio_mem_nhds hu)).exists
    filter_upwards [(htransfer A m).eventually (Iio_mem_nhds hm)] with n hn
    exact lt_of_le_of_lt (hBounds n m).2 hn

#print axioms edge_compact_selected_mark_limit
end
end GinibreWall
