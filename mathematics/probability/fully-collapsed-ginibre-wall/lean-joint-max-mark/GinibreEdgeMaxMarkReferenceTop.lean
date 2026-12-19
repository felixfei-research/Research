import GinibreEdgeMaxMarkReferenceBox

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 3600000

lemma edgeAiryReference_top_joint {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ)
    (D : EdgeUnmarkedAiryStripData ν K F₂) (a s t q : ℝ) (ha : 0 < a) (hst : s ≤ t) (hq : 0 ≤ q) :
    (ν.prod (edgeExpMarks a ha)).real
      {z | edgeGoodTopWithin (edgeAiryMarksPoints D s z) Set.univ t q} =
      (F₂ (Real.sqrt 2*t)-F₂ (Real.sqrt 2*s))*(1-Real.exp (-2*a*q)) := by
  let μ := edgeExpMarks a ha
  let E := edgeExpMeasure a
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha
  letI : IsProbabilityMeasure E := edgeExpMeasure_prob a ha
  let A := {z | edgeGoodTopWithin (edgeAiryMarksPoints D s z) Set.univ t q}
  let T := {x | ∀ i < D.count s x, D.height s i x ≤ t}
  let Z := {x | D.count s x = 0}
  have hA : MeasurableSet A := edgeAiryMarksPoints_goodTop_measurable D s _ MeasurableSet.univ t q
  have hZ : MeasurableSet Z := (D.count_measurable s) (measurableSet_singleton 0)
  have hZT : Z ⊆ T := by
    intro x hx i hi
    exact (Nat.not_lt_zero _ (hx ▸ hi)).elim
  have hslices : ∀ᵐ x ∂ν,
      (μ (Prod.mk x ⁻¹' A)).toReal = (T \ Z).indicator (fun _ => (1-Real.exp (-2*a*q))) x := by
    filter_upwards [D.height_distinct s] with x hdist
    by_cases hx : x ∈ T \ Z
    · have hc : 0 < D.count s x := Nat.pos_of_ne_zero hx.2
      let I := (↑(Finset.range (D.count s x)) : Set ℕ)
      have hI : I.Nonempty := ⟨0,Finset.mem_range.mpr hc⟩
      obtain ⟨j,hj,hmax⟩ := (Finset.finite_toSet (Finset.range (D.count s x))).exists_maximalFor
        (fun i => D.height s i x) I hI
      have hj' : j < D.count s x := Finset.mem_range.mp hj
      have hle (i : ℕ) (hi : i < D.count s x) : D.height s i x ≤ D.height s j x :=
        le_of_not_gt (fun h => (not_lt_of_ge (hmax (Finset.mem_range.mpr hi) h.le)) h)
      have he : Prod.mk x ⁻¹' A = {u | u j ∈ Iic q} := by
        ext u
        change edgeGoodTopWithin (edgeAiryMarksPoints D s (x,u)) Set.univ t q ↔ u j ≤ q
        constructor
        · rintro ⟨p,⟨⟨i,hi,rfl⟩,_⟩,ht,hu,hui⟩
          have hji : D.height s j x ≤ D.height s i x := hui _ ⟨⟨j,hj',rfl⟩,Set.mem_univ _⟩
          have hEq : i = j := hdist i hi j hj' (le_antisymm (hle i hi) hji)
          simpa only [hEq] using hu
        · intro hu
          refine ⟨(u j,D.height s j x),⟨⟨j,hj',rfl⟩,Set.mem_univ _⟩,hx.1 j hj',hu,?_⟩
          rintro p ⟨⟨i,hi,rfl⟩,_⟩
          exact hle i hi
      rw [Set.indicator_of_mem hx,he]
      change (edgeExpMarks a ha {z | z j ∈ Iic q}).toReal = _
      rw [edgeExpMarks_apply_one a ha j _ measurableSet_Iic]
      exact edgeExpMeasure_cdf a q ha hq
    · have he : Prod.mk x ⁻¹' A = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨p,⟨⟨i,hi,rfl⟩,_⟩,ht,_,hm⟩ := hu
        apply hx
        refine ⟨fun j hj => le_trans ?_ ht,Nat.ne_of_gt (Nat.zero_lt_of_lt hi)⟩
        exact hm _ ⟨⟨j,hj,rfl⟩,Set.mem_univ _⟩
      rw [he,measure_empty,ENNReal.toReal_zero,Set.indicator_of_notMem hx]
  change (ν.prod μ).real A = _
  unfold Measure.real
  rw [Measure.prod_apply hA,
    ←integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
      (Eventually.of_forall (fun x => measure_lt_top μ _))]
  rw [integral_congr_ae hslices]
  have hT : MeasurableSet T := by
    have ht : T = ⋂ i : ℕ, {x | ¬i < D.count s x ∨ D.height s i x ≤ t} := by
      ext x
      simp only [T,Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro h i; by_cases hi : i < D.count s x
        · exact Or.inr (h i hi)
        · exact Or.inl hi
      · intro h i hi
        exact (h i).resolve_left (fun hn => hn hi)
    rw [ht]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt measurable_const (D.count_measurable s)).compl.union
        (measurableSet_le (D.height_measurable s i) measurable_const)
  rw [integral_indicator (hT.diff hZ),integral_const,smul_eq_mul]
  simp only [Measure.real,Measure.restrict_apply_univ]
  change ν.real (T \ Z)*(1-Real.exp (-2*a*q)) = _
  rw [measureReal_diff hZT hZ,D.max_CDF s t hst,D.no_points_CDF]

lemma edgeAiryReference_boxes_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ)
    (D : EdgeUnmarkedAiryStripData ν K F₂) (a s t q : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (ν.prod (edgeExpMarks a ha)).real
      {z | edgeGoodTopWithin (edgeAiryMarksPoints D s z) (edgeStripWindow s m (s+m)) t q})
      atTop (𝓝 ((ν.prod (edgeExpMarks a ha)).real
      {z | edgeGoodTopWithin (edgeAiryMarksPoints D s z) Set.univ t q})) := by
  let μ := edgeExpMarks a ha
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha
  let pts := edgeAiryMarksPoints D s
  let box (m : ℕ) := edgeStripWindow s m (s+m)
  let A (m : ℕ) := {z | edgeGoodTopWithin (pts z) (box m) t q}
  let B := {z | edgeGoodTopWithin (pts z) Set.univ t q}
  have hA (m) : MeasurableSet (A m) :=
    edgeAiryMarksPoints_goodTop_measurable D s _ (measurableSet_Icc.prod measurableSet_Icc) t q
  have hB : MeasurableSet B := edgeAiryMarksPoints_goodTop_measurable D s _ MeasurableSet.univ t q
  have h := tendsto_integral_of_dominated_convergence (μ := ν.prod μ) (fun _ => (1:ℝ))
      (F := fun m => (A m).indicator (fun _ => (1:ℝ))) (f := B.indicator (fun _ => (1:ℝ)))
      (fun m => (measurable_const.indicator (hA m)).aestronglyMeasurable) (integrable_const _)
      (fun m => by filter_upwards [] with x; by_cases hx : x ∈ A m <;> simp [hx])
      (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.height_lower s),
          Measure.quasiMeasurePreserving_snd.ae (edgeExpMarks_nonneg a ha)] with x hx hu
        have hall (i : Fin (D.count s x.1)) : ∀ᶠ m in (atTop : Filter ℕ),
            (x.2 i.val,D.height s i.val x.1) ∈ box m := by
          obtain ⟨M,hM⟩ := exists_nat_ge (max (x.2 i.val) (D.height s i.val x.1-s))
          filter_upwards [eventually_ge_atTop M] with m hm
          have hm' : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
          exact ⟨⟨hu _,(le_max_left _ _).trans (hM.trans hm')⟩,
            ⟨(hx _ i.isLt).le,by linarith [(le_max_right _ _).trans (hM.trans hm')]⟩⟩
        have hE : ∀ᶠ m in (atTop : Filter ℕ), ∀ i : Fin (D.count s x.1),
          (x.2 i.val,D.height s i.val x.1) ∈ box m := by
          rw [Filter.eventually_all]
          exact hall
        apply (tendsto_const_nhds (x := B.indicator (fun _ => (1:ℝ)) x)).congr'
        filter_upwards [hE] with m hm
        have he : pts x ∩ box m = pts x ∩ Set.univ := by
          ext p
          constructor
          · rintro ⟨hp,_⟩
            exact ⟨hp,Set.mem_univ _⟩
          · rintro ⟨⟨i,hi,rfl⟩,_⟩
            exact ⟨⟨i,hi,rfl⟩,hm ⟨i,hi⟩⟩
        have he' : x ∈ A m ↔ x ∈ B := by
          change edgeGoodTopWithin (pts x) (box m) t q ↔ edgeGoodTopWithin (pts x) Set.univ t q
          unfold edgeGoodTopWithin
          rw [he]
        by_cases hxB : x ∈ B
        · simp [hxB,he'.2 hxB]
        · have hn : x ∉ A m := fun hxA => hxB (he'.1 hxA)
          simp [hxB,hn])
  have he (S : Set (Ω×(ℕ→ℝ))) (hS : MeasurableSet S) :
      (∫ x, S.indicator (fun _ => (1:ℝ)) x ∂ν.prod μ) = (ν.prod μ).real S := by
    rw [integral_indicator hS,integral_const,smul_eq_mul,mul_one]
    simp [Measure.real]
  simpa only [he _ (hA _),he _ hB] using h

#print axioms edgeAiryReference_top_joint
#print axioms edgeAiryReference_boxes_tendsto
end
end GinibreWall
