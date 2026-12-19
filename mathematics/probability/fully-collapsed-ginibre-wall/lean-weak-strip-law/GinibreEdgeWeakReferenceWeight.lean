import GinibreEdgeMaxMarkReferenceBox
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace GinibreWall
noncomputable section

theorem edgeExpMarks_weighted_prod (a : ℝ) (ha : 0 < a) (k : ℕ)
    (g : Fin k → ℝ → ℂ) (hg : ∀ i, Measurable (g i)) :
    (∫ z, ∏ i, g i (z (i.val)) ∂edgeExpMarks a ha) =
      ∏ i, ∫ u, g i u ∂edgeExpMeasure a := by
  letI : IsProbabilityMeasure (edgeExpMeasure a) := edgeExpMeasure_prob a ha
  let E := edgeExpMeasure a
  let μ := edgeExpMarks a ha
  have hi : iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) μ :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => E) (fun _ => measurable_id)
  have hj : iIndepFun (fun (i : Fin k) (z : ℕ → ℝ) => z i.val) μ :=
    hi.precomp Fin.val_injective
  have hmap (i : Fin k) : μ.map (fun z : ℕ → ℝ => z i.val) = E :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => E) i.val).map_eq
  rw [hj.integral_fun_prod_comp (f := g) (fun i => (measurable_pi_apply i.val).aemeasurable)
    (fun i => (hg i).aestronglyMeasurable)]
  congr with i
  rw [← integral_map (measurable_pi_apply i.val).aemeasurable (hg i).aestronglyMeasurable,hmap i]

lemma edgeExpMeasure_integral_compact_weight (a U v : ℝ) (ha : 0 < a)
    (w : ℝ × ℝ → ℂ) (hw0 : ∀ u ∉ Icc (0:ℝ) U, w (u,v) = 0) :
    (∫ u, w (u,v) ∂edgeExpMeasure a) =
      edgeFubiniMarkWeight (volume.restrict (Icc 0 U)) a w v := by
  unfold edgeExpMeasure edgeFubiniMarkWeight edgeMarkDensity
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have hn (u : ℝ) : 0 ≤ 2*a*Real.exp (-2*a*u) := by positivity
  have he (u : ℝ) : (ENNReal.ofReal (2*a*Real.exp (-2*a*u))).toReal = 2*a*Real.exp (-2*a*u) := ENNReal.toReal_ofReal (hn u)
  simp_rw [he]
  rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (show (volume : Measure ℝ) {u | ¬ u ≠ 0} = 0 by simp)] with u hu
  by_cases hi : u ∈ Icc (0:ℝ) U
  · have hp : u ∈ Ioi (0:ℝ) := lt_of_le_of_ne hi.1 hu.symm
    simp [hi,hp,Complex.real_smul,mul_comm]
  · by_cases hp : u ∈ Ioi (0:ℝ) <;> simp [hi,hp,hw0 u hi]

lemma measurable_variable_finite_prod {Y : Type*} [MeasurableSpace Y]
    (k : Y → ℕ) (hk : Measurable k) (g : ℕ → Y → ℂ) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun y => ∏ i ∈ Finset.range (k y), g i y) := by
  intro A hA
  have he : (fun y => ∏ i ∈ Finset.range (k y), g i y) ⁻¹' A =
      ⋃ j : ℕ, (k ⁻¹' {j}) ∩ ((fun y => ∏ i ∈ Finset.range j, g i y) ⁻¹' A) := by
    ext y
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    exact ⟨fun h => ⟨k y,rfl,h⟩,by rintro ⟨j,rfl,h⟩; exact h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun j =>
    (hk (measurableSet_singleton j)).inter ((Finset.measurable_fun_prod _ fun i _ => hg i) hA))

theorem edgeAiryMarked_compact_weighted_expectation
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ) (D : EdgeUnmarkedAiryStripData ν K F₂)
    (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2)
    (a s U V : ℝ) (ha : 0 < a)
    (w : ℝ × ℝ → ℂ) (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ 1)
    (hb1 : ∀ p, ‖1+w p‖ ≤ 1)
    (h0 : ∀ p ∉ edgeStripWindow s U V, w p = 0) :
    (∫ z : Ω × (ℕ → ℝ), ∏ i ∈ Finset.range (D.count s z.1),
        (1+w (z.2 i,D.height s i z.1)) ∂(ν.prod (edgeExpMarks a ha))) =
      bulkFredholmSeries (bulkHalfPlane.restrict (edgeStripWindow s U V)) w
        (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) := by
  let E := edgeExpMeasure a
  let μ := edgeExpMarks a ha
  letI : IsProbabilityMeasure E := edgeExpMeasure_prob a ha
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha
  let W (v : ℝ) := ∫ u, w (u,v) ∂E
  have hMW : Measurable W := (hw.stronglyMeasurable.integral_prod_left' (μ := E)).measurable
  have hWb (v : ℝ) : ‖W v‖ ≤ 1 := by
    simpa [W] using (norm_integral_le_of_norm_le_const (μ := E) (C := 1)
      (f := fun u => w (u,v)) (Filter.Eventually.of_forall (fun u => hb (u,v))))
  have hW0 (v : ℝ) (hv : v ∉ Icc s V) : W v = 0 := by
    have he : (fun u => w (u,v)) = 0 := funext (fun u => h0 _ (fun h => hv h.2))
    simp [W,he]
  have hMWprod : Measurable (fun z : Ω × (ℕ → ℝ) => ∏ i ∈ Finset.range (D.count s z.1),
        (1+w (z.2 i,D.height s i z.1))) :=
    measurable_variable_finite_prod _ ((D.count_measurable s).comp measurable_fst) _
      (fun i => measurable_const.add (hw.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((D.height_measurable s i).comp measurable_fst))))
  have hInt : Integrable _ (ν.prod μ) :=
    Integrable.of_bound hMWprod.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun z => by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb1 _)))
  have hFred : bulkFredholmSeries (bulkHalfPlane.restrict (edgeStripWindow s U V)) w
        (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) =
      edgeUnmarkedWeightedFredholm (volume.restrict (Icc s V)) K W := by
    unfold edgeStripWindow bulkHalfPlane
    rw [← Measure.prod_restrict]
    have hU : ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Icc 0 U) =
        volume.restrict (Icc 0 U) := by
      rw [Measure.restrict_restrict measurableSet_Icc]
      apply Measure.restrict_congr_set
      filter_upwards [ae_iff.mpr (show (volume : Measure ℝ) {u | ¬ u ≠ 0} = 0 by simp)] with u hu
      apply propext
      change (u ∈ Icc 0 U ∧ 0 < u) ↔ u ∈ Icc 0 U
      exact and_iff_left_of_imp (fun h => lt_of_le_of_ne h.1 (Ne.symm hu))
    rw [hU, edge_marked_weighted_fubini_box _ _ measurableSet_Icc measurableSet_Icc
      isCompact_Icc isCompact_Icc (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
      a K hK w hw hb]
    congr 1
    funext v
    exact (edgeExpMeasure_integral_compact_weight a U v ha w
      (fun u hu => h0 _ (fun h => hu h.1))).symm
  rw [integral_prod _ hInt,hFred,← D.bounded_weighted s V W hMW hWb hW0]
  · apply integral_congr_ae
    filter_upwards [] with x
    simp_rw [← Fin.prod_univ_eq_prod_range]
    rw [edgeExpMarks_weighted_prod a ha (D.count s x)
      (fun i u => 1+w (u,D.height s i x)) (fun i => measurable_const.add
        (hw.comp (measurable_id.prodMk measurable_const)))]
    congr with i
    change (∫ u, 1+w (u,D.height s i x) ∂E) = _
    have hi : Integrable (fun u : ℝ => w (u,D.height s i x)) E := Integrable.of_bound
      (hw.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun u => hb _))
    rw [integral_add (integrable_const (1 : ℂ)) hi]
    simp [W]

end
end GinibreWall
