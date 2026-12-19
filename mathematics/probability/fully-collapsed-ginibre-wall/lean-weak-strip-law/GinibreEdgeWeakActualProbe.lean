import GinibreEdgeWeakActualState

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

def stripWeakProbe (f : BoundedContinuousFunction X NNReal) : C(StripWeakState X, ℝ) :=
  stripLaplaceObservable f

lemma stripWeakProbe_apply [MeasurableSingletonClass X] (f : BoundedContinuousFunction X NNReal)
    (k : ℕ) (x : Fin k → X) :
    stripWeakProbe f (stripWeakTuple k x) = Real.exp (-(∑ i, (f (x i):ℝ))) := by
  let g := f.comp NNReal.toReal isometry_subtype_coe.lipschitz
  change Real.exp (-(∫ y, g y ∂(stripCountingTuple k x : Measure X))) =
    Real.exp (-(∑ i, g (x i)))
  rw [stripCountingTuple_integral]

lemma stripWeakProbe_filtered [MeasurableSingletonClass X] {ι : Type*} [Fintype ι]
    (f : BoundedContinuousFunction X NNReal) (B : Set X) (x : ι → X) :
    stripWeakProbe f (stripWeakFilteredTuple B x) =
      Real.exp (-(∑ i, B.indicator (fun p => (f p:ℝ)) (x i))) := by
  classical
  let J := Finset.univ.filter (fun i => x i ∈ B)
  change stripWeakProbe f (stripWeakTuple J.card (fun i => x ((J.equivFin).symm i))) = _
  rw [stripWeakProbe_apply]
  congr 2
  calc
    (∑ i : Fin J.card, (f (x ((J.equivFin).symm i)):ℝ)) =
        ∑ i : J, (f (x i):ℝ) := (J.equivFin.symm.sum_comp fun i : J => (f (x i):ℝ))
    _ = ∑ i ∈ J, (f (x i):ℝ) := Finset.sum_coe_sort J (fun i => (f (x i):ℝ))
    _ = _ := by simp [J,Finset.sum_filter,Set.indicator]

theorem edgeActual_weakLaw_probe_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hc : EdgeCriticalDenseness P)
    (D : EdgeUnmarkedAiryStripData ν (edgeAiryReference Ai) F₂)
    (a s : ℝ) (ha : Real.sqrt 2 ≤ a) (HT : ∀ v, EdgeHermiteStripInput v)
    (f : BoundedContinuousFunction (ℝ × ℝ) NNReal) :
    Tendsto (fun n => ∫ x, stripWeakProbe f x ∂(edgeActualStripWeakLaw n a s :
        Measure (StripWeakState (ℝ × ℝ)))) atTop
      (𝓝 (∫ x, stripWeakProbe f x ∂(edgeAiryStripWeakLaw D a s
        ((Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le ha) :
        Measure (StripWeakState (ℝ × ℝ))))) := by
  have hpa : 0 < a := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le ha
  let F := (edgeStrip s).indicator (fun p => (f p:ℝ))
  have hT := edgeActual_strip_Laplace_to_actual_marked_Airy ν F₂ P Ai H hc D a s ha HT F
    ((NNReal.continuous_coe.measurable.comp f.continuous.measurable).indicator
      (measurableSet_Ici.prod measurableSet_Ici))
    (fun _ => indicator_nonneg (fun p _ => (f p).2) _)
    (fun p hp => indicator_of_notMem hp _)
  have hA (n : ℕ) : edgeActualMicroscopicLaplace n a F =
      (∫ x, ((stripWeakProbe f x):ℂ) ∂(edgeActualStripWeakLaw n a s :
        Measure (StripWeakState (ℝ × ℝ)))) := by
    rw [edgeActualMicroscopicLaplace_exponential_expectation]
    change bulkOriginalChartExpectation n (Real.sqrt 2) a
      (fun x => ((Real.exp (-∑ i, F (edgeChartPoint n x i)):ℝ):ℂ)) =
      ∫ x, ((stripWeakProbe f x):ℂ) ∂(edgeChartProbability n a).map (edgeActualStripState n s)
    rw [← edgeChart_integral_probability,integral_map (f := fun x => ((stripWeakProbe f x):ℂ)) (measurable_edgeActualStripState n s).aemeasurable
      ((Complex.continuous_ofReal.comp (stripWeakProbe f).continuous).measurable.aestronglyMeasurable)]
    simp_rw [edgeActualStripState,stripWeakProbe_filtered]
    rfl
  have hR : edgeAiryStripLaplace ν (edgeAiryReference Ai) F₂ D a s hpa F =
      (∫ x, ((stripWeakProbe f x):ℂ) ∂(edgeAiryStripWeakLaw D a s hpa :
        Measure (StripWeakState (ℝ × ℝ)))) := by
    change edgeAiryStripLaplace ν (edgeAiryReference Ai) F₂ D a s hpa F =
      ∫ x, ((stripWeakProbe f x):ℂ) ∂(ν.prod (edgeExpMarks a hpa)).map (edgeAiryStripState D s)
    rw [integral_map (f := fun x => ((stripWeakProbe f x):ℂ)) (measurable_edgeAiryStripState D s).aemeasurable
      ((Complex.continuous_ofReal.comp (stripWeakProbe f).continuous).measurable.aestronglyMeasurable)]
    unfold edgeAiryStripLaplace
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.height_lower s),
      Measure.quasiMeasurePreserving_snd.ae (edgeExpMarks_nonneg a hpa)] with z hz hu
    rw [edgeAiryStripState,stripWeakProbe_apply,← Fin.prod_univ_eq_prod_range,← Complex.ofReal_prod,
      ← Real.exp_sum,Finset.sum_neg_distrib]
    congr 2
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i hi
    exact indicator_of_mem (show (z.2 i.val,D.height s i.val z.1) ∈ edgeStrip s
      from ⟨hu _,(hz i.val i.isLt).le⟩) _
  simp_rw [hA,hR,integral_complex_ofReal] at hT
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hT

#print axioms edgeActual_weakLaw_probe_tendsto
end
end GinibreWall
