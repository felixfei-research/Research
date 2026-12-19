import GinibreEdgeMaxMarkBoxLimit

open MeasureTheory Filter Set
open scoped ENNReal Topology Real symmDiff
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 4050000

lemma edgeChart_indicator_expectation (n : ℕ) (a : ℝ)
    (S : Set (EdgeConfig n)) (hS : MeasurableSet S) :
    bulkOriginalChartExpectation n (Real.sqrt 2) a (S.indicator (fun _ => (1:ℂ))) =
      ((edgeChartProbability n a).real S : ℂ) := by
  rw [edgeChart_event_real n a S hS]
  unfold bulkOriginalChartExpectation
  have h (x : EdgeConfig n) :
      S.indicator (fun _ => (1:ℂ)) x*(edgeChartDensity n a x:ℂ) =
        S.indicator (fun y => (edgeChartDensity n a y:ℂ)) x := by
    by_cases h : x ∈ S <;> simp [h]
  change (∫ x, S.indicator (fun _ => (1:ℂ)) x * (edgeChartDensity n a x:ℂ) ∂_) /
    (∫ x,(edgeChartDensity n a x:ℂ) ∂_) = _
  simp_rw [h]
  rw [integral_indicator hS,integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_div]
  rfl

lemma edgeChart_hit_probability_exact (n : ℕ) (a : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (edgeChartProbability n a).real {x | ∃ i, edgeChartPoint n x i ∈ S} =
      edgeExistsPoint n a S := by
  let A := {x | ∃ i, edgeChartPoint n x i ∈ S}
  have hA : MeasurableSet A := by
    have h : A = ⋃ i : Fin (n+1), (fun x => edgeChartPoint n x i) ⁻¹' S := by ext; simp [A]
    rw [h]
    exact MeasurableSet.iUnion (fun i => edgeChartPoint_measurable n i hS)
  have h := edgeChart_indicator_expectation n a A hA
  have he : (edgeOriginalChartExpectation n a ({x : EdgeConfig n | ∃ i, x i ∈ S}.indicator (fun _ => (1:ℂ)))) =
      bulkOriginalChartExpectation n (Real.sqrt 2) a (A.indicator (fun _ => (1:ℂ))) := by
    unfold edgeOriginalChartExpectation
    rfl
  unfold edgeExistsPoint
  rw [he,h,Complex.ofReal_re]

lemma edgeChart_max_cdf_exact (n : ℕ) (a s : ℝ) :
    (edgeChartProbability n a).real {x | ∀ i, (edgeChartPoint n x i).2 ≤ s} =
      (edgeActualMaxCDF n a (Real.sqrt 2*s)).re := by
  rw [edgeActualMaxCDF_void,edgeNoPoint_probability_exact _ _ _ (measurableSet_Ici.prod measurableSet_Ioi),
    Complex.ofReal_re]
  apply measureReal_congr
  have hab : edgeChartProbability n a ≪ bulkPhysicalMu (n+1) := by
    unfold edgeChartProbability
    exact (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  have hh : ∀ᵐ x ∂bulkPhysicalMu (n+1), ∀ i, 0 ≤ (edgeChartPoint n x i).1 := by
    rw [ae_all_iff]
    intro i
    have h := (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => bulkHalfPlane) i).ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi))
    exact h.mono (fun x hx => le_of_lt hx)
  filter_upwards [hab.ae_le hh] with x hx
  apply propext
  change (∀ i, (edgeChartPoint n x i).2 ≤ s) ↔
      ∀ i, edgeChartPoint n x i ∉ Ici (0:ℝ) ×ˢ Ioi s
  simp only [mem_prod,mem_Ici,mem_Ioi,hx,true_and,not_lt]

lemma edgeChart_support_pos (n : ℕ) (a : ℝ) :
    ∀ᵐ x ∂edgeChartProbability n a, ∀ i, 0 ≤ (edgeChartPoint n x i).1 := by
  have hab : edgeChartProbability n a ≪ bulkPhysicalMu (n+1) := by
    unfold edgeChartProbability
    exact (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  apply hab.ae_le
  change ∀ᵐ x ∂bulkPhysicalMu (n + 1), ∀ i, 0 ≤ (edgeChartPoint n x i).1
  rw [ae_all_iff]
  intro i
  have h := (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => bulkHalfPlane) i).ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi))
  exact h.mono (fun x hx => le_of_lt hx)

lemma edgeGoodTop_clip_iff (points : Set (ℝ × ℝ)) (s U V t q : ℝ)
    (hn : ∀ z ∈ points, 0 ≤ z.1)
    (hhi : ∃ p ∈ points, s < p.2)
    (hB : ∀ z ∈ points, s ≤ z.2 → z ∈ edgeStripWindow s U V) :
    edgeGoodTopWithin points (edgeStripWindow s U V) t q ↔ edgeGoodTopWithin points univ t q := by
  obtain ⟨r,hr,hrs⟩ := hhi
  have hrB := hB r hr hrs.le
  constructor
  · rintro ⟨p,⟨hp,hpB⟩,ht,hq,hmax⟩
    refine ⟨p,⟨hp,mem_univ _⟩,ht,hq,?_⟩
    rintro p' ⟨hp',_⟩
    by_cases hs : s ≤ p'.2
    · exact hmax _ ⟨hp',hB _ hp' hs⟩
    · exact (le_of_lt (lt_of_not_ge hs)).trans (hrs.le.trans (hmax r ⟨hr,hrB⟩))
  · rintro ⟨p,⟨hp,_⟩,ht,hq,hmax⟩
    have hsp : s ≤ p.2 := hrs.le.trans (hmax r ⟨hr,mem_univ _⟩)
    exact ⟨p,⟨hp,hB p hp hsp⟩,ht,hq,fun _ hp' => hmax _ ⟨hp'.1,mem_univ _⟩⟩

theorem edgeActual_joint_clip_error (n : ℕ) (a s U V t q : ℝ) :
    |(edgeChartProbability n a).real
        {x | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) (edgeStripWindow s U V) t q} -
      (edgeChartProbability n a).real
        {x | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) univ t q}| ≤
      (edgeActualMaxCDF n a (Real.sqrt 2*s)).re +
        edgeExistsPoint n a (edgeStrip s \ edgeStripWindow s U V) := by
  let μ := edgeChartProbability n a
  let B := edgeStripWindow s U V
  let T := {x | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) B t q}
  let R := {x | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) univ t q}
  let D := {x | ∀ i, (edgeChartPoint n x i).2 ≤ s}
  let Y := {x | ∃ i, edgeChartPoint n x i ∈ edgeStrip s \ B}
  have hT : MeasurableSet T := edgeChart_box_good_top_measurable n _ (measurableSet_Icc.prod measurableSet_Icc) t q
  have hR : MeasurableSet R := edgeChart_box_good_top_measurable n _ MeasurableSet.univ t q
  have hEvent : ∀ᵐ x ∂μ, x ∈ T ∆ R → x ∈ D ∪ Y := by
    filter_upwards [edgeChart_support_pos n a] with x hx
    intro hDiff
    by_contra hc
    have hDc : x ∉ D := fun h => hc (Or.inl h)
    have hYc : x ∉ Y := fun h => hc (Or.inr h)
    have hhi : ∃ p ∈ Set.range (edgeChartPoint n x), s < p.2 := by
      have hh : ∃ i, s < (edgeChartPoint n x i).2 := by simpa [D,not_forall,not_le] using hDc
      obtain ⟨i,hi⟩ := hh
      exact ⟨_,⟨i,rfl⟩,hi⟩
    have hb : ∀ z ∈ Set.range (edgeChartPoint n x), s ≤ z.2 → z ∈ B := by
      rintro _ ⟨i,rfl⟩ hsz
      by_contra h
      exact hYc ⟨i,⟨hx i,hsz⟩,h⟩
    have he : x ∈ T ↔ x ∈ R := edgeGoodTop_clip_iff _ _ _ _ _ _ (by rintro _ ⟨i,rfl⟩; exact hx i) hhi hb
    exact hDiff.elim (fun hz => hz.2 (he.1 hz.1)) (fun hz => hz.2 (he.2 hz.1))
  have hAbs : |μ.real T - μ.real R| ≤ μ.real (T ∆ R) := by
    rw [measureReal_symmDiff_eq hT hR,abs_le]
    constructor
    · linarith [le_measureReal_diff (μ := μ) (s₁ := R) (s₂ := T),measureReal_nonneg (μ:=μ) (s:=T\R)]
    · linarith [le_measureReal_diff (μ := μ) (s₁ := T) (s₂ := R),measureReal_nonneg (μ:=μ) (s:=R\T)]
  have hM : μ.real (T ∆ R) ≤ μ.real (D ∪ Y) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hEvent)
  have hBound := hAbs.trans (hM.trans (measureReal_union_le D Y))
  change |μ.real T-μ.real R| ≤ _
  refine hBound.trans_eq ?_
  rw [edgeChart_max_cdf_exact,edgeChart_hit_probability_exact]
  exact (measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_Icc.prod measurableSet_Icc)

#print axioms edgeActual_joint_clip_error
end
end GinibreWall
