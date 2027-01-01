import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace RobinFull

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev BulkMeasure {n : ℕ} (Ω : Set (Point n)) := (volume : Measure (Point n)).restrict Ω
abbrev BulkL2 {n : ℕ} (Ω : Set (Point n)) := Lp ℝ 2 (BulkMeasure Ω)
abbrev GradientL2 {n : ℕ} (Ω : Set (Point n)) := PiLp 2 (fun _ : Fin n => BulkL2 Ω)
abbrev BulkGraph {n : ℕ} (Ω : Set (Point n)) := WithLp 2 (BulkL2 Ω × GradientL2 Ω)

def massMap {n : ℕ} (Ω : Set (Point n)) : BulkGraph Ω →L[ℝ] BulkL2 Ω :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def gradientMap {n : ℕ} (Ω : Set (Point n)) : BulkGraph Ω →L[ℝ] GradientL2 Ω :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def partialMap {n : ℕ} (Ω : Set (Point n)) (i : Fin n) : BulkGraph Ω →L[ℝ] BulkL2 Ω :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => BulkL2 Ω) i).comp (gradientMap Ω)

def bulkPartial {n : ℕ} (i : Fin n) (u : Point n → ℝ) (x : Point n) :=
  fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))

theorem partial_continuous {n : ℕ} {u : Point n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (bulkPartial i u) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem cont_memLp_bounded_region {n : ℕ} {Ω K : Set (Point n)}
    (hc : IsCompact K) (hΩ : Ω ⊆ K) (hm : MeasurableSet Ω)
    [IsFiniteMeasure (BulkMeasure Ω)] {u : Point n → ℝ} (hu : Continuous u) :
    MemLp u 2 (BulkMeasure Ω) := by
  obtain ⟨M, hM⟩ := (hc.image hu).isBounded.exists_norm_le
  apply MemLp.of_bound hu.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem hm] with z hz
  exact hM _ (mem_image_of_mem u (hΩ hz))

def smoothJet {n : ℕ} {Ω K : Set (Point n)}
    (hc : IsCompact K) (hΩ : Ω ⊆ K) (hm : MeasurableSet Ω)
    [IsFiniteMeasure (BulkMeasure Ω)] (u : Point n → ℝ) (hu : ContDiff ℝ 1 u) : BulkGraph Ω :=
  WithLp.toLp 2 ((cont_memLp_bounded_region hc hΩ hm hu.continuous).toLp u,
    WithLp.toLp 2 (fun i => (cont_memLp_bounded_region hc hΩ hm (partial_continuous hu i)).toLp (bulkPartial i u)))

theorem bulk_graph_norm_sq {n : ℕ} (Ω : Set (Point n)) (u : BulkGraph Ω) :
    ‖u‖ ^ 2 = ‖massMap Ω u‖ ^ 2 + ∑ i : Fin n, ‖partialMap Ω i u‖ ^ 2 := by
  rw [←real_inner_self_eq_norm_sq]
  change ⟪u,u⟫_ℝ = _
  rw [←real_inner_self_eq_norm_sq (massMap Ω u)]
  change ⟪massMap Ω u,massMap Ω u⟫_ℝ + ⟪gradientMap Ω u,gradientMap Ω u⟫_ℝ = _
  congr 1
  change (∑ i : Fin n, ⟪partialMap Ω i u,partialMap Ω i u⟫_ℝ) = _
  simp_rw [real_inner_self_eq_norm_sq]

#print axioms cont_memLp_bounded_region
#print axioms bulk_graph_norm_sq
end RobinFull
