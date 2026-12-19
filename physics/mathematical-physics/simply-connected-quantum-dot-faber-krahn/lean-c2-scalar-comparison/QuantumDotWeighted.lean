import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic
open Filter Topology Set MeasureTheory
namespace QuantumDotC2
variable {U X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

structure DiskCoordinates (U X B : Type*) [MeasurableSpace X] [MeasurableSpace B] where
  volume : Measure X
  boundary : Measure B
  bulkDensity : U → X → ℝ
  traceDensity : U → B → ℝ
  dbarDensity : U → X → ℝ
  bulk_nonneg : ∀ u, 0 ≤ᵐ[volume] bulkDensity u
  trace_nonneg : ∀ u, 0 ≤ᵐ[boundary] traceDensity u
  dbar_nonneg : ∀ u, 0 ≤ᵐ[volume] dbarDensity u
  bulk_integrable : ∀ u, Integrable (bulkDensity u) volume
  trace_integrable : ∀ u, Integrable (traceDensity u) boundary
  dbar_integrable : ∀ u, Integrable (dbarDensity u) volume
  bulk_mass_pos : ∀ u, 0 < ∫ x, bulkDensity u x ∂volume

structure PositiveWeights (C : DiskCoordinates U X B) where
  volumeFactor : X → ℝ
  boundaryFactor : B → ℝ
  vmeas : AEStronglyMeasurable volumeFactor C.volume
  bmeas : AEStronglyMeasurable boundaryFactor C.boundary
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  bounds_v : ∀ᵐ x ∂C.volume, lower ≤ volumeFactor x ∧ volumeFactor x ≤ upper
  bounds_b : ∀ᵐ x ∂C.boundary, lower ≤ boundaryFactor x ∧ boundaryFactor x ≤ upper

variable (C : DiskCoordinates U X B)

noncomputable def qform (w : PositiveWeights C) (a : ℝ) (u : U) : ℝ :=
  4*(∫ x, C.dbarDensity u x ∂C.volume) +
    a*(∫ x, w.boundaryFactor x*C.traceDensity u x ∂C.boundary)

noncomputable def mass (w : PositiveWeights C) (u : U) : ℝ :=
  ∫ x, (w.volumeFactor x)^2*C.bulkDensity u x ∂C.volume

noncomputable def quotient (w : PositiveWeights C) (a : ℝ) (u : U) : ℝ :=
  qform C w a u / mass C w u

noncomputable def bottom (w : PositiveWeights C) (a : ℝ) : ℝ :=
  sInf (range (quotient C w a))

theorem weighted_integrable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} (f w : Y → ℝ)
    (hf : Integrable f μ) (hfw : AEStronglyMeasurable w μ) {M : ℝ}
    (hbound : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ M) : Integrable (fun x => w x*f x) μ := by
  refine (hf.norm.const_mul M).mono' (hfw.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hbound] with x hx
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

theorem boundary_integrable (w : PositiveWeights C) (u : U) :
    Integrable (fun x => w.boundaryFactor x * C.traceDensity u x) C.boundary :=
  weighted_integrable _ _ (C.trace_integrable u) w.bmeas
    (w.bounds_b.mono fun _ h => ⟨w.lower_pos.le.trans h.1,h.2⟩)

theorem mass_integrable (w : PositiveWeights C) (u : U) :
    Integrable (fun x => (w.volumeFactor x)^2 * C.bulkDensity u x) C.volume :=
  weighted_integrable _ _ (C.bulk_integrable u) (w.vmeas.pow 2)
    (w.bounds_v.mono fun _ h => ⟨sq_nonneg _,pow_le_pow_left₀ (w.lower_pos.le.trans h.1) h.2 _⟩)

theorem mass_positive (w : PositiveWeights C) (u : U) : 0 < mass C w u := by
  unfold mass
  have hle : w.lower^2*(∫ x,C.bulkDensity u x ∂C.volume) ≤
      ∫ x,(w.volumeFactor x)^2*C.bulkDensity u x ∂C.volume := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((C.bulk_integrable u).const_mul _) (mass_integrable C w u) ?_
    filter_upwards [w.bounds_v,C.bulk_nonneg u] with x hx hu
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.lower_pos.le hx.1 _) hu
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos w.lower_pos) (C.bulk_mass_pos u)) hle

theorem qform_nonneg (w : PositiveWeights C) {a : ℝ} (ha : 0 ≤ a) (u : U) :
    0 ≤ qform C w a u := by
  apply add_nonneg (mul_nonneg (by norm_num) (integral_nonneg_of_ae (C.dbar_nonneg u)))
  apply mul_nonneg ha (integral_nonneg_of_ae ?_)
  filter_upwards [w.bounds_b,C.trace_nonneg u] with x hx hu
  exact mul_nonneg (w.lower_pos.le.trans hx.1) hu

theorem quot_nonneg (w : PositiveWeights C) {a : ℝ} (ha : 0 ≤ a) (u : U) :
    0 ≤ quotient C w a u := div_nonneg (qform_nonneg C w ha u) (mass_positive C w u).le

theorem bottom_comparison [Nonempty U] (w' w : PositiveWeights C) {a L R : ℝ}
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : ∀ u, L*quotient C w a u ≤ quotient C w' a u ∧
      quotient C w' a u ≤ R*quotient C w a u) :
    L*bottom C w a ≤ bottom C w' a ∧ bottom C w' a ≤ R*bottom C w a := by
  have bdd (v : PositiveWeights C) : BddBelow (range (quotient C v a)) := by
    refine ⟨0,?_⟩
    rintro x ⟨u,rfl⟩
    exact quot_nonneg C v ha u
  constructor
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨u,rfl⟩
    exact (mul_le_mul_of_nonneg_left (csInf_le (bdd w) (mem_range_self u)) hL).trans (h u).1
  · by_cases h₀ : R = 0
    · obtain ⟨u⟩ := ‹Nonempty U›
      simpa [h₀] using (csInf_le (bdd w') (mem_range_self u)).trans (h u).2
    · have hR' : 0 < R := lt_of_le_of_ne hR (Ne.symm h₀)
      apply (div_le_iff₀ hR').1 ?_ |>.trans_eq (mul_comm _ _)
      apply le_csInf (range_nonempty _)
      rintro _ ⟨u,rfl⟩
      apply (div_le_iff₀ hR').2
      rw [mul_comm]
      exact (csInf_le (bdd w') (mem_range_self u)).trans (h u).2

end QuantumDotC2
