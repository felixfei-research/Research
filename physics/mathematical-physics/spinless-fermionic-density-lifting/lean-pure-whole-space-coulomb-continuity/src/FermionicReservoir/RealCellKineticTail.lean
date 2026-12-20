import FermionicReservoir.RealCellSlaterDifference
import FermionicReservoir.RealCellTailIntegral

/-!
# Normalized tail integral bound for the actual cell Slater increments

The two-point square difference is integrable on the unchanged particle
coordinates. Once their validated normalized actual orbitals are integrated,
its upper bound retains only the changed physical one-body amplitude and the
actual cumulative-density shift. The CDF Lipschitz input is proved from the
a.e. actual slice representative and its uniform analytic bound.
-/

open MeasureTheory Set Filter
open scoped BigOperators
namespace FermionicReservoir

set_option maxHeartbeats 600000

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

theorem actualCellCDF_abs_sub_le_of_axis_bound (b : ℝ × Y → ℝ)
    (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    {g : ℝ → ℝ} (hg : axisMarginal (ν := ν) b =ᵐ[volume] g) (B : ℝ)
    (hB : ∀ t, ‖g t‖ ≤ B) (s t : ℝ) :
    |cumulative (axisMarginal (ν := ν) b) t -
      cumulative (axisMarginal (ν := ν) b) s| ≤ B * |t-s| := by
  have hG : Integrable g volume := hI.integral_prod_left.congr hg
  rw [cumulative_congr_ae hg]
  change |(∫ x in Iic t, g x) - (∫ x in Iic s, g x)| ≤ _
  rw [intervalIntegral.integral_Iic_sub_Iic hG.integrableOn hG.integrableOn]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := g) (fun x _ => hB x))

noncomputable def actualCellDifferenceConstant {n : ℕ}
    (b : ℝ × Y → ℝ) (z z' : ℝ × Y) : ℝ :=
  ((Real.sqrt (Nat.factorial (n+1) : ℝ))⁻¹)^2 *
    (actualSineBound (n+1) * |b z'-b z| + |b z| * actualSineLipschitz (n+1) *
      |cumulative (axisMarginal (ν := ν) b) z'.1 -
        cumulative (axisMarginal (ν := ν) b) z.1|)^2

theorem actualCellDifference_sq_pointwise {n : ℕ}
    (b : ℝ × Y → ℝ) (z z' : ℝ × Y) (y : Fin n → ℝ × Y) :
    (realCDFSlater (ν := ν) b (Fin.cons z' y) -
      realCDFSlater (ν := ν) b (Fin.cons z y))^2 ≤
      actualCellDifferenceConstant (ν := ν) (n := n) b z z' * ∏ j, b (y j)^2 := by
  have h := realCDFSlater_first_abs_diff (ν := ν) b z z' y
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [mul_pow, sq_abs, ← Finset.prod_pow] at h2
  convert h2 using 1
  unfold actualCellDifferenceConstant
  ring

theorem actualCellDifference_sq_integral_bound {n : ℕ} (b : ℝ × Y → ℝ)
    (hb : Measurable b) (hI : Integrable (fun z => b z ^ 2) (volume.prod ν))
    (hNorm : (∫ z, b z ^ 2 ∂(volume.prod ν)) = 1) (z z' : ℝ × Y) :
    (∫ y : Fin n → ℝ × Y, (realCDFSlater (ν := ν) b (Fin.cons z' y) -
      realCDFSlater (ν := ν) b (Fin.cons z y))^2
      ∂(Measure.pi (fun _ : Fin n => volume.prod ν))) ≤
        actualCellDifferenceConstant (ν := ν) (n := n) b z z' := by
  let C := actualCellDifferenceConstant (ν := ν) (n := n) b z z'
  let f (y : Fin n → ℝ × Y) := (realCDFSlater (ν := ν) b (Fin.cons z' y) -
      realCDFSlater (ν := ν) b (Fin.cons z y))^2
  have hcons (w : ℝ × Y) : Measurable (fun y : Fin n → ℝ × Y => (Fin.cons w y : Fin (n+1) → ℝ × Y)) := by
    rw [measurable_pi_iff]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using
        (measurable_const : Measurable fun _ : Fin n → ℝ × Y => w)
    · simpa only [Fin.cons_succ] using (measurable_pi_apply j :
        Measurable (fun y : Fin n → ℝ × Y => y j))
  have hS := realCDFSlater_measurable (n := n) b hb hI
  have hfM : Measurable f :=
    ((hS.comp (hcons z')).sub (hS.comp (hcons z))).pow_const 2
  have hDom : Integrable (fun y : Fin n → ℝ × Y => C * ∏ j, b (y j)^2)
      (Measure.pi fun _ : Fin n => volume.prod ν) :=
    (Integrable.fintype_prod (fun _ : Fin n => hI)).const_mul C
  have hPt (y : Fin n → ℝ × Y) : f y ≤ C * ∏ j, b (y j)^2 :=
    actualCellDifference_sq_pointwise (ν := ν) b z z' y
  have hFI : Integrable f (Measure.pi fun _ : Fin n => volume.prod ν) := by
    apply hDom.mono' hfM.aestronglyMeasurable
    exact Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt y
  calc
    _ ≤ ∫ y : Fin n → ℝ × Y, C * ∏ j, b (y j)^2
          ∂(Measure.pi fun _ : Fin n => volume.prod ν) := integral_mono hFI hDom hPt
    _ = C := by
      have hFubini := integral_fintype_prod_eq_prod
        (μ := fun _ : Fin n => (volume : Measure ℝ).prod ν)
        (fun (_ : Fin n) (p : ℝ × Y) => b p^2)
      rw [integral_const_mul, hFubini]
      simp only [hNorm, Finset.prod_const_one, mul_one]

end FermionicReservoir
