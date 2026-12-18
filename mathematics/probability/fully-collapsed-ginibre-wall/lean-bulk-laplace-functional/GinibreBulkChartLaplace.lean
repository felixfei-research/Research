import GinibreBulkLaplaceLimit

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

lemma bulkFiniteLaplace_zero (n : ℕ) (y₀ a : ℝ) : bulkFiniteLaplace n y₀ a (fun _ => 0) = 1 := by
  rw [bulk_actual_finite_Laplace_series n y₀ a _ measurable_const (by simp)]
  rw [tsum_eq_single 0]
  · unfold bulkPlainWeightedMoment bulkCorrDet bulkPhysicalMu
    simp [Measure.real,Measure.pi_univ]
  · intro k hk
    have h₀ : Nonempty (Fin k) := ⟨⟨0,Nat.pos_of_ne_zero hk⟩⟩
    unfold bulkPlainWeightedMoment
    simp [zero_pow hk]

lemma bulk_actual_density_total (n : ℕ) (y₀ a : ℝ) :
    (∫ x : Fin (n+1) → ℝ × ℝ, bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x ∂bulkPhysicalMu (n+1)) =
      ((n+1:ℕ).factorial:ℂ) := by
  have hT := bulkFiniteLaplace_zero n y₀ a
  unfold bulkFiniteLaplace at hT
  simp only [add_zero,Finset.prod_const_one,one_mul] at hT
  exact (inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.factorial_ne_zero (n+1))).mp hT |>.trans (mul_one _)

def bulkConditionalChartLaplace (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) : ℂ :=
  (∫ x : Fin (n+1) → ℝ × ℝ,
    (∏ i, (1+h (x i))) *
      ((dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)) : ℝ):ℂ) ∂bulkPhysicalMu (n+1)) /
    (∫ x : Fin (n+1) → ℝ × ℝ,
      ((dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)) : ℝ):ℂ) ∂bulkPhysicalMu (n+1))

lemma bulkKernel_officialDensity_factor_pos (n : ℕ) (a : ℝ) (i : Fin (n+1)) :
    0 < bulkModeRowScale n a i := by
  unfold bulkModeRowScale
  have hn := bulkN_pos n
  have hi := wallNorm_pos (bulkN n) hn i.val
  positivity

theorem bulk_finite_Laplace_is_conditional_chart (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) :
    bulkConditionalChartLaplace n y₀ a h = bulkFiniteLaplace n y₀ a h := by
  let c : ℂ := (∏ i : Fin (n+1), (bulkModeRowScale n a i:ℂ))^2 *
    (wallGramExp (n+1) (bulkN n) a).det
  have hconst (x : Fin (n+1) → ℝ × ℝ) :
      (dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)):ℂ) =
        c * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x := by
    rw [bulk_actual_wall_density_identity]
    unfold c bulkCorrDet bulkPhysicalK
    ring
  have hc : c ≠ 0 := by
    unfold c
    apply mul_ne_zero
    · apply pow_ne_zero
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact Complex.ofReal_ne_zero.mpr (bulkKernel_officialDensity_factor_pos n a i).ne'
    · exact ((Matrix.isUnit_iff_isUnit_det _).mp (bulkOfficialMatrix_isUnit n y₀ a)).ne_zero
  unfold bulkConditionalChartLaplace bulkFiniteLaplace
  simp_rw [hconst]
  have hp (x : Fin (n+1) → ℝ × ℝ) : (∏ i, (1+h (x i))) *
      (c * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x) =
      c * ((∏ i, (1+h (x i))) * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x) := by ring
  simp_rw [hp,integral_const_mul]
  rw [bulk_actual_density_total]
  field_simp [hc]

theorem bulk_actual_conditioned_chart_Laplace_limit (y₀ a L : ℝ) (ha : √2 ≤ a) (hy : y₀^2 < 2)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L) (hsupp : ∀ x ∉ S, h x = 0) :
    Tendsto (fun n => bulkConditionalChartLaplace n y₀ a h) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) h
        (fun x y => bulkPrintedKernel y₀ a x.1 x.2 y.1 y.2))) := by
  simp_rw [bulk_finite_Laplace_is_conditional_chart]
  exact bulk_actual_finite_Laplace_compact_limit y₀ a L ha hy h hm hb S hS hfin hcoord hsupp

#print axioms bulk_actual_conditioned_chart_Laplace_limit
end
end GinibreWall
