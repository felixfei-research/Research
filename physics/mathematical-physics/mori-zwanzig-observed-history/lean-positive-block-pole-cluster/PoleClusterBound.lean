import PoleBias

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function MeasureTheory Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "Mat" => Matrix I I ℂ

theorem invertible_of_neumann_relative {A B : Mat}
    (ha : A.det≠0) (h : ‖A⁻¹*(B-A)‖<1) : B.det≠0 := by
  have HA := isUnit_iff_ne_zero.mpr ha
  have he : A * (1 - -(A⁻¹*(B-A))) = B := by
    rw [sub_neg_eq_add,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ HA,Matrix.one_mul,add_sub_cancel]
  rw [← he]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (((Matrix.isUnit_iff_isUnit_det _).mpr HA).mul
      (isUnit_one_sub_of_norm_lt_one (by simpa only [norm_neg] using h))))

theorem cluster_from_uniform_error (F G : ℂ→Mat) (r k ε : ℝ)
    (hr : 0<r) (hk : 0<k) (hε : 0<ε) (hsmall : 2*k*ε≤r)
    (fa : ∀ z∈closedBall 0 r, ∀ i j, AnalyticAt ℂ (fun w => F w i j) z)
    (ga : ∀ z∈closedBall 0 r, ∀ i j, AnalyticAt ℂ (fun w => G w i j) z)
    (H : ∀ z∈closedBall 0 r, ‖G z-F z‖≤ε)
    (HF : ∀ z, 0<‖z‖ → ‖z‖≤r → (F z).det≠0 ∧ ‖(F z)⁻¹‖≤k/‖z‖)
    (m : ℕ) (hM : analyticOrderAt (fun z => (F z).det) 0 = (m:ℕ∞)) :
    zeroCount (fun z => (G z).det) 0 (2*k*ε) = m ∧
      (∀ z, 2*k*ε≤‖z‖ → ‖z‖≤r → (G z).det≠0) := by
  have hr0 : 0<2*k*ε := by positivity
  have hn (z : ℂ) (hz : 2*k*ε≤‖z‖) (h₂ : ‖z‖≤r) :
      (F z).det≠0 ∧ ‖(F z)⁻¹*(G z-F z)‖<1 := by
    have Z := hr0.trans_le hz
    have HB : z∈closedBall (0:ℂ) r := by simpa [mem_closedBall,dist_eq_norm] using h₂
    refine ⟨(HF z Z h₂).1,?_⟩
    calc
      _ ≤ ‖(F z)⁻¹‖ * ‖G z-F z‖ := norm_mul_le _ _
      _ ≤ (k/‖z‖)*ε := mul_le_mul (HF z Z h₂).2 (H z HB) (norm_nonneg _) (by positivity)
      _ < 1 := by
        rw [div_mul_eq_mul_div,div_lt_iff₀ Z,one_mul]
        nlinarith [mul_pos hk hε]
  have hB : closedBall (0:ℂ) (2*k*ε) ⊆ closedBall 0 r := closedBall_subset_closedBall hsmall
  have FF (z : ℂ) (hz : z ∈ sphere 0 (2*k*ε)) :
      (F z).det ≠ 0 ∧ ‖(F z)⁻¹*(G z-F z)‖<1 := by
    have eQ : ‖z‖=2*k*ε := by simpa [mem_sphere,dist_eq_norm] using hz
    exact hn z eQ.ge (eQ.le.trans hsmall)
  have HA := matrix_contour_count 0 hr0 (fun z hz => fa z (hB hz)) (fun z hz => ga z (hB hz))
    ((matrix_analyticOnNhd_from_entries (fun z hz => fa z (hB (sphere_subset_closedBall hz)))).continuousOn)
    ((matrix_analyticOnNhd_from_entries (fun z hz => ga z (hB (sphere_subset_closedBall hz)))).continuousOn)
    (fun z hz => (FF z hz).1) (fun z hz => (FF z hz).2)
  have FC := divisor_count_single hr0 (fun z hz => analytic_det_entries (fa z (hB hz)))
    (fun z hz hn => (HF z (norm_pos_iff.mpr hn) (by simpa [mem_closedBall,dist_eq_norm] using hB hz)).1) m hM
  exact ⟨HA.trans FC,fun z hz h => invertible_of_neumann_relative (hn z hz h).1 (hn z hz h).2⟩

#print axioms cluster_from_uniform_error
end MZPoleCluster
