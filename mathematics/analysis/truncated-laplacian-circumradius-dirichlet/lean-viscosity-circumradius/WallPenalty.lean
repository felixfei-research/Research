import ViscosityChart
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
theorem exists_wall_penalty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b ε : ℝ} (hab : a ≤ b) (he : 0 < ε)
    {u : ℝ × E → ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hu : LowerSemicontinuousOn u (Icc a b ×ˢ Metric.closedBall 0 ε))
    (hpos : ∀ z ∈ Icc a b ×ˢ Metric.closedBall 0 ε, 0 < u z) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ z ∈ Icc a b ×ˢ Metric.closedBall (0:E) ε,
      ε ≤ ‖z.2‖ → w z.1 * Real.exp (-P * ‖z.2‖^2) ≤ u z := by
  have hK := isCompact_Icc (a := a) (b := b) |>.prod (isCompact_closedBall (0:E) ε)
  obtain ⟨k,hk,hmin⟩ := lsc_attains_min_of_bounded_below hK
    (isClosed_Icc.prod Metric.isClosed_closedBall)
    ⟨(a,0), ⟨⟨le_rfl,hab⟩,Metric.mem_closedBall_self he.le⟩⟩ hu
    (l := 0) (fun z hz => (hpos z hz).le)
  obtain ⟨j,hj,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hw.continuousOn
  let B := max 0 (w j)
  let A := B / u k
  have hkpos := hpos k hk
  have hA : 0 ≤ A := div_nonneg (le_max_left _ _) hkpos.le
  let P := A / ε^2
  have hP : 0 ≤ P := div_nonneg hA (sq_nonneg _)
  refine ⟨P,hP,?_⟩
  intro z hz hz'
  have h1 : A ≤ P * ‖z.2‖^2 := by
    calc
      A = P * ε^2 := (div_mul_cancel₀ _ (pow_ne_zero _ he.ne')).symm
      _ ≤ P * ‖z.2‖^2 := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z.2]) hP
  have h2 : A ≤ Real.exp (P * ‖z.2‖^2) :=
    h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    w z.1 * Real.exp (-P * ‖z.2‖^2) ≤ B * Real.exp (-P * ‖z.2‖^2) :=
      mul_le_mul_of_nonneg_right ((hmax hz.1).trans (le_max_right _ _)) (Real.exp_pos _).le
    _ ≤ u k := by
      rw [neg_mul,Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ hkpos).1 h2
      simpa [A,mul_comm] using h
    _ ≤ u z := hmin z hz
end TruncatedCircumradius
