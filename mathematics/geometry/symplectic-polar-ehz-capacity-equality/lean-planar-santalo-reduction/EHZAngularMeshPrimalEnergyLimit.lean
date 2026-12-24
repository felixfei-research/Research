import EHZAngularMeshActualCellsAndIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

open scoped NNReal Asymptotics

noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace EHZQuarterTurn

def ehzAngularMeshHeight (h : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  h (ehzAngularCellLeft m t)
def ehzAngularMeshSlope (h : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (h (ehzAngularCellRight m t) - h (ehzAngularCellLeft m t)) / ehzAngularStep m

/-- Forward-cell slopes of the original function converge at every genuine
differentiability point, even when the point is a grid endpoint. -/
theorem ehzAngularMeshSlope_tendsto_at_derivative
    {h : ℝ → ℝ} {t c : ℝ} (ht : HasDerivAt h c t) :
    Tendsto (fun m : ℕ => ehzAngularMeshSlope h (m + 1) t) atTop (𝓝 c) := by
  let r : ℝ → ℝ := fun x => h x - h t - (x - t) * c
  have hor : r =o[𝓝 t] (fun x => x - t) := by
    simpa only [r, smul_eq_mul] using (hasDerivAt_iff_isLittleO.mp ht)
  let F : ℕ → ℝ := fun m => ehzAngularCellLeft (m + 1) t
  let G : ℕ → ℝ := fun m => ehzAngularCellRight (m + 1) t
  obtain ⟨hFl, hGl⟩ := ehzAngularCell_edges_tendsto t
  have hb (m : ℕ) := ehzAngularCell_bounds (m + 1) (Nat.succ_pos m) t
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hrem : ∀ᶠ x in 𝓝 t, ‖r x‖ ≤ (ε / 2) * ‖x - t‖ := hor.bound (half_pos hε)
  filter_upwards [hFl.eventually hrem, hGl.eventually hrem] with m hf hg
  let d := ehzAngularStep (m + 1)
  have hd : 0 < d := ehzAngularStep_pos (Nat.succ_pos m)
  have hw : G m - F m = d := (hb m).2.2
  have hFt : F m ≤ t := (hb m).1.le
  have hGt : t ≤ G m := (hb m).2.1
  have hf' : |r (F m)| ≤ (ε / 2) * |F m - t| := by simpa only [Real.norm_eq_abs] using hf
  have hg' : |r (G m)| ≤ (ε / 2) * |G m - t| := by simpa only [Real.norm_eq_abs] using hg
  have hEq : ehzAngularMeshSlope h (m + 1) t - c = (r (G m) - r (F m)) / d := by
    change (h (G m) - h (F m)) / d - c = _
    dsimp only [r]
    field_simp [hd.ne'] <;>
      nlinarith only [congrArg (fun z : ℝ => z * c) hw]
  rw [Real.dist_eq, hEq, abs_div, abs_of_pos hd]
  calc
    |r (G m) - r (F m)| / d ≤
        ((ε / 2) * |G m - t| + (ε / 2) * |F m - t|) / d :=
      div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hg' hf')) hd.le
    _ = ε / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hGt), abs_of_nonpos (sub_nonpos.mpr hFt)]
      field_simp [hd.ne'] <;>
        nlinarith only [hw, congrArg (fun z : ℝ => z * ε) hw]
    _ < ε := half_lt_self hε

theorem ehzAngularMeshSlope_abs_le {h : ℝ → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L h)
    (m : ℕ) (hm : 0 < m) (t : ℝ) :
    |ehzAngularMeshSlope h m t| ≤ (L : ℝ) := by
  have hd := ehzAngularStep_pos hm
  have hb := ehzAngularCell_bounds m hm t
  have hv : |h (ehzAngularCellRight m t) - h (ehzAngularCellLeft m t)| ≤
      (L : ℝ) * |ehzAngularCellRight m t - ehzAngularCellLeft m t| := by
    simpa only [Real.dist_eq] using hLip.dist_le_mul
      (ehzAngularCellRight m t) (ehzAngularCellLeft m t)
  unfold ehzAngularMeshSlope
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  simpa only [hb.2.2, abs_of_pos hd] using hv

/-- Both actual cell energies converge to the original angular energies.
The derivative may be merely a.e., and neither passed limit defines a new
notion of volume. -/
theorem ehzAngularMesh_square_energies_tendsto
    (h g : ℝ → ℝ) (L : ℝ≥0) (R : ℝ) (hLip : LipschitzWith L h) (hR : ∀ t, |h t| ≤ R)
    (hD : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt h (g t) t) :
    Tendsto (fun m : ℕ => ∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshHeight h (m + 1) t ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..(2 * Real.pi), h t ^ 2)) ∧
    Tendsto (fun m : ℕ => ∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshSlope h (m + 1) t ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..(2 * Real.pi), g t ^ 2)) := by
  have hHm (m : ℕ) : Measurable (ehzAngularMeshHeight h (m + 1)) :=
    hLip.continuous.measurable.comp (measurable_ehzAngularCellLeft (m + 1))
  have hSm (m : ℕ) : Measurable (ehzAngularMeshSlope h (m + 1)) :=
    ((hLip.continuous.measurable.comp (measurable_ehzAngularCellRight (m + 1))).sub
      (hLip.continuous.measurable.comp (measurable_ehzAngularCellLeft (m + 1)))).div_const _
  constructor
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => R ^ 2)
      (Eventually.of_forall (fun m => ((hHm m).pow_const 2).aestronglyMeasurable))
      (Eventually.of_forall (fun m => Eventually.of_forall (fun t _ => ?_)))
      intervalIntegrable_const (Eventually.of_forall (fun t _ => ?_))
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ehzAngularMeshHeight h (m + 1) t))
        (hR (ehzAngularCellLeft (m + 1) t)) 2
    · exact ((hLip.continuous.continuousAt.tendsto).comp
        (ehzAngularCell_edges_tendsto t).1).pow 2
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => (L : ℝ) ^ 2)
      (Eventually.of_forall (fun m => ((hSm m).pow_const 2).aestronglyMeasurable))
      (Eventually.of_forall (fun m => Eventually.of_forall (fun t _ => ?_)))
      intervalIntegrable_const (hD.mono (fun t ht _ => ?_))
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀
        (abs_nonneg (ehzAngularMeshSlope h (m + 1) t))
        (ehzAngularMeshSlope_abs_le hLip (m + 1) (Nat.succ_pos m) t) 2
    · exact (ehzAngularMeshSlope_tendsto_at_derivative ht).pow 2

theorem ehzAngularMesh_height_integral_exact (h : ℝ → ℝ) (m : ℕ) (hm : 0 < m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshHeight h m t ^ 2) =
      ehzAngularStep m * ∑ j ∈ Finset.range (4 * m), h (ehzAngularNode m j) ^ 2 :=
  ehzAngularMesh_step_integral m hm (fun j => h (ehzAngularNode m j) ^ 2)

theorem ehzAngularMesh_slope_integral_exact (h : ℝ → ℝ) (m : ℕ) (hm : 0 < m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshSlope h m t ^ 2) =
      (∑ j ∈ Finset.range (4 * m),
        (h (ehzAngularNode m ((j : ℤ) + 1)) - h (ehzAngularNode m j)) ^ 2) /
      ehzAngularStep m := by
  have hpos := ehzAngularStep_pos hm
  rw [show (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshSlope h m t ^ 2) =
      ehzAngularStep m * ∑ j ∈ Finset.range (4 * m),
        ((h (ehzAngularNode m ((j : ℤ) + 1)) - h (ehzAngularNode m j)) / ehzAngularStep m) ^ 2
      from ehzAngularMesh_step_integral m hm (fun j =>
        ((h (ehzAngularNode m (j + 1)) - h (ehzAngularNode m j)) / ehzAngularStep m) ^ 2)]
  simp_rw [div_pow, ← Finset.sum_div]
  field_simp [hpos.ne'] <;> ring

/-- Rewrite the exact finite area using the very same positive step in both
integrals. This is the discrete energy identity before any limit. -/
theorem actualUniformTangentPolygon_real_area_integrals
    (K : Set RealPlane) (hK : IsCompact K) (hne : K.Nonempty) (m : ℕ) (hm : 0 < m)
    (hPer : Function.Periodic (actualPlanarAngularSupport K) Real.pi)
    (hPos : ∀ t, 0 < actualPlanarAngularSupport K t) :
    let d := ehzAngularStep m
    let h := actualPlanarAngularSupport K
    (volume : Measure RealPlane).real (actualUniformTangentPolygon K m) =
      (1 - Real.cos d) / (d * Real.sin d) *
        (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshHeight h m t ^ 2) -
      d / (2 * Real.sin d) *
        (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshSlope h m t ^ 2) := by
  let d := ehzAngularStep m
  let h := actualPlanarAngularSupport K
  have hd : 0 < d := ehzAngularStep_pos hm
  have hs : 0 < Real.sin d :=
    Real.sin_pos_of_pos_of_lt_pi hd (ehzAngularStep_lt_pi hm)
  change _ = (1 - Real.cos d) / (d * Real.sin d) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshHeight h m t ^ 2) -
    d / (2 * Real.sin d) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), ehzAngularMeshSlope h m t ^ 2)
  rw [actualUniformTangentPolygon_real_area_mesh_formula K hK hne m hm hPer hPos,
    ehzAngularMesh_height_integral_exact h m hm, ehzAngularMesh_slope_integral_exact h m hm]
  change (1 - Real.cos d) / Real.sin d * _ - 1 / (2 * Real.sin d) * _ = _
  dsimp only [h, d]
  field_simp [(ehzAngularStep_pos hm).ne', hs.ne'] <;> ring

theorem ehzAngular_area_factor_tendsto :
    Tendsto (fun m : ℕ =>
      let d := ehzAngularStep (m + 1)
      (1 - Real.cos d) / (d * Real.sin d)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hD := ehzAngularStep_tendsto_zero
  have hD2 : Tendsto (fun m : ℕ => ehzAngularStep (m + 1) / 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hD.div_const 2
  have hS : Tendsto (fun m : ℕ => Real.sinc (ehzAngularStep (m + 1) / 2))
      atTop (𝓝 1) := by
    simpa only [Real.sinc_zero] using (Real.continuous_sinc.continuousAt.tendsto.comp hD2)
  have hC : Tendsto (fun m : ℕ => Real.cos (ehzAngularStep (m + 1) / 2))
      atTop (𝓝 1) := by
    simpa only [Real.cos_zero] using (Real.continuous_cos.continuousAt.tendsto.comp hD2)
  have hgot := hS.div (hC.const_mul (2 : ℝ)) (by norm_num : (2 : ℝ) * 1 ≠ 0)
  simp only [mul_one] at hgot
  refine hgot.congr' (Eventually.of_forall (fun m => ?_))
  let d := ehzAngularStep (m + 1)
  have hd : 0 < d := ehzAngularStep_pos (Nat.succ_pos m)
  have hdp : d < Real.pi := ehzAngularStep_lt_pi (Nat.succ_pos m)
  have hs0 : 0 < Real.sin (d / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hd) (by linarith only [hdp, Real.pi_pos])
  have hc0 : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hd, Real.pi_pos], by linarith only [hdp]⟩
  have hsin : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
    conv_lhs => rw [show d = 2 * (d / 2) by ring]
    exact Real.sin_two_mul (d / 2)
  have hcos : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
    have he : d = 2 * (d / 2) := by ring
    conv_lhs => rw [he, Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (d / 2)]
  change Real.sinc (d / 2) / (2 * Real.cos (d / 2)) = (1 - Real.cos d) / (d * Real.sin d)
  rw [Real.sinc_of_ne_zero (half_pos hd).ne', hsin, hcos]
  field_simp [hd.ne', hs0.ne', hc0.ne'] <;> ring

theorem ehzAngular_slope_factor_tendsto :
    Tendsto (fun m : ℕ =>
      let d := ehzAngularStep (m + 1)
      d / (2 * Real.sin d)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hS : Tendsto (fun m : ℕ => Real.sinc (ehzAngularStep (m + 1))) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero] using
      (Real.continuous_sinc.continuousAt.tendsto.comp ehzAngularStep_tendsto_zero)
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hgot := hOne.div (hS.const_mul (2 : ℝ))
    (by norm_num : (2 : ℝ) * 1 ≠ 0)
  have hgot' : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * Real.sinc (ehzAngularStep (m + 1))))
      atTop (𝓝 ((1 : ℝ) / 2)) := by simpa only [mul_one] using hgot
  refine hgot'.congr' (Eventually.of_forall (fun m => ?_))
  let d := ehzAngularStep (m + 1)
  have hd : 0 < d := ehzAngularStep_pos (Nat.succ_pos m)
  have hs : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd
    (ehzAngularStep_lt_pi (Nat.succ_pos m))
  change (1 : ℝ) / (2 * Real.sinc d) = d / (2 * Real.sin d)
  rw [Real.sinc_of_ne_zero hd.ne']
  field_simp [hd.ne', hs.ne'] <;> ring

#print axioms ehzAngularMesh_square_energies_tendsto
#print axioms actualUniformTangentPolygon_real_area_integrals

end EHZQuarterTurn
