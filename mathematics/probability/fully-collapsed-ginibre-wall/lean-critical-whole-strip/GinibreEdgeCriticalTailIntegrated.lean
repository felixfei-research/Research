import GinibreEdgeCriticalTailEval
import GinibreEdgeCriticalCaccioppoli
import GinibreEdgeStripTrace

open MeasureTheory Filter Set
open scoped Topology ENNReal Real SchwartzMap InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2600000

lemma edgeCritical_ratio_sq (n : ℕ) : edgeRatio n ^ 2 = (edgeDen n)⁻¹ := by
  unfold edgeRatio
  rw [inv_pow,edgeScale_sq]

lemma edgeCritical_evalCoeff_bound (n j : ℕ) (v : ℝ) :
    (edgeTailEvalCoeff n j v)^2 ≤ 2*(edgeDen n)⁻¹ *
       ((deriv (edgeModeReal n j) v)^2 + (edgeDen n)⁻¹*v^2*(edgeModeReal n j v)^2) := by
  unfold edgeTailEvalCoeff
  have hr := edgeCritical_ratio_sq n
  calc
    _ ≤ 2*((edgeRatio n * deriv (edgeModeReal n j) v)^2 +
        ((edgeDen n)⁻¹*v*edgeModeReal n j v)^2) := by
      nlinarith [sq_nonneg (edgeRatio n * deriv (edgeModeReal n j) v-
        (edgeDen n)⁻¹*v*edgeModeReal n j v)]
    _ = _ := by rw [mul_pow,hr]; ring

lemma edgeCritical_real_mode_sq_integrable (n j : ℕ) :
    Integrable (fun v => (edgeModeReal n j v)^2) := by
  simpa only [pow_two] using edgeTail_realSchwartz_mul_integrable (edgeModeReal n j) (edgeModeReal n j)

lemma edgeCritical_real_mode_energy_integrable (n j : ℕ) :
    Integrable (fun v => (deriv (edgeModeReal n j) v)^2 +
      (edgeDen n)⁻¹*v^2*(edgeModeReal n j v)^2) := by
  let f := edgeModeReal n j
  let f₁ := SchwartzMap.derivCLM ℝ f
  obtain ⟨g,hg⟩ := edgeTail_schwartzWeight f
  have h := (edgeTail_realSchwartz_mul_integrable f₁ f₁).add
    ((edgeTail_realSchwartz_mul_integrable g g).const_mul (edgeDen n)⁻¹)
  convert h using 1
  funext v
  change (f₁ v)^2+(edgeDen n)⁻¹*v^2*(f v)^2 = f₁ v*f₁ v+(edgeDen n)⁻¹*(g v*g v)
  rw [hg]
  ring

lemma edgeCritical_real_mode_defect_integrable (n j : ℕ) :
    Integrable (fun v => (edgeTailEvalCoeff n j v)^2) := by
  have h := (edgeCritical_real_mode_energy_integrable n j).const_mul (2*(edgeDen n)⁻¹)
  apply h.mono'
  · unfold edgeTailEvalCoeff
    have hc : Continuous (deriv (edgeModeReal n j)) :=
      (SchwartzMap.derivCLM ℝ (edgeModeReal n j)).continuous
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [] with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact edgeCritical_evalCoeff_bound n j v

theorem edgeCritical_eval_diag_mode_sum (n : ℕ) (v : ℝ) :
    (edgeProjectionKernel n v v).re = ∑ j ∈ Finset.range (n+1), (edgeModeReal n j v)^2 := by
  unfold edgeProjectionKernel
  simp_rw [←edgeModeReal_coe,show ∀ x : ℝ, star (x:ℂ) = (x:ℂ) from Complex.conj_ofReal]
  norm_cast
  simp only [pow_two]

theorem edgeCritical_integrated_eval_defect (s : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ,
      ∫ v in Ioi s, ‖edgeRaise n (edgeRawEval n v)-Real.sqrt 2 • edgeRawEval n v‖^2 ≤
        C*(edgeDen n)⁻¹*∫ v in Ioi (s-1), (edgeProjectionKernel n v v).re := by
  obtain ⟨A,hA,hAb⟩ := edgeCritical_mode_right_energy s
  refine ⟨2*A,by positivity,?_⟩
  intro n
  simp_rw [edgeCritical_eval_defect_sq,edgeCritical_eval_diag_mode_sum]
  rw [integral_finset_sum _ (fun j _ => (edgeCritical_real_mode_defect_integrable n j).integrableOn),
    integral_finset_sum _ (fun j _ => (edgeCritical_real_mode_sq_integrable n j).integrableOn),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hun := hAb n j (Finset.mem_range.mp hj)
  have hD : 0 ≤ 2*(edgeDen n)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr (edgeDen_pos n).le)
  calc
    _ ≤ ∫ v in Ioi s, 2*(edgeDen n)⁻¹ *
        ((deriv (edgeModeReal n j) v)^2 + (edgeDen n)⁻¹*v^2*(edgeModeReal n j v)^2) :=
      integral_mono (edgeCritical_real_mode_defect_integrable n j).integrableOn
        ((edgeCritical_real_mode_energy_integrable n j).const_mul _).integrableOn
        (edgeCritical_evalCoeff_bound n j)
    _ = _ := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hun hD).trans_eq (by ring)

#print axioms edgeCritical_integrated_eval_defect
end
end GinibreWall
