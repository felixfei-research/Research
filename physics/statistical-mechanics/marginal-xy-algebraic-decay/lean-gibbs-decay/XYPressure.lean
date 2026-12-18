import XYGibbs
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace MarginalXY

def lineCoupling {n : ℕ} (K D : Fin n → Fin n → ℝ) (t : ℝ) :=
  fun i j => K i j + t * D i j

lemma energy_along_line {n : ℕ} (K D : Fin n → Fin n → ℝ) (t : ℝ) (θ : Fin n → ℝ) :
    realEnergy (lineCoupling K D t) θ = realEnergy K θ + t*realEnergy D θ := by
  unfold lineCoupling realEnergy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem partition_line_hasDerivAt {n : ℕ} (K D : Fin n → Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => realPartition (lineCoupling K D s))
      (∫ θ, Real.exp (realEnergy (lineCoupling K D t) θ) * realEnergy D θ ∂angleProduct n) t := by
  let F := fun (s : ℝ) (θ : Fin n → ℝ) => Real.exp (realEnergy (lineCoupling K D s) θ)
  let F' := fun s θ => F s θ * realEnergy D θ
  let C := Real.exp (budget K + (|t|+1)*budget D) * budget D
  have hC : Integrable (fun _ : Fin n → ℝ => C) (angleProduct n) := integrable_const _
  have hd (s : ℝ) (θ : Fin n → ℝ) : HasDerivAt (fun r => F r θ) (F' s θ) s := by
    simp only [F,F',energy_along_line]
    simpa [mul_comm] using (((hasDerivAt_id s).mul_const (realEnergy D θ)).const_add (realEnergy K θ)).exp
  have hb (s : ℝ) (hs : s ∈ ball t 1) (θ : Fin n → ℝ) : ‖F' s θ‖ ≤ C := by
    have hs' : |s| ≤ |t|+1 := by
      have hst : |s-t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      linarith [abs_sub_abs_le_abs_sub s t]
    have hk := energy_abs_le K θ
    have hd' := energy_abs_le D θ
    have hbudget : 0 ≤ budget D := (abs_nonneg _).trans hd'
    have he : realEnergy K θ + s*realEnergy D θ ≤ budget K + (|t|+1)*budget D := by
      calc
        _ ≤ |realEnergy K θ|+|s*realEnergy D θ| := add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ _ := by rw [abs_mul]; exact add_le_add hk (mul_le_mul hs' hd' (abs_nonneg _) (by positivity))
    simp only [F', F, C, energy_along_line, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr he) hd' (abs_nonneg _) (Real.exp_pos _).le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := t)
    (ε := (1:ℝ)) (by norm_num)
    (Eventually.of_forall fun s => (gibbs_integrable (lineCoupling K D s)).aestronglyMeasurable)
    (gibbs_integrable _) ?_ (ae_of_all _ fun θ s hs => hb s hs θ) hC
    (ae_of_all _ fun θ s _ => hd s θ)).2
  apply Continuous.aestronglyMeasurable
  unfold F' F realEnergy
  fun_prop

theorem log_partition_line_hasDerivAt {n : ℕ} (K D : Fin n → Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (realPartition (lineCoupling K D s)))
      ((∫ θ, Real.exp (realEnergy (lineCoupling K D t) θ) * realEnergy D θ ∂angleProduct n) /
        realPartition (lineCoupling K D t)) t :=
  (partition_line_hasDerivAt K D t).log (realPartition_pos _).ne'

#print axioms log_partition_line_hasDerivAt
end MarginalXY
