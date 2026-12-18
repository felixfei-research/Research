import XYPressure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace MarginalXY

def cosCorrelation {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  (∫ θ : Fin n → ℝ, Real.exp (realEnergy K θ) * Real.cos (θ x-θ y) ∂angleProduct n) /
    realPartition K

lemma cosCorrelation_le_one {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) :
    cosCorrelation K x y ≤ 1 := by
  apply (div_le_iff₀ (realPartition_pos K)).2
  rw [one_mul]
  have h : Integrable (fun θ : Fin n → ℝ => Real.exp (realEnergy K θ) * Real.cos (θ x - θ y)) (angleProduct n) := by
    apply continuous_integrable_angle
    unfold realEnergy
    fun_prop
  apply integral_mono h (gibbs_integrable K)
  intro θ
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

theorem log_partition_bond_deriv {n : ℕ} (K D : Fin n → Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (realPartition (lineCoupling K D s)))
      (∑ p ∈ bonds n, D p.1 p.2 * cosCorrelation (lineCoupling K D t) p.1 p.2) t := by
  convert log_partition_line_hasDerivAt K D t using 1
  unfold cosCorrelation
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    filter_upwards with θ
    conv_rhs => unfold realEnergy; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold realEnergy
    ring
  · intro p _
    apply continuous_integrable_angle
    unfold realEnergy
    fun_prop

theorem log_partition_interaction_bound {n : ℕ} (K D W : Fin n → Fin n → ℝ)
    (hD : ∀ p ∈ bonds n, 0 ≤ D p.1 p.2)
    (hW : ∀ t ∈ Ioo (0:ℝ) 1, ∀ p ∈ bonds n,
      cosCorrelation (lineCoupling K D t) p.1 p.2 ≤ W p.1 p.2) :
    Real.log (realPartition (lineCoupling K D 1))-Real.log (realPartition K) ≤
      ∑ p ∈ bonds n, D p.1 p.2 * W p.1 p.2 := by
  let f := fun s => Real.log (realPartition (lineCoupling K D s))
  have hd (s : ℝ) : DifferentiableAt ℝ f s := (log_partition_bond_deriv K D s).differentiableAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f (show (0:ℝ)<1 by norm_num)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableWithinAt)
  rw [(log_partition_bond_deriv K D t).deriv] at he
  have hb := Finset.sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (hW t ht p hp) (hD p hp)
  rw [he] at hb
  have hz : lineCoupling K D 0 = K := by funext i j; simp [lineCoupling]
  simpa [f,hz] using hb

#print axioms log_partition_interaction_bound
end MarginalXY
