import RobinUniformPoincareCore
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
theorem uniform_convex_mean_zero_poincare (A : Region dim) {c : Point dim} {r R : ℝ}
    (hr : 0<r) (hR : 0≤R) (hRadiusA : ∀ z∈A.carrier,‖z-c‖≤R) :
    ∃ C : ℝ,0<C ∧ ∀ (D : Region dim),D.carrier⊆A.carrier→ball c r⊆D.carrier→
      ∀ u : H1 D,⟪constantBulk D,H1Mass D u⟫_ℝ=0→
      ‖H1Mass D u‖^2≤C*(∑ i : Fin dim,‖partialMap D.carrier i u.val‖^2) := by
  by_contra! H
  have H' (n : ℕ) : ∃ D : Region dim,D.carrier⊆A.carrier ∧ ball c r⊆D.carrier ∧
      ∃ u : H1 D,⟪constantBulk D,H1Mass D u⟫_ℝ=0 ∧
      ((n:ℝ)+1)*(∑ i : Fin dim,‖partialMap D.carrier i u.val‖^2)<‖H1Mass D u‖^2 :=
    H ((n:ℝ)+1) (by positivity)
  choose D hDA hb u hμ hG using H'
  have hpos (n : ℕ) : 0<‖H1Mass (D n) (u n)‖ := by
    have H := hG n
    have H0 : 0≤((n:ℝ)+1)*(∑ i : Fin dim,‖partialMap (D n).carrier i (u n).val‖^2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _=>sq_nonneg ‖partialMap (D n).carrier i (u n).val‖))
    have H' := H0.trans_lt H
    have hn : 0≤‖H1Mass (D n) (u n)‖ := norm_nonneg _
    nlinarith only [H',hn]
  let w (n : ℕ) := ‖H1Mass (D n) (u n)‖⁻¹ • u n
  have hw (n : ℕ) : ‖H1Mass (D n) (w n)‖=1 := by
    unfold w
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos n)),inv_mul_cancel₀ (hpos n).ne']
  have hm (n : ℕ) : ⟪constantBulk (D n),H1Mass (D n) (w n)⟫_ℝ=0 := by
    unfold w
    rw [map_smul,real_inner_smul_right,hμ,mul_zero]
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht1 (n : ℕ) : t n≤1 := by
    exact (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2 (by simp)
  have hg (n : ℕ) : (∑ i : Fin dim,‖partialMap (D n).carrier i (w n).val‖^2)≤t n := by
    let m:=‖H1Mass (D n) (u n)‖
    have hm0 : 0<m := hpos n
    have HH := hG n
    change ((n:ℝ)+1)*(∑ i : Fin dim,‖partialMap (D n).carrier i (u n).val‖^2)<m^2 at HH
    have he (i : Fin dim) : ‖partialMap (D n).carrier i (w n).val‖^2=
        m⁻¹^2*‖partialMap (D n).carrier i (u n).val‖^2 := by
      change ‖partialMap (D n).carrier i (m⁻¹ • (u n).val)‖^2=_
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm0),mul_pow]
    simp_rw [he,←Finset.mul_sum]
    change _≤1/((n:ℝ)+1)
    have Hlt : (∑ i : Fin dim,‖partialMap (D n).carrier i (u n).val‖^2)<m^2/((n:ℝ)+1) := by
      apply (lt_div_iff₀ (show 0<(n:ℝ)+1 by positivity)).2
      rw [mul_comm]
      exact HH
    have Hle := mul_le_mul_of_nonneg_left Hlt.le (sq_nonneg m⁻¹)
    apply Hle.trans_eq
    field_simp
  exact no_degenerate_mean_zero_sequence A D hDA hr hR hb hRadiusA w hw hm t ht ht1 hg
#print axioms uniform_convex_mean_zero_poincare
end RobinFull
