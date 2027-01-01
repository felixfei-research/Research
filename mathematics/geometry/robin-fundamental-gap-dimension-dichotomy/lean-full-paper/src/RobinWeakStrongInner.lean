import RobinWeakFormsMatrices
import RobinMulLpConvergence
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
theorem real_weak_strong_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : ℕ→H) (u₀ v₀ : H) (C : ℝ) (hC : 0≤C)
    (hU : Tendsto u atTop (𝓝 u₀)) (hV : ∀ L : H→L[ℝ]ℝ,Tendsto (fun n=>L (v n)) atTop (𝓝 (L v₀)))
    (hB : ∀ n,‖v n‖≤C) :
    Tendsto (fun n=>⟪u n,v n⟫_ℝ) atTop (𝓝 ⟪u₀,v₀⟫_ℝ) := by
  have H:=hV (innerSL ℝ u₀)
  have hE : Tendsto (fun n=>⟪u n-u₀,v n⟫_ℝ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := ((hU.sub (tendsto_const_nhds (x:=u₀))).norm.const_mul C)
    rw [sub_self,norm_zero,mul_zero] at h
    apply squeeze_zero (fun _=>norm_nonneg _) _ h
    intro n
    exact (abs_real_inner_le_norm _ _).trans (by rw [mul_comm C];exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))
  have h:=hE.add H
  simpa [inner_sub_left,show (fun n=>⟪u n-u₀,v n⟫_ℝ+⟪u₀,v n⟫_ℝ)=(fun n=>⟪u n,v n⟫_ℝ) by funext n;rw [inner_sub_left];ring] using h
theorem real_weak_inner_determined {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (h : ∀ w : H,⟪w,u⟫_ℝ=⟪w,v⟫_ℝ) : u=v := by
  have H:=h (u-v)
  have E : ⟪u-v,u-v⟫_ℝ=0:=by rw [inner_sub_right,H,sub_self]
  rw [real_inner_self_eq_norm_sq] at E
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp E))
variable {dim : ℕ}
theorem ambient_cut_inner_swap (D A : Region dim) (u v : BulkL2 A.carrier) :
    ⟪ambientCut D A u,v⟫_ℝ=⟪u,ambientCut D A v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ambient_cut_ae D A u,ambient_cut_ae D A v] with z hu hv
  rw [hu,hv]
  by_cases hz:z∈D.carrier <;> simp [hz,RCLike.inner_apply,mul_comm]
theorem ambient_cut_limit_weak (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (u : ∀ n,BulkL2 (D n).carrier) (v : BulkL2 A.carrier)
    (C : ℝ) (hC : 0≤C) (hB : ∀ n,‖ambientEmbed (D n) A (u n)‖≤C)
    (hw : ∀ L : BulkL2 A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientEmbed (D n) A (u n))) atTop (𝓝 (L v))) :
    ambientCut K A v=v := by
  apply real_weak_inner_determined
  intro w
  have H := real_weak_strong_inner (fun n=>ambientCut (D n) A w) (fun n=>ambientEmbed (D n) A (u n)) (ambientCut K A w) v
    C hC (ambient_cut_fixed_strong A D K hD w) hw hB
  have hE : (fun n=>⟪ambientCut (D n) A w,ambientEmbed (D n) A (u n)⟫_ℝ)=
      (fun n=>⟪w,ambientEmbed (D n) A (u n)⟫_ℝ) := by
    funext n
    rw [ambient_cut_inner_swap,ambient_cut_embed]
  rw [hE,ambient_cut_inner_swap] at H
  exact tendsto_nhds_unique H (hw (innerSL ℝ w))
#print axioms real_weak_strong_inner
#print axioms real_weak_inner_determined
#print axioms ambient_cut_inner_swap
#print axioms ambient_cut_limit_weak
end RobinFull
