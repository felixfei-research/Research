import RobinConvexSeparation
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem convex_near_ball (K L : Set (Point dim)) (hL : IsCompact L) (hcv : Convex ℝ L) (hne : L.Nonempty)
    {c : Point dim} {r ε : ℝ} (hε : 0<ε) (hball : ball c r⊆K)
    (hNear : ∀ z∈K,∃ y∈L,dist z y<ε) :
    ball c (r-ε)⊆interior L := by
  apply interior_maximal _ isOpen_ball
  intro x hx
  by_contra hn
  obtain ⟨p,hp,hMin,hSupport⟩:=compact_convex_nearest_support L hL hcv hne x
  let d := x-p
  have hd : 0<‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>hn (h ▸ hp)))
  let t := (ε+(r-dist x c))/2
  have ht : ε<t := by
    have H := mem_ball.mp hx
    dsimp [t]
    linarith
  have ht0 : 0<t := hε.trans ht
  have htr : dist x c+t<r := by
    have H:=mem_ball.mp hx
    dsimp [t]
    linarith
  let q := x+(t/‖d‖)•d
  have hq : q∈ball c r := by
    rw [mem_ball,dist_eq_norm]
    have H : q-c=(x-c)+(t/‖d‖)•d := by dsimp [q]; module
    rw [H]
    apply lt_of_le_of_lt (norm_add_le _ _) 
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ht0 hd),div_mul_cancel₀ _ hd.ne',←dist_eq_norm]
    exact htr
  obtain ⟨y,hy,hyq⟩:=hNear q (hball hq)
  have H := hSupport y hy
  have hI : ⟪d,q-p⟫_ℝ=‖d‖^2+t*‖d‖ := by
    have H0 : q-p=d+(t/‖d‖)•d := by dsimp [q,d]; module
    rw [H0,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hC := real_inner_le_norm d (q-y)
  have hQ : q-p=(q-y)+(y-p) := by module
  rw [hQ,inner_add_right] at hI
  change ⟪d,y-p⟫_ℝ≤0 at H
  rw [←dist_eq_norm q y] at hC
  have hC' := mul_lt_mul_of_pos_left hyq hd
  nlinarith [mul_pos (sub_pos.mpr ht) hd]
#print axioms convex_near_ball
end RobinFull
