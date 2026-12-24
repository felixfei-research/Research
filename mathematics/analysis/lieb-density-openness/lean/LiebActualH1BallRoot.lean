import LiebActualH1DisjointPhysicalBalls

/-! A nonnegative nonzero compactly supported smooth bump produces
an actual admissible normalized density root on every positive-radius
ball, via the genuine standard Dirichlet completion. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X1" => (Fin 1→E)
local notation "R" => ActualDensityState m d

theorem actual_ball_smooth_root_state (c:E) (a:ℝ) (ha:0<a) :
    Nonempty (R (ball c a)) := by
  let c1:X1:=fun _=>c
  let f : ContDiffBump c1 := ⟨a/4,a/2,by positivity,by linarith⟩
  have hs:tsupport (f:X1→ℝ)⊆actualPhysicalProductDomain 0 (ball c a) := by
    rw [f.tsupport_eq]
    intro x hx i _
    change dist (x i) c<a
    have hh:dist x c1≤a/2:=Metric.mem_closedBall.mp hx
    have hj:dist (x i) c≤dist x c1 := by
      rw [dist_eq_norm,dist_eq_norm]
      exact norm_le_pi_norm (x-c1) i
    linarith
  let G:ActualH1SmoothTest (H:=ℝ) (actualPhysicalProductDomain 0 (ball c a)) :=
    ⟨f,f.contDiff,f.hasCompactSupport,hs⟩
  have hG:G.ambient∈actualH1ZeroSet (H:=ℝ) (actualPhysicalProductDomain 0 (ball c a)) :=
    subset_closure ⟨G,rfl⟩
  have hV: (G.ambient.1:X1→ℝ)=ᵐ[volume] G.value := (actual_H1_test_memLp G).1.coeFn_toLp
  have hPos:∀ᵐ x ∂volume,0≤G.ambient.1 x := by
    filter_upwards [hV] with x hx
    rw [hx]
    exact f.nonneg
  have h0 : G.ambient.1≠0 := by
    intro h
    have h0:(G.ambient.1:X1→ℝ)=ᵐ[volume] (0:X1→ℝ) := by rw [h]; exact Lp.coeFn_zero ℝ 2 volume
    have he: G.value=(0:X1→ℝ) := (G.smooth.continuous.ae_eq_iff_eq volume (continuous_const)).mp (hV.symm.trans h0)
    have hC:=congrFun he c1
    change f c1=0 at hC
    rw [f.one_of_mem_closedBall (by change dist c1 c1≤a/4; rw [dist_self]; positivity)] at hC
    norm_num at hC
  let b:=Real.sqrt ((m+2:ℕ):ℝ)/‖G.ambient.1‖
  have hb:0<b := div_pos (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr h0)
  refine ⟨⟨b • G.ambient,?_,?_,?_⟩⟩
  · change b • G.ambient∈actualH1ZeroSubmodule (H:=ℝ) (actualPhysicalProductDomain 0 (ball c a))
    exact Submodule.smul_mem _ _ hG
  · filter_upwards [Lp.coeFn_smul b G.ambient.1,hPos] with x hx hy
    change 0≤(b • G.ambient.1) x
    rw [hx]
    exact mul_nonneg hb.le hy
  · change (∫ x:X1,((b • G.ambient.1) x)^2)=_
    have hm:=actual_L2_class_norm_squared volume (b • G.ambient.1)
    simp only [Real.norm_eq_abs,sq_abs,norm_smul,Real.norm_eq_abs,abs_of_pos hb] at hm
    have he:b*‖G.ambient.1‖=Real.sqrt ((m+2:ℕ):ℝ) := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)
    exact hm.symm.trans (by rw [he,Real.sq_sqrt (by positivity)])

#print axioms actual_ball_smooth_root_state
end LiebFiniteSpinSewing
