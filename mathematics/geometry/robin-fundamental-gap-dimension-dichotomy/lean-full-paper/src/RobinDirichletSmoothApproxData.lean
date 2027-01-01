import RobinDirichletSupportContract
import RobinLocalMollifyStrong
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
def dirichletScale (n : ℕ) : ℝ := (SharpSteklov.steklovScale n)⁻¹
theorem dirichlet_scale_pos (n : ℕ) : 0<dirichletScale n := inv_pos.mpr (SharpSteklov.steklov_scale_pos n)
theorem dirichlet_scale_ge_one (n : ℕ) : 1≤dirichletScale n :=
  one_le_inv₀ (SharpSteklov.steklov_scale_pos n) |>.2 (SharpSteklov.steklov_scale_lt_one n).le
theorem dirichlet_scale_tendsto : Tendsto dirichletScale atTop (𝓝 1) := by
  simpa [dirichletScale] using SharpSteklov.steklov_scale_tendsto.inv₀ (by norm_num : (1:ℝ)≠0)
structure DirichletApproxData (K : CenteredRegion dim) where
  m : ℕ→ℕ
  ge : ∀ n,n≤m n
  margin : ∀ n,cthickening (robinMollRadius 1 (m n)) (closure K.region.carrier)⊆dilation K.center (dirichletScale n) '' K.region.carrier
def dirichletApproxData (K : CenteredRegion dim) : DirichletApproxData K := by
  have H (n : ℕ) : ∃ m : ℕ,n≤m ∧ cthickening (robinMollRadius 1 m) (closure K.region.carrier)⊆dilation K.center (dirichletScale n) '' K.region.carrier := by
    obtain ⟨ε,hε,hM⟩:=dirichlet_contraction_margin K.region K.inside (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n)
    have hL:=robin_moll_radius_tendsto (1:ℝ)
    have hE := (hL.eventually_lt_const hε).and (eventually_ge_atTop n)
    obtain ⟨m,hm,hge⟩:=hE.exists
    exact ⟨m,hge,(cthickening_mono hm.le (closure K.region.carrier)).trans hM⟩
  choose m hg hm using H
  exact ⟨m,hg,hm⟩
def dirichletApproxFun (K : CenteredRegion dim) (A : DirichletApproxData K)
    (u : BulkL2 K.region.carrier) (n : ℕ) : Point dim→ℝ :=
  robinMollFun K.region (robinMollRadius 1 (A.m n)) (robin_moll_radius_pos (by norm_num) (A.m n)) u ∘ dilation K.center (dirichletScale n)
theorem dirichlet_approx_smooth (K : CenteredRegion dim) (A : DirichletApproxData K)
    (u : BulkL2 K.region.carrier) (n : ℕ) : ContDiff ℝ ∞ (dirichletApproxFun K A u n) := by
  unfold dirichletApproxFun
  exact (robin_mollFun_smooth K.region _ _ u).comp (by unfold dilation; fun_prop)
theorem dirichlet_approx_support (K : CenteredRegion dim) (A : DirichletApproxData K)
    (u : BulkL2 K.region.carrier) (n : ℕ) :
    HasCompactSupport (dirichletApproxFun K A u n) ∧ tsupport (dirichletApproxFun K A u n)⊆K.region.carrier :=
  dirichlet_contracted_mollifier_support K.region (SharpSteklov.steklov_scale_pos n) (robin_moll_radius_pos (by norm_num) (A.m n)) (A.margin n) u
#print axioms dirichlet_scale_tendsto
#print axioms dirichletApproxData
#print axioms dirichlet_approx_smooth
#print axioms dirichlet_approx_support
end RobinFull
