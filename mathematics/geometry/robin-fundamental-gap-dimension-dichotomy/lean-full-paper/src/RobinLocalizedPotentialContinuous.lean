import RobinLocalizedLocalCompact
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
theorem localized_limit_potential_continuous (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (hJ:IsOpen J) (hConv:Convex ℝ J) (Q:ℝ→ℝ)
    (hS:∀ l r, l ∈ J → r ∈ J → ∃ A:ℝ,4≤A ∧ ∀ᶠ n in atTop,Icc l r⊆localizedSublevel (K n) (β n) (hβ n) A)
    (hQ:∀ l r, l ∈ J → r ∈ J → TendstoUniformlyOn (fun n=>localizedPotential (K n) (β n) (hβ n)) Q atTop (Icc l r)) :
    ContinuousOn Q J := by
  intro x hx
  obtain ⟨δ,hδ,hSx⟩:=Metric.isOpen_iff.mp hJ x hx
  let l:=x-δ/2
  let r:=x+δ/2
  have hB:Icc l r⊆J:=by
    intro z hz;apply hSx;rw [mem_ball,Real.dist_eq];exact abs_lt.mpr ⟨by dsimp [l] at hz;linarith [hz.1],by dsimp [r] at hz;linarith [hz.2]⟩
  have hlr:l<r:=by dsimp [l,r];linarith
  have hL:l∈J:=hB ⟨le_rfl,hlr.le⟩
  have hR:r∈J:=hB ⟨hlr.le,le_rfl⟩
  obtain ⟨A,hA,H⟩:=hS l r hL hR
  have hC:∀ᶠ n in atTop,ContinuousOn (localizedPotential (K n) (β n) (hβ n)) (Icc (l+δ/4) (r-δ/4)):=by
    filter_upwards [H] with n hn
    have hSub:Icc l r⊆localizedProjection (K n) (β n) (hβ n):=fun z hz=>(hn hz).1
    have hp:ConvexOn ℝ (Icc l r) (localizedPotential (K n) (β n) (hβ n)):=(localized_potential_convex (K n) (hβ n)).subset hSub (convex_Icc _ _)
    exact (convex_bounded_interval_trim hlr (show 0<δ/4 by positivity) (by linarith : 0≤A) hp (fun t ht=>⟨
      mul_nonneg (sq_nonneg _) (aligned_potential_nonneg (K n) (hβ n) (hn ht).1),(hn ht).2⟩)).continuousOn
  have hU: TendstoUniformlyOn (fun n=>localizedPotential (K n) (β n) (hβ n)) Q atTop (Icc (l+δ/4) (r-δ/4)):=
    (hQ l r hL hR).mono (fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have hCont:=hU.continuousOn hC
  have hxI:x∈Ioo (l+δ/4) (r-δ/4):=⟨by dsimp [l];linarith,by dsimp [r];linarith⟩
  exact ((hCont x (Ioo_subset_Icc_self hxI)).continuousAt (mem_of_superset (Ioo_mem_nhds hxI.1 hxI.2) Ioo_subset_Icc_self)).continuousWithinAt
#print axioms localized_limit_potential_continuous
end RobinFull
