import RobinLocalPDEMean
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
open SemidiskPhysical EndoConnected
set_option maxHeartbeats 2500000

theorem robin_interior_rep_mean_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) (hlam : 0≤lam) (x : ℝ×ℝ) {R : ℝ}
    (hR : 0<R) (hsmall : Real.sqrt lam*R≤1) (hB : closedBall x (2*R)⊆planarRegion K.region) :
    robinInteriorRep K u x=smoothConvolution (radialKernel R) (planarMassLp K.region u) x/radialFactor (Real.sqrt lam) R := by
  have hx:x∈planarRegion K.region:=hB (mem_closedBall_self (by positivity))
  have H:=robin_planar_local_mean_local K hu hlam x hR hsmall hB
  unfold robinInteriorRep
  rw [if_pos hx]
  have he:∃ v:ℝ,Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) (planarMassLp K.region u) x) atTop (𝓝 v):=⟨_,H⟩
  rw [dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) H


theorem robin_rep_tendsto_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) (hlam : 0≤lam) {x : ℝ×ℝ} (hx : x∈planarRegion K.region) :
    Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) (planarMassLp K.region u) x) atTop
      (𝓝 (robinInteriorRep K u x)) := by
  obtain ⟨R,hR,hsmall,hB⟩:=robin_rep_radius K hx lam
  have hs:closedBall x (2*R)⊆planarRegion K.region:=(closedBall_subset_closedBall (by linarith)).trans hB
  rw [robin_interior_rep_mean_local K hu hlam x hR hsmall hs]
  exact robin_planar_local_mean_local K hu hlam x hR hsmall hs


theorem robin_rep_smooth_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) (hlam : 0≤lam) :
    ContDiffOn ℝ ∞ (robinInteriorRep K u) (planarRegion K.region) := by
  intro x hx
  obtain ⟨R,hR,hsmall,hB⟩:=robin_rep_radius K hx lam
  let F : (ℝ×ℝ)→ℝ := fun y=>smoothConvolution (radialKernel R) (planarMassLp K.region u) y/radialFactor (Real.sqrt lam) R
  have hF:ContDiff ℝ ∞ F:=(smoothConvolution_smooth (radialKernel_smooth R) (radialKernel_compact hR)
    ((Lp.memLp (planarMassLp K.region u)).locallyIntegrable (by norm_num))).div_const _
  have he:robinInteriorRep K u=ᶠ[𝓝 x] F:=by
    filter_upwards [Metric.ball_mem_nhds x hR] with y hy
    have hY:closedBall y (2*R)⊆planarRegion K.region := by
      intro z hz
      apply hB
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hy
      exact (dist_triangle z y x).trans (by linarith)
    exact robin_interior_rep_mean_local K hu hlam y hR hsmall hY
  exact (hF.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt


theorem robin_rep_ae_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) (hlam : 0≤lam) :
    robinInteriorRep K u=ᵐ[(volume:Measure (ℝ×ℝ))] planarMassLp K.region u := by
  filter_upwards [mollify_ae_limit (planarMassLp K.region u) (Lp.memLp _),planar_mass_lp_ae K.region u] with z hz hm
  by_cases h:z∈planarRegion K.region
  · exact tendsto_nhds_unique (robin_rep_tendsto_local K hu hlam h) hz
  · rw [robin_interior_rep_zero K u z h,hm]
    change 0=K.region.carrier.indicator (fun z=>H1Mass K.region u z) (robinPlaneCLE.symm z)
    rw [indicator_of_notMem (show robinPlaneCLE.symm z∉K.region.carrier from h)]


theorem robin_rep_nonnegative_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) (hlam : 0≤lam)
    (hpos : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤H1Mass K.region u z) (x : ℝ×ℝ) :
    0≤robinInteriorRep K u x := by
  by_cases hx:x∈planarRegion K.region
  · have hz:=robin_rep_tendsto_local K hu hlam hx
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
    exact Eventually.of_forall (fun n=>by
      have H : mollify (absDelta n) (absDelta_pos n) (planarMassLp K.region u) =
        mollify (absDelta n) (absDelta_pos n) (planarZeroMass K.region u) :=
        convolution_ae_congr (planar_mass_lp_ae K.region u) _
      change 0≤mollify (absDelta n) (absDelta_pos n) (planarMassLp K.region u) x
      rw [H]
      exact robin_mollify_nonnegative K (β:=0) hpos (absDelta_pos n) x)
  · rw [robin_interior_rep_zero K u x hx]

#print axioms robin_interior_rep_mean_local
#print axioms robin_rep_tendsto_local
#print axioms robin_rep_smooth_local
#print axioms robin_rep_ae_local
#print axioms robin_rep_nonnegative_local
end RobinFull
