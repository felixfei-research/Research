import SemidiskMollifierLimit
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def interiorRep {Ω:Set Point} (u:H10 Ω) (x:Point):ℝ := by
  classical
  exact if x∈Ω then
    if H:∃ v:ℝ,Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) (mass Ω u) x) atTop (𝓝 v)
    then Classical.choose H else 0
  else 0

theorem interiorRep_zero {Ω:Set Point} (u:H10 Ω) (x:Point) (hx:x∉Ω) : interiorRep u x=0 := by simp [interiorRep,hx]

theorem interiorRep_local_mean {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) (x:Point) {R:ℝ} (hR:0<R)
    (hsmall:groundFrequency Ω*R≤1) (hB:closedBall x (2*R)⊆Ω) :
    interiorRep u x=smoothConvolution (radialKernel R) (mass Ω u) x/radialFactor (groundFrequency Ω) R := by
  have hx:x∈Ω:=hB (mem_closedBall_self (by positivity))
  have H:=mollify_local_mean ho hb hn u hu x hR hsmall hB
  unfold interiorRep
  rw [if_pos hx]
  have he:∃ v:ℝ,Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) (mass Ω u) x) atTop (𝓝 v):=⟨_,H⟩
  rw [dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) H

theorem interiorRep_radius {Ω:Set Point} (ho:IsOpen Ω) {x:Point} (hx:x∈Ω) :
    ∃ R:ℝ,0<R ∧ groundFrequency Ω*R≤1 ∧ closedBall x (4*R)⊆Ω := by
  obtain ⟨r,hr,hs⟩:=Metric.isOpen_iff.mp ho x hx
  let R:=min (r/8) (groundMeanRadius Ω)
  have hR:0<R:=lt_min (by positivity) (groundMeanRadius_pos Ω)
  have h1:R≤r/8:=min_le_left _ _
  have h2:R≤groundMeanRadius Ω:=min_le_right _ _
  refine ⟨R,hR,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans (groundMeanRadius_small Ω)
  · exact (closedBall_subset_ball (by linarith)).trans hs

theorem interiorRep_tendsto {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) {x:Point} (hx:x∈Ω) :
    Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) (mass Ω u) x) atTop (𝓝 (interiorRep u x)) := by
  obtain ⟨R,hR,hsmall,hB⟩:=interiorRep_radius ho hx
  have hs:closedBall x (2*R)⊆Ω:=(closedBall_subset_closedBall (by linarith)).trans hB
  rw [interiorRep_local_mean ho hb hn u hu x hR hsmall hs]
  exact mollify_local_mean ho hb hn u hu x hR hsmall hs

theorem interiorRep_smooth {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) : ContDiffOn ℝ ∞ (interiorRep u) Ω := by
  intro x hx
  obtain ⟨R,hR,hsmall,hB⟩:=interiorRep_radius ho hx
  let F:Point→ℝ:=fun y=>smoothConvolution (radialKernel R) (mass Ω u) y/radialFactor (groundFrequency Ω) R
  have hF:ContDiff ℝ ∞ F:=(smoothConvolution_smooth (radialKernel_smooth R) (radialKernel_compact hR)
    ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))).div_const _
  have he:interiorRep u=ᶠ[𝓝 x] F:=by
    filter_upwards [Metric.ball_mem_nhds x hR] with y hy
    have hY:closedBall y (2*R)⊆Ω := by
      intro z hz
      apply hB
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hy
      exact (dist_triangle z y x).trans (by linarith)
    exact interiorRep_local_mean ho hb hn u hu y hR hsmall hY
  exact (hF.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

theorem interiorRep_ae {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) : interiorRep u=ᵐ[(volume:Measure Point)] mass Ω u := by
  filter_upwards [mollify_ae_limit (mass Ω u) (Lp.memLp (mass Ω u)),mass_support Ω ho.measurableSet u] with z hz hm
  by_cases h:z∈Ω
  · exact tendsto_nhds_unique (interiorRep_tendsto ho hb hn u hu h) hz
  · rw [interiorRep_zero u z h,hm h]

theorem interiorRep_uniform {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) (x:Point) : 0 ≤ interiorRep u x ∧ interiorRep u x ≤ groundMollBound Ω := by
  by_cases hx:x∈Ω
  · have hz:=interiorRep_tendsto ho hb hn u hu hx
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hz (fun n=>(ground_moll_uniform ho hb hn u hu _ (absDelta_pos n) x).1),
      le_of_tendsto_of_tendsto' hz tendsto_const_nhds (fun n=>(ground_moll_uniform ho hb hn u hu _ (absDelta_pos n) x).2)⟩
  · rw [interiorRep_zero u x hx]
    exact ⟨le_rfl,groundMollBound_nonneg Ω⟩

#print axioms interiorRep_local_mean
#print axioms interiorRep_smooth
#print axioms interiorRep_ae
#print axioms interiorRep_uniform
end SemidiskPhysical
