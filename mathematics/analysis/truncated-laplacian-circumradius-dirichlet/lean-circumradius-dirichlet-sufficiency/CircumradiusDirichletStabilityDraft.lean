import CircumradiusDirichletContactDraft
import CircumradiusDirichletOperatorDraft
import CircumradiusDirichletPowerJetDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

theorem hessian_add_quartic_center (φ : E→ℝ) (x : E) (hφ : ContDiffAt ℝ 2 φ x) (k : ℝ) :
    largestHessianRayleighValue (fun y=>φ y+k*‖y-x‖^4) x=largestHessianRayleighValue φ x := by
  let Q : E→ℝ := fun y=>‖y-x‖^4
  have hQ : ContDiffAt ℝ 2 Q x := (quartic_smooth x).contDiffAt
  have hP : ContDiffAt ℝ 2 (fun y=>φ y+k*Q y) x := hφ.add (hQ.const_smul k)
  suffices he : ∀ e : E, ‖e‖=1 →
      actualSecondFrechetRayleigh (fun y=>φ y+k*Q y) x e=actualSecondFrechetRayleigh φ x e by
    unfold largestHessianRayleighValue
    congr 1
    apply Set.image_congr
    intro e he0
    exact he e (by simpa [mem_sphere,dist_eq_norm] using he0)
  intro e he
  let γ := fun t : ℝ=>x+t • e
  have hγ : ContDiffAt ℝ 2 γ 0 := by dsimp [γ]; fun_prop
  have hγ0 : γ 0=x := by simp [γ]
  have hp : ContDiffAt ℝ 2 (fun t=>φ (γ t)) 0 :=
    (show ContDiffAt ℝ 2 φ (γ 0) by rwa [hγ0]).comp 0 hγ
  have hq : ContDiffAt ℝ 2 (fun t=>Q (γ t)) 0 :=
    (show ContDiffAt ℝ 2 Q (γ 0) by rwa [hγ0]).comp 0 hγ
  rw [←actual_rayleigh_matches_directional_derivative _ x e hP,
    ←actual_rayleigh_matches_directional_derivative φ x e hφ]
  have hEq : deriv (fun t=>φ (γ t)+k*Q (γ t)) =ᶠ[𝓝 0]
      (fun t=>deriv (φ ∘ γ) t+k*deriv (Q ∘ γ) t) := by
    filter_upwards [eventually_first_diff hp,eventually_first_diff hq] with t h1 h2
    exact (h1.hasDerivAt.add (h2.hasDerivAt.const_mul k)).deriv
  change deriv (deriv (fun t=>φ (γ t)+k*Q (γ t))) 0=_
  rw [hEq.deriv_eq]
  have h := ((contDiffAt_two_deriv_differentiable hp).hasDerivAt.add
    ((contDiffAt_two_deriv_differentiable hq).hasDerivAt.const_mul k)).deriv
  erw [h]
  have hz : deriv (deriv (fun t=>Q (γ t))) 0=0 := quartic_axis_second_zero x e he
  change deriv (deriv (fun t=>φ (γ t))) 0+k*deriv (deriv (fun t=>Q (γ t))) 0=_
  rw [hz,mul_zero,add_zero]

theorem moving_values_limit {ι : Type*} {L : Filter ι} {K : Set E} {x : E}
    (U : ι→E→ℝ) (u : E→ℝ) (z : ι→E) (hZ : Tendsto z L (𝓝 x))
    (hzK : ∀ᶠ i in L, z i∈K) (hU : TendstoUniformlyOn U u L K)
    (hu : ContinuousAt u x) :
    Tendsto (fun i=>U i (z i)) L (𝓝 (u x)) := by
  have hq : Tendsto (fun i=>U i (z i)-u (z i)) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε,hzK] with i hi hz
    simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hi (z i) hz
  have h := hq.add (hu.tendsto.comp hZ)
  rw [zero_add] at h
  exact h.congr (fun i=>sub_add_cancel _ _)

set_option maxHeartbeats 1800000 in
theorem actual_viscosity_super_stable {ι : Type*} (L : Filter ι) [L.NeBot]
    (Ω : Set E) (hΩ : IsOpen Ω) (D : ι→Set E) (U : ι→E→ℝ) (u : E→ℝ)
    (μs : ι→ℝ) (μ : ℝ) (hμ : Tendsto μs L (𝓝 μ))
    (hu : ContinuousOn u Ω)
    (hD : ∀ K : Set E, IsCompact K → K⊆Ω →
      ∀ᶠ i in L, K⊆D i ∧ ContinuousOn (U i) K)
    (hunif : ∀ K : Set E, IsCompact K → K⊆Ω → TendstoUniformlyOn U u L K)
    (hS : ∀ᶠ i in L, LargestHessianViscositySuper (D i) (μs i) (U i)) :
    LargestHessianViscositySuper Ω μ u := by
  apply (largest_hessian_condition_rayleigh_equivalent Ω μ u).mpr
  intro x hx φ hφ hT
  have hφEv := hφ.eventually (by norm_num)
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem (hΩ.mem_nhds hx) hT.2) hφEv)
  let K := closedBall x (r/2)
  have hKr : K⊆ball x r := closedBall_subset_ball (by linarith)
  have hKΩ : K⊆Ω := fun y hy=>((hrSub (hKr hy)).1).1
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hφloc (y : E) (hy : y∈K) : ContDiffAt ℝ 2 φ y := (hrSub (hKr hy)).2
  have hφK : ContinuousOn φ K :=
    fun y hy=>(hφloc y hy).continuousAt.continuousWithinAt
  have hφu : ∀ y∈K,φ y≤u y := fun y hy=>((hrSub (hKr hy)).1).2
  have hDK := hD K hKc hKΩ
  have hUK := hunif K hKc hKΩ
  obtain ⟨z,hz,hTest⟩ := local_uniform_quartic_lower_contact L U u φ x (r/2) (by linarith)
    hφK hT.1 hφu (hDK.mono (fun _ h=>h.2)) hUK
  let ψ := fun y=>φ y-‖y-x‖^4
  have hψx : ContDiffAt ℝ 2 ψ x := hφ.sub (quartic_smooth x).contDiffAt
  have hlim := (largest_hessian_continuous_at ψ x hψx).tendsto.comp hz
  have hvlim := moving_values_limit U u z hz (hTest.mono fun _ h=>ball_subset_closedBall h.1)
    hUK (hu.continuousAt (hΩ.mem_nhds hx))
  have hidx : ∀ᶠ i in L, μs i*U i (z i) ≤ -largestHessianRayleighValue ψ (z i) := by
    filter_upwards [hTest,hDK,hS] with i ht hd hs
    have htK : z i∈K := ball_subset_closedBall ht.1
    have hψi : ContDiffAt ℝ 2 ψ (z i) := (hφloc _ htK).sub (quartic_smooth x).contDiffAt
    obtain ⟨_,ht'⟩ := ht
    let a := U i (z i)-ψ (z i)
    have hc := (largest_hessian_condition_rayleigh_equivalent _ _ _).mp hs (z i) (hd.1 htK)
      (fun y=>ψ y+a) (hψi.add contDiffAt_const) ht'
    rwa [hessian_const_shift_eq ψ (z i) a hψi] at hc
  have hi := le_of_tendsto_of_tendsto (hμ.mul hvlim) hlim.neg hidx
  have he : largestHessianRayleighValue ψ x=largestHessianRayleighValue φ x := by
    simpa only [ψ,neg_one_mul,sub_eq_add_neg] using hessian_add_quartic_center φ x hφ (-1)
  simpa only [he] using hi

set_option maxHeartbeats 1800000 in
theorem actual_viscosity_sub_stable {ι : Type*} (L : Filter ι) [L.NeBot]
    (Ω : Set E) (hΩ : IsOpen Ω) (D : ι→Set E) (U : ι→E→ℝ) (u : E→ℝ)
    (μs : ι→ℝ) (μ : ℝ) (hμ : Tendsto μs L (𝓝 μ))
    (hu : ContinuousOn u Ω)
    (hD : ∀ K : Set E, IsCompact K → K⊆Ω →
      ∀ᶠ i in L, K⊆D i ∧ ContinuousOn (U i) K)
    (hunif : ∀ K : Set E, IsCompact K → K⊆Ω → TendstoUniformlyOn U u L K)
    (hS : ∀ᶠ i in L, LargestHessianViscositySub (D i) (μs i) (U i)) :
    LargestHessianViscositySub Ω μ u := by
  apply (viscositySub_rayleigh_iff Ω μ u).mpr
  intro x hx φ hφ hT
  have hφEv := hφ.eventually (by norm_num)
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem (hΩ.mem_nhds hx) hT.2) hφEv)
  let K := closedBall x (r/2)
  have hKr : K⊆ball x r := closedBall_subset_ball (by linarith)
  have hKΩ : K⊆Ω := fun y hy=>((hrSub (hKr hy)).1).1
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hφloc (y : E) (hy : y∈K) : ContDiffAt ℝ 2 φ y := (hrSub (hKr hy)).2
  have hφK : ContinuousOn φ K :=
    fun y hy=>(hφloc y hy).continuousAt.continuousWithinAt
  have hφu : ∀ y∈K,-φ y≤-u y := fun y hy=>neg_le_neg ((hrSub (hKr hy)).1).2
  have hDK := hD K hKc hKΩ
  have hUK := hunif K hKc hKΩ
  obtain ⟨z,hz,hTest⟩ := local_uniform_quartic_lower_contact L (fun i y=> -U i y)
    (fun y=> -u y) (fun y=> -φ y) x (r/2) (by linarith)
    hφK.neg (congrArg Neg.neg hT.1.symm) hφu (hDK.mono (fun _ h=>h.2.neg))
    (by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact (Metric.tendstoUniformlyOn_iff.mp hUK ε hε).mono (fun i hi y hy=>by
        simpa only [Real.dist_eq,neg_sub_neg,abs_sub_comm] using hi y hy))
  let ψ := fun y=>φ y+‖y-x‖^4
  have hψx : ContDiffAt ℝ 2 ψ x := hφ.add (quartic_smooth x).contDiffAt
  have hlim := (largest_hessian_continuous_at ψ x hψx).tendsto.comp hz
  have hvlim := moving_values_limit U u z hz (hTest.mono fun _ h=>ball_subset_closedBall h.1)
    hUK (hu.continuousAt (hΩ.mem_nhds hx))
  have hidx : ∀ᶠ i in L, 0≤largestHessianRayleighValue ψ (z i)+μs i*U i (z i) := by
    filter_upwards [hTest,hDK,hS] with i ht hd hs
    have htK : z i∈K := ball_subset_closedBall ht.1
    have hψi : ContDiffAt ℝ 2 ψ (z i) := (hφloc _ htK).add (quartic_smooth x).contDiffAt
    let a := U i (z i)-ψ (z i)
    have ht' : LowerTestAtH (fun y=>ψ y+a) (U i) (z i) := by
      refine ⟨by dsimp [a]; ring,?_⟩
      filter_upwards [ht.2.2] with y hy
      dsimp [ψ,a]
      linarith only [hy]
    have hc := (viscositySub_rayleigh_iff _ _ _).mp hs (z i) (hd.1 htK)
      (fun y=>ψ y+a) (hψi.add contDiffAt_const) ht'
    rwa [hessian_const_shift_eq ψ (z i) a hψi] at hc
  have hi := ge_of_tendsto (hlim.add (hμ.mul hvlim)) hidx
  have he : largestHessianRayleighValue ψ x=largestHessianRayleighValue φ x := by
    simpa only [ψ,one_mul] using hessian_add_quartic_center φ x hφ 1
  simpa only [he] using hi

#print axioms actual_viscosity_super_stable
#print axioms actual_viscosity_sub_stable
end
end Circumradius
