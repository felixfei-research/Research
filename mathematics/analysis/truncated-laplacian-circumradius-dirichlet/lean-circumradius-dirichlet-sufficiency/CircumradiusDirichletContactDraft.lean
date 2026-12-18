import CircumradiusDirichletCapDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1100000 in
/-- A strict lower contact persists along approximate minimizing points. The modulus is the
actual quartic perturbation, not a stability premise. -/
theorem local_uniform_quartic_lower_contact {ι : Type*} (L : Filter ι)
    (U : ι → E → ℝ) (u φ : E → ℝ) (x : E) (r : ℝ) (hr : 0<r)
    (hφ : ContinuousOn φ (closedBall x r))
    (hφx : φ x=u x)
    (hφu : ∀ y∈closedBall x r, φ y≤u y)
    (hU : ∀ᶠ i in L, ContinuousOn (U i) (closedBall x r))
    (hunif : TendstoUniformlyOn U u L (closedBall x r)) :
    ∃ z : ι → E, Tendsto z L (𝓝 x) ∧
      ∀ᶠ i in L, z i∈ball x r ∧ LowerTestAtH (U i)
        (fun y=>φ y-‖y-x‖^4+(U i (z i)-(φ (z i)-‖z i-x‖^4))) (z i) := by
  classical
  let K := closedBall x r
  let ψ := fun y=>φ y-‖y-x‖^4
  have hx : x∈K := mem_closedBall_self hr.le
  have hψ : ContinuousOn ψ K := hφ.sub ((continuous_id.sub continuous_const).norm.pow 4).continuousOn
  have hex (i : ι) : ∃ z ∈ K, ContinuousOn (U i) K →
      ∀ y∈K, U i z-ψ z≤U i y-ψ y := by
    by_cases hUi : ContinuousOn (U i) K
    · obtain ⟨z,hz,hMin⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,hx⟩ (hUi.sub hψ)
      exact ⟨z,hz,fun _ _ hy=>hMin hy⟩
    · exact ⟨x,hx,fun h=>False.elim (hUi h)⟩
  choose z hz hMin using hex
  have hδ (ε : ℝ) (hε : 0<ε) : ∀ᶠ i in L, dist (z i) x<ε := by
    have hu' := Metric.tendstoUniformlyOn_iff.mp hunif (ε^4/4) (by positivity)
    filter_upwards [hu',hU] with i hi hUi
    have hz' := hi (z i) (hz i)
    have hx' := hi x hx
    rcases abs_lt.mp (show |u (z i)-U i (z i)|<ε^4/4 by simpa [Real.dist_eq,abs_sub_comm] using hz') with ⟨hz1,hz2⟩
    rcases abs_lt.mp (show |u x-U i x|<ε^4/4 by simpa [Real.dist_eq,abs_sub_comm] using hx') with ⟨hx1,hx2⟩
    have hM := hMin i hUi x hx
    have hLt : ‖z i-x‖^4 < ε^4 := by
      simp only [ψ,sub_self,norm_zero,zero_pow (by norm_num : (4:ℕ)≠0),sub_zero,hφx] at hM
      linarith only [hM,hz2,hx1,hφu (z i) (hz i),show 0<ε^4 by positivity]
    rw [dist_eq_norm]
    exact lt_of_not_ge fun hge=> hLt.not_ge (pow_le_pow_left₀ hε.le hge _)
  have hT : Tendsto z L (𝓝 x) := Metric.tendsto_nhds.mpr hδ
  refine ⟨z,hT,?_⟩
  filter_upwards [hδ r hr,hU] with i hi hUi
  have hzi : z i∈ball x r := hi
  refine ⟨hzi,?_⟩
  refine ⟨by dsimp [ψ]; ring,?_⟩
  have hm : ∀ᶠ y in 𝓝 (z i), y∈K := (show ∀ᶠ y in 𝓝 (z i), y∈ball x r from isOpen_ball.mem_nhds hzi).mono ball_subset_closedBall
  exact hm.mono fun y hy => by
    have hm' := hMin i hUi y hy
    dsimp only [ψ] at hm'
    linarith

#print axioms local_uniform_quartic_lower_contact
end
end Circumradius
