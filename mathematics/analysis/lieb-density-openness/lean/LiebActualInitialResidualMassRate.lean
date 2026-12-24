import LiebActualPhysicalSlackMassBound

/-! Actual equal-mass physical initial residual bound and E scaling.
No assumption of coordinate-weighted marginal integrability or
transport is needed beyond L² and actual norm permutation symmetry. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "V" => ActualSpinFibre N s K
local notation "J" => Fin (N+1)

theorem actual_physical_initial_residual_mass_bound (δ : ℝ) (r a : E→ℝ) (v : X→V)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r x) (ha : ∀ x,0≤a x)
    (hrm : Measurable r) (ham : Measurable a) (hrL : MemLp r 2) (haL : MemLp a 2)
    (hv : MemLp v 2)
    (hDensity : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖v (actualPhysicalPermute σ x)‖=‖v x‖)
    (hMass : (∫ x,(r x)^2)=∫ x,(a x)^2)
    (hV : MemLp (actualPhysicalHeadKeptComponent δ r a v (fun _=>0)) 2)
    (W : ActualPhysicalRootApprox d)
    (hW : ∀ᵐ x ∂volume,(W.f x)^2+actualSpinPhysicalDensity (actualPhysicalHeadKeptComponent δ r a v (fun _=>0)) x=(a x)^2) :
    (∫ x,(W.f x)^2)≤((N+1:ℕ):ℝ)*(∫ x,(slackB δ (r x) (a x))^2) := by
  let p x := 1-(slackTheta δ (r x) (a x))^2
  let U := actualPhysicalHeadKeptComponent δ r a v (fun _=>0)
  let C : ℝ := (N+1:ℕ)
  have hpm : Measurable p := measurable_const.sub ((actual_slack_theta_measurable δ r a hrm ham).pow_const 2)
  have hp x : 0≤p x ∧ p x≤1 := by
    have h := actual_slack_partition_bounds δ (r x) (a x) hδ hδ1 (hr x) (ha x)
    change 0≤1-_ ∧ 1-_≤1
    exact ⟨sub_nonneg.mpr (by simpa only [one_pow] using (sq_le_sq₀ h.1 zero_le_one).mpr h.2.1),by linarith [sq_nonneg (slackTheta δ (r x) (a x))]⟩
  have hvI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hUI := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hWI := (memLp_two_iff_integrable_sq W.fMem.aestronglyMeasurable).mp W.fMem
  have hRI := (memLp_two_iff_integrable_sq hrL.aestronglyMeasurable).mp hrL
  have hAI := (memLp_two_iff_integrable_sq haL.aestronglyMeasurable).mp haL
  have hPI (j : J) : Integrable (fun x=>p (x j)*‖v x‖^2) := by
    refine hvI.mono' (((hpm.comp (measurable_pi_apply j)).aestronglyMeasurable).mul (hv.aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp _).1 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hp _).2
  have hDef : (∫ x,‖v x‖^2)-(∫ x,‖U x‖^2)≤∑ j : J,∫ x,p (x j)*‖v x‖^2 := by
    have h := integral_mono (hvI.sub hUI) (integrable_finset_sum Finset.univ (fun j _=>hPI j))
      (actual_physical_all_kept_deficit δ r a v hδ hδ1 hr ha)
    simp only [Pi.sub_apply] at h
    rw [integral_sub hvI hUI,integral_finset_sum _ (fun j _=>hPI j)] at h
    exact h
  have hTransport (j : J) := actual_physical_weighted_coordinate_transport p v hSym j
  simp_rw [hTransport] at hDef
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hDef
  have hHead := actual_physical_weighted_head_mass p v (hPI 0)
  have hCost : (∫ x,p x*actualSpinPhysicalDensity v x)=∫ x,(slackB δ (r x) (a x))^2 := by
    have he : (∫ x,p x*actualSpinPhysicalDensity v x)=
        ∫ x,(slackB δ (r x) (a x))^2+((r x)^2-(a x)^2) := by
      apply integral_congr_ae
      filter_upwards [hDensity] with x hx
      have hb := (actual_slack_partition_bounds δ (r x) (a x) hδ hδ1 (hr x) (ha x)).2.2.2.2.2.2.2.2
      dsimp [p]; rw [←hx]; nlinarith only [hb]
    have hi : Integrable (fun x=>(r x)^2-(a x)^2) := hRI.sub hAI
    rw [he,integral_add (actual_slack_B_integrated_bound volume r a δ _ hδ hδ1 hr ha hrm ham hrL haL rfl).1
      hi,integral_sub hRI hAI,hMass,sub_self,add_zero]
  rw [hCost] at hHead
  change (∫ x,‖v x‖^2)-(∫ x,‖U x‖^2)≤C*(∫ x,p (x 0)*‖v x‖^2) at hDef
  rw [hHead] at hDef
  have hR := actual_spin_density_mass v hv
  have hU := actual_spin_density_mass U hV
  have hrMass : (∫ x,actualSpinPhysicalDensity v x)=∫ x,(a x)^2 :=
    (integral_congr_ae (hDensity.mono fun x hx=>hx.symm)).trans hMass
  have hUeq : (fun x=>actualSpinPhysicalDensity U x)=ᵐ[volume] (fun x=>(a x)^2-(W.f x)^2) := by
    filter_upwards [hW] with x hx
    change (W.f x)^2+actualSpinPhysicalDensity U x=(a x)^2 at hx
    linarith
  rw [integral_congr_ae hUeq,integral_sub hAI hWI] at hU
  rw [hrMass] at hR
  have hMul := mul_le_mul_of_nonneg_left hDef (by positivity : 0≤C)
  change (∫ x,(a x)^2)=C*(∫ x,‖v x‖^2) at hR
  change (∫ x,(a x)^2)-(∫ x,(W.f x)^2)=C*(∫ x,‖U x‖^2) at hU
  linarith only [hMul,hR,hU,show C=(((N+1):ℕ):ℝ) by rfl]

#print axioms actual_physical_initial_residual_mass_bound
end LiebFiniteSpinSewing
