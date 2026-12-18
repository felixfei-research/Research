import AABExistence
import AABRational
import AABMeshError
open Set MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

def meshTime (dt : ℝ) (j : ℕ) : ℝ := j*dt
def cellAverage {K : ℕ} (dt : ℝ) (u : ℝ → Rates K) (j : ℕ) : Rates K :=
  average u (meshTime dt j) (meshTime dt (j+1))

theorem meshTime_succ (dt : ℝ) (j : ℕ) : meshTime dt (j+1) = meshTime dt j + dt := by
  simp [meshTime,Nat.cast_add,add_mul]

theorem realEuler_feasible {K : ℕ} (M dt : ℝ) (u : ℕ → Rates K)
    (hM : 0 ≤ M) (hdt : 0 ≤ dt) (hc : dt*(M*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1)
    (hu : ∀ j, u j ∈ Icc 0 (fun _ => M)) (j : ℕ) :
    feasible (realEuler dt u j) := by
  induction j with
  | zero => exact initial_feasible K
  | succ j ih =>
    exact feasible_euler ih _ _ M dt hM hdt hc
      (fun i k => ⟨(hu j).1 _,(hu j).2 _⟩) (fun i => ⟨(hu j).1 _,(hu j).2 _⟩)

set_option maxHeartbeats 900000 in
theorem frozen_drift_vector_exact {K : ℕ} {M a b : ℝ} {u : ℝ → Rates K}
    (hu : isControl M u) (hab : a < b) {z : State K} (hz : feasible z) :
    ∫ t in a..b, dynamics z (u t) = (b-a) • dynamics z (average u a b) := by
  obtain ⟨_,_,B,_,_,_,hB,_⟩ := uniform_control_model K M
  have hm : StronglyMeasurable (fun t => dynamics z (u t)) :=
    ((joint_dynamics_smooth K).continuous.measurable.comp
      (measurable_const.prodMk hu.1)).stronglyMeasurable
  have hi : IntervalIntegrable (fun t => dynamics z (u t)) volume a b :=
    bounded_interval_integrable_vector hm hab.le (fun t _ => hB (z,u t) ⟨hz,hu.2 t⟩)
  funext k
  have h := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin K => ℝ) k).intervalIntegral_comp_comm hi
  change (∫ t in a..b, dynamics z (u t) k) = (∫ t in a..b, dynamics z (u t)) k at h
  rw [← h]
  exact frozen_drift_coordinate_exact hu hab z k

set_option maxHeartbeats 1000000 in
theorem mesh_state_step {K : ℕ} {h M dt ρ : ℝ}
    {u : ℝ → Rates K} {z : ℝ → State K} {v : ℕ → Rates K}
    (hu : isControl M u) (hz : Solution h u z) (hv : ∀ j, v j ∈ Icc 0 (fun _=>M))
    (hM : 0 ≤ M) (hdt : 0 < dt) (hρ : 0 ≤ ρ) (hc : dt*(M*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1)
    (L B : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => dynamics p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (j : ℕ) (hj : meshTime dt (j+1) ≤ h)
    (hr : ‖cellAverage dt u j-v j‖ ≤ ρ) :
    ‖z (meshTime dt (j+1))-realEuler dt v (j+1)‖ ≤
      (1+(L:ℝ)*dt)*‖z (meshTime dt j)-realEuler dt v j‖ +
      (L:ℝ)*B*dt^2+(L:ℝ)*ρ*dt := by
  let a := meshTime dt j
  let b := meshTime dt (j+1)
  let w := realEuler dt v j
  let q := cellAverage dt u j
  have hd : b-a=dt := by dsimp [a,b]; rw [meshTime_succ]; ring
  have hab : a < b := by linarith
  have ha : 0 ≤ a := by dsimp [a,meshTime]; positivity
  have hza := hz.feasible_path a ⟨ha,hab.le.trans hj⟩
  have hw := realEuler_feasible M dt v hM hdt.le hc hv j
  have hq := average_admissible hu hab
  have h := local_drift_error hu hz L B hL hB a b ha hab.le hj
  rw [frozen_drift_vector_exact hu hab hza] at h
  change ‖z b-z a-(b-a) • dynamics (z a) q‖ ≤ _ at h
  rw [hd] at h
  have hst := hL.dist_le_mul (z a,q) ⟨hza,hq⟩ (w,q) ⟨hw,hq⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, dist_eq_norm] at hst
  have hct := hL.dist_le_mul (w,q) ⟨hw,hq⟩ (w,v j) ⟨hw,hv j⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, dist_eq_norm] at hct
  have hct' := hct.trans (mul_le_mul_of_nonneg_left hr L.coe_nonneg)
  have hD : ‖dynamics (z a) q-dynamics w (v j)‖ ≤ (L:ℝ)*‖z a-w‖+(L:ℝ)*ρ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (dynamics w q) _).trans (add_le_add hst hct')
  have he : z b-realEuler dt v (j+1) =
    (z b-z a-dt • dynamics (z a) q) + (z a-w) + dt • (dynamics (z a) q-dynamics w (v j)) := by
    change z b-(w+dt • dynamics w (v j)) = _
    rw [smul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖z b-z a-dt • dynamics (z a) q‖+‖z a-w‖+
        ‖dt • (dynamics (z a) q-dynamics w (v j))‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
      nlinarith only [h,mul_le_mul_of_nonneg_left hD hdt.le]

#print axioms mesh_state_step
end OnlineTreeControl
