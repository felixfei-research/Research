import AABStep
open Set Finset MeasureTheory
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

def stateErr (L B : ℝ≥0) (dt ρ h : ℝ) : ℝ :=
  (L:ℝ)*h*(B*dt+ρ)*Real.exp (L*h)

def costErr (K : ℕ) (A : ℝ) (L Lc B : ℝ≥0) (dt ρ h : ℝ) : ℝ :=
  h*(Lc*(stateErr L B dt ρ h+ρ)+(Lc:ℝ)*B*dt) +
    A*K*stateErr L B dt ρ h

set_option maxHeartbeats 1200000 in
theorem mesh_state_uniform {K N : ℕ} {h M dt ρ : ℝ}
    {u : ℝ → Rates K} {z : ℝ → State K} {v : ℕ → Rates K}
    (hu : isControl M u) (hz : Solution h u z) (hv : ∀ j, v j ∈ Icc 0 (fun _=>M))
    (hM : 0 ≤ M) (hdt : 0 < dt) (hρ : 0 ≤ ρ) (hc : dt*(M*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1)
    (hh : meshTime dt N = h)
    (L B : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => dynamics p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (hr : ∀ j < N, ‖cellAverage dt u j-v j‖ ≤ ρ)
    (j : ℕ) (hj : j ≤ N) :
    ‖z (meshTime dt j)-realEuler dt v j‖ ≤ stateErr L B dt ρ h := by
  let e (j : ℕ) := ‖z (meshTime dt j)-realEuler dt v j‖
  have H (i : ℕ) (hi : i ≤ N) : meshTime dt i ≤ h := by
    rw [← hh]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hdt.le
  have hzero : e 0 ≤ 0 := by
    simp [e,meshTime,realEuler,hz.initial_eq]
  have hstep (i : ℕ) (hi : i < N) : e (i+1) ≤
      (1+(L:ℝ)*dt)*e i + ((L:ℝ)*B*dt^2+(L:ℝ)*ρ*dt) := by
    have hp := mesh_state_step hu hz hv hM hdt hρ hc L B hL hB i (H _ (by omega)) (hr i hi)
    dsimp [e]
    linarith only [hp]
  have hbound := discrete_error_bound e _ _ (by positivity) (by positivity) N hzero hstep j hj
  have hjh : (j:ℝ)*dt ≤ h := H j hj
  have hja : 0 ≤ (j:ℝ)*dt := by positivity
  have hL0 : 0 ≤ (L:ℝ) := L.coe_nonneg
  have h1 : (L:ℝ)*((B:ℝ)*dt+ρ) ≥ 0 := by positivity
  have h2 : 0 ≤ h := hja.trans hjh
  refine hbound.trans ?_
  have hex : Real.exp ((L:ℝ)*dt*j) ≤ Real.exp (L*h) := by
    apply Real.exp_le_exp.mpr
    rw [show (L:ℝ)*dt*j = (L:ℝ)*((j:ℝ)*dt) by ring]
    exact mul_le_mul_of_nonneg_left hjh hL0
  have hpol := mul_le_mul_of_nonneg_left hjh h1
  have ht := mul_le_mul hpol hex (Real.exp_pos _).le (by positivity :
      0 ≤ (L:ℝ)*((B:ℝ)*dt+ρ)*h)
  unfold stateErr
  linear_combination (norm := ring) ht <;> norm_num

theorem terminal_cost_bound {K : ℕ} {A : ℝ} (hA : 0 ≤ A) (z w : State K)
    {E : ℝ} (he : ‖z-w‖ ≤ E) : |terminal A z-terminal A w| ≤ A*K*E := by
  unfold terminal
  rw [← mul_sub, abs_mul, abs_of_nonneg hA, ← sum_sub_distrib]
  have hh : |∑ i, (z i-w i)| ≤ (K:ℝ)*E := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    have hs := sum_le_sum (s:=univ) (fun i _ => (norm_le_pi_norm (z-w) i).trans he)
    simpa [Finset.sum_const,nsmul_eq_mul] using hs
  exact (mul_le_mul_of_nonneg_left hh hA).trans_eq (by ring)

set_option maxHeartbeats 1400000 in
theorem mesh_cost_compare {K N : ℕ} {h M A dt ρ : ℝ}
    {u : ℝ → Rates K} {z : ℝ → State K} {v : ℕ → Rates K}
    (hu : isControl M u) (hz : Solution h u z) (hv : ∀ j, v j ∈ Icc 0 (fun _=>M))
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hdt : 0 < dt) (hρ : 0 ≤ ρ)
    (hc : dt*(M*(2*(K:ℝ)^3+(K:ℝ)^2)) ≤ 1)
    (hh : meshTime dt N = h)
    (L Lc B C : ℝ≥0)
    (hL : LipschitzOnWith L (fun p : State K × Rates K => dynamics p.1 p.2) (block K M))
    (hLc : LipschitzOnWith Lc (fun p : State K × Rates K => running p.1 p.2) (block K M))
    (hB : ∀ p ∈ block K M, ‖dynamics p.1 p.2‖ ≤ B)
    (hC : ∀ p ∈ block K M, |running p.1 p.2| ≤ C)
    (hr : ∀ j < N, ‖cellAverage dt u j-v j‖ ≤ ρ) :
    realMeshCost dt A N v ≤ actualCost h A u z + costErr K A L Lc B dt ρ h ∧
    (u = stepControl dt v →
      actualCost h A u z ≤ realMeshCost dt A N v + costErr K A L Lc B dt ρ h) := by
  let E := stateErr L B dt ρ h
  let G := (Lc:ℝ)*(E+ρ)
  let R := dt*(G+(Lc:ℝ)*B*dt)
  have H (i : ℕ) (hi : i ≤ N) : meshTime dt i ≤ h := by
    rw [← hh]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hdt.le
  have hcJ (j : ℕ) (hj : j < N) :
      |running (realEuler dt v j) (v j)-running (z (meshTime dt j)) (cellAverage dt u j)| ≤ G := by
    have ha : 0 ≤ meshTime dt j := by unfold meshTime; positivity
    have hlt : meshTime dt j < meshTime dt (j+1) := by rw [meshTime_succ]; linarith
    have hp := hLc.dist_le_mul (realEuler dt v j,v j)
      ⟨realEuler_feasible M dt v hM hdt.le hc hv j,hv j⟩ (z (meshTime dt j),cellAverage dt u j)
      ⟨hz.feasible_path _ ⟨ha,H j hj.le⟩,average_admissible hu hlt⟩
    rw [Prod.dist_eq, Real.dist_eq, dist_comm (realEuler dt v j), dist_comm (v j),
      dist_eq_norm,dist_eq_norm] at hp
    have e0 : 0 ≤ E := (norm_nonneg _).trans
      (mesh_state_uniform hu hz hv hM hdt hρ hc hh L B hL hB hr j hj.le)
    exact hp.trans (mul_le_mul_of_nonneg_left
      (max_le (le_trans (mesh_state_uniform hu hz hv hM hdt hρ hc hh L B hL hB hr j hj.le)
        (le_add_of_nonneg_right hρ)) ((hr j hj).trans (le_add_of_nonneg_left e0))) Lc.coe_nonneg)
  have hi (j : ℕ) (hj : j < N) : IntervalIntegrable
      (fun t => running (z t) (u t)) volume (meshTime dt j) (meshTime dt (j+1)) := by
    have hm := ((joint_running_smooth K).continuous.measurable.comp
      (hz.continuous_path.measurable.prodMk hu.1)).stronglyMeasurable
    have hj' : meshTime dt j ≤ meshTime dt (j+1) := by rw [meshTime_succ]; linarith
    apply bounded_interval_integrable_vector hm hj'
    intro t ht
    have ht0 : 0 ≤ meshTime dt j := by unfold meshTime; positivity
    simpa [Real.norm_eq_abs] using hC (z t,u t)
      ⟨hz.feasible_path t ⟨ht0.trans ht.1,ht.2.trans (H _ (by omega))⟩,hu.2 t⟩
  have hT := terminal_cost_bound hA (realEuler dt v N) (z h)
    (by simpa [norm_sub_rev,hh,E] using mesh_state_uniform hu hz hv hM hdt hρ hc hh L B hL hB hr N le_rfl)
  have hs₁ (j : ℕ) (hj : j < N) :
      dt*running (realEuler dt v j) (v j) ≤
        (∫ t in meshTime dt j..meshTime dt (j+1), running (z t) (u t)) + R := by
    have ha : 0 ≤ meshTime dt j := by unfold meshTime; positivity
    have hlt : meshTime dt j < meshTime dt (j+1) := by rw [meshTime_succ]; linarith
    have hJ := local_cost_upper hu hz Lc B C hLc hB hC _ _ ha hlt (H _ (by omega))
    have hd : meshTime dt (j+1)-meshTime dt j = dt := by rw [meshTime_succ]; ring
    rw [hd] at hJ
    change dt*running (z (meshTime dt j)) (cellAverage dt u j) ≤ _ at hJ
    have hp := mul_le_mul_of_nonneg_left (abs_le.mp (hcJ j hj)).2 hdt.le
    dsimp [R]
    linarith only [hJ,hp]
  have hs₂ (ht : u = stepControl dt v) (j : ℕ) (hj : j < N) :
      (∫ t in meshTime dt j..meshTime dt (j+1), running (z t) (u t)) ≤
       dt*running (realEuler dt v j) (v j)+R := by
    have he := local_step_cost_lower hv (ht ▸ hz) Lc B C hLc hB hC hdt j (H _ (by omega))
    have hp := mul_le_mul_of_nonneg_left (abs_le.mp (hcJ j hj)).1 hdt.le
    rw [ht, stepControl_cellAverage hdt] at hp
    rw [ht]
    dsimp [R]
    linarith only [he,hp]
  have hsum := sum_cells_integral (fun t => running (z t) (u t)) dt N hi
  rw [hh] at hsum
  have hR : (N:ℝ)*R = h*(G+(Lc:ℝ)*B*dt) := by
    dsimp [R]
    rw [← mul_assoc]
    exact congrArg (fun x : ℝ => x*(G+(Lc:ℝ)*B*dt)) hh
  constructor
  · have hp := Finset.sum_le_sum (s:=range N) (fun i hi => hs₁ i (mem_range.mp hi))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum, hR] at hp
    unfold realMeshCost actualCost costErr
    linarith only [hp,(abs_le.mp hT).2]
  · intro ht
    have hp := Finset.sum_le_sum (s:=range N) (fun i hi => hs₂ ht i (mem_range.mp hi))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum,hR] at hp
    unfold realMeshCost actualCost costErr
    linarith only [hp,(abs_le.mp hT).1]

#print axioms mesh_cost_compare
end OnlineTreeControl
