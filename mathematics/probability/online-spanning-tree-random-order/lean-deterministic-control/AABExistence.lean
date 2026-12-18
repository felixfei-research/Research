import AABPicard
open Set Finset MeasureTheory
open scoped NNReal
noncomputable section
namespace OnlineTreeControl

def massLinear (K : ℕ) : State K →L[ℝ] ℝ :=
  ∑ i : Fin K, (((i.val+1:ℕ):ℝ)) • ContinuousLinearMap.proj i

theorem massLinear_apply (K : ℕ) (z : State K) : massLinear K z = smallMass K z := by
  simp [massLinear, smallMass, ContinuousLinearMap.sum_apply]

def extendedField {K : ℕ} (u : ℝ → Rates K) (t : ℝ) (z : State K) : State K :=
  dynamics (proj z) (u t)

set_option maxHeartbeats 300000 in
theorem extendedField_measurable {K : ℕ} {M : ℝ} {u : ℝ → Rates K} (hu : isControl M u) :
    Measurable (fun w : ℝ × State K => extendedField u w.1 w.2) := by
  have hp : Measurable (proj : State K → State K) := (proj_lipschitz K).continuous.measurable
  have hpr : Measurable (fun w : ℝ × State K => proj w.2) := hp.comp measurable_snd
  have ht : Measurable (fun w : ℝ × State K => u w.1) := hu.1.comp measurable_fst
  have hm : Measurable (fun p : State K × Rates K => dynamics p.1 p.2) :=
    (joint_dynamics_smooth K).continuous.measurable
  have hpair : Measurable (fun w : ℝ × State K => (proj w.2,u w.1)) := hpr.prodMk ht
  exact Measurable.comp (g := fun p : State K × Rates K => dynamics p.1 p.2)
    (f := fun w : ℝ × State K => (proj w.2,u w.1)) hm hpair

theorem extendedField_lipschitz {K : ℕ} {M : ℝ} {u : ℝ → Rates K} (hu : isControl M u)
    (L : ℝ≥0) (hL : LipschitzOnWith L (fun p : State K × Rates K => dynamics p.1 p.2) (block K M))
    (t : ℝ) : LipschitzWith (L*(1+massBound K)) (extendedField u t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hL.dist_le_mul (proj x,u t) ⟨proj_feasible x,hu.2 t⟩
    (proj y,u t) ⟨proj_feasible y,hu.2 t⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h
  refine h.trans ?_
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((proj_lipschitz K).dist_le_mul x y) L.coe_nonneg

theorem extendedField_nonnegative_pin {K : ℕ} {M : ℝ} {u : ℝ → Rates K}
    (hM : 0 ≤ M) (hu : isControl M u) (t : ℝ) (z : State K) (k : Fin K) (hz : z k ≤ 0) :
    0 ≤ extendedField u t z k := by
  have he : proj z k = 0 := by simp [proj,clip, max_eq_left ((min_le_right 1 (z k)).trans hz)]
  have h := loss_bound (proj_feasible z) (qOf (u t)) (gOf (u t)) M hM
    (fun i j => ⟨(hu.2 t).1 _,(hu.2 t).2 _⟩) (fun i => ⟨(hu.2 t).1 _,(hu.2 t).2 _⟩) k
  simpa [extendedField,dynamics,he] using h

set_option maxHeartbeats 900000 in
theorem actual_control_solution_exists {K : ℕ} {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    {u : ℝ → Rates K} (hu : isControl M u) : ∃ z, Solution h u z := by
  obtain ⟨L,_,B,_,hL,_,hB,_⟩ := uniform_control_model K M
  have hBe (t : ℝ) (z : State K) : ‖extendedField u t z‖ ≤ B :=
    hB (proj z,u t) ⟨proj_feasible z, hu.2 t⟩
  have hFm := extendedField_measurable hu
  obtain ⟨p,h0,hint⟩ := measurable_integral_ode hh hFm B _
    hBe (extendedField_lipschitz hu L hL) (initial K)
  let z := extendPath hh p
  have hzc : Continuous z := continuous_extend hh p
  have hi (a b : ℝ) : IntervalIntegrable (fun t => extendedField u t (z t)) volume a b :=
    measurableIntegral_integrable hh hFm B hBe p a b
  have hn (t : ℝ) (ht : t ∈ Icc 0 h) (k : Fin K) : 0 ≤ z t k := by
    by_contra! htneg
    let S := Icc 0 t ∩ (fun s => z s k) ⁻¹' Ici 0
    have hS : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_Ici.preimage ((continuous_apply k).comp hzc))
    have hne : S.Nonempty := ⟨0, ⟨le_rfl,ht.1⟩, by
      change 0 ≤ z 0 k
      rw [show z 0=initial K from h0]
      exact (initial_feasible K).1 k⟩
    obtain ⟨s,hs,hmax⟩ := hS.exists_isGreatest hne
    have hs' : s ∈ Icc 0 h := ⟨hs.1.1,hs.1.2.trans ht.2⟩
    have hder : 0 ≤ ∫ r in s..t, (extendedField u r (z r)) k := by
      rw [intervalIntegral.integral_of_le hs.1.2]
      apply setIntegral_nonneg measurableSet_Ioc
      intro r hr
      have hneg : z r k < 0 := by
        by_contra! hpr
        exact (not_le.mpr hr.1) (hmax ⟨⟨hs.1.1.trans hr.1.le,hr.2⟩,hpr⟩)
      exact extendedField_nonnegative_pin hM hu r _ k hneg.le
    have he := congrArg (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin K => ℝ) k)
      (hint s t hs' ht)
    rw [← (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin K => ℝ) k).intervalIntegral_comp_comm (hi s t)] at he
    change z t k-z s k = (∫ r in s..t, (extendedField u r (z r)) k) at he
    have hsp : 0 ≤ z s k := hs.2
    linarith
  have hzF (t : ℝ) (ht : t ∈ Icc 0 h) : feasible (z t) := by
    refine ⟨hn t ht, ?_⟩
    have he := congrArg (massLinear K) (hint 0 t ⟨le_rfl,hh⟩ ht)
    rw [map_sub, ← (massLinear K).intervalIntegral_comp_comm (hi 0 t)] at he
    simp only [massLinear_apply] at he
    have hnon : ∫ r in 0..t, smallMass K (extendedField u r (z r)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.1]
      apply setIntegral_nonpos measurableSet_Ioc
      intro r _
      exact drift_mass_nonpos (proj_feasible (z r)) _ _
        (fun i j => (hu.2 r).1 _) (fun i => (hu.2 r).1 _)
    change smallMass K (z t)-smallMass K (z 0) = _ at he
    rw [show z 0=initial K from h0] at he
    linarith [(initial_feasible K).2]
  refine ⟨z,hzc,hzF,h0, fun a b ha hab hb => ?_⟩
  rw [hint a b ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change dynamics (proj (z t)) (u t) = dynamics (z t) (u t)
  rw [proj_eq (hzF t ⟨ha.trans ht.1.le,ht.2.trans hb⟩)]

#print axioms actual_control_solution_exists
end OnlineTreeControl
