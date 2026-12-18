import AABExistence
open Set MeasureTheory Filter
open scoped NNReal Topology
noncomputable section
namespace OnlineTreeControl

set_option maxHeartbeats 800000 in
theorem actual_control_solution_unique {K : ℕ} {h M : ℝ} (hh : 0 ≤ h)
    {u : ℝ → Rates K} (hu : isControl M u) {z w : ℝ → State K}
    (hz : Solution h u z) (hw : Solution h u w) :
    EqOn z w (Icc 0 h) := by
  obtain ⟨L,_,B,_,hL,_,hB,_⟩ := uniform_control_model K M
  have hBe (t : ℝ) (v : State K) : ‖extendedField u t v‖ ≤ B :=
    hB (proj v,u t) ⟨proj_feasible v,hu.2 t⟩
  let P := picardIntegral hh (extendedField_measurable hu) B hBe (initial K)
  let p : C(Icc 0 h,State K) := ⟨fun t => z t, hz.continuous_path.comp continuous_subtype_val⟩
  let q : C(Icc 0 h,State K) := ⟨fun t => w t, hw.continuous_path.comp continuous_subtype_val⟩
  have hfix (v : ℝ → State K) (hv : Solution h u v)
      (r : C(Icc 0 h,State K)) (hr : ∀ t : Icc 0 h, r t = v t) :
      Function.IsFixedPt P r := by
    apply ContinuousMap.ext
    intro t
    change initial K + (∫ s in 0..(t:ℝ), extendedField u s (extendPath hh r s)) = r t
    have he : (∫ s in 0..(t:ℝ), extendedField u s (extendPath hh r s)) =
        ∫ s in 0..(t:ℝ), dynamics (v s) (u s) := by
      rw [intervalIntegral.integral_of_le t.2.1,intervalIntegral.integral_of_le t.2.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      let k : Icc 0 h := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
      change dynamics (proj (extendPath hh r k)) (u s) = _
      rw [extend_in,hr,proj_eq (hv.feasible_path s k.2)]
    rw [he,← hv.drift_integral 0 t le_rfl t.2.1 t.2.2,hv.initial_eq,hr]
    abel
  have hp := hfix z hz p (fun _ => rfl)
  have hq := hfix w hw q (fun _ => rfl)
  let D : ℝ≥0 := L*(1+massBound K)
  let D' := (D:ℝ)*h
  have hcoeff : Tendsto (fun n : ℕ => D'^n/(n.factorial:ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop D'
  intro t ht
  let s : Icc 0 h := ⟨t,ht⟩
  have hdist (n : ℕ) : dist (p s) (q s) ≤ (D' ^ n / (n.factorial:ℝ))*dist p q := by
    have hb := picard_iterate_bound hh (extendedField_measurable hu) B D hBe
      (extendedField_lipschitz hu L hL) (initial K) p q n s
    change dist ((P^[n]) p s) ((P^[n]) q s) ≤ ((D:ℝ)*(s:ℝ))^n/(n.factorial:ℝ)*dist p q at hb
    rw [hp.iterate n,hq.iterate n] at hb
    refine hb.trans ?_
    unfold D'
    gcongr
    · exact mul_nonneg D.coe_nonneg ht.1
    · exact ht.2
  have htnd := hcoeff.mul_const (dist p q)
  rw [zero_mul] at htnd
  have hl := ge_of_tendsto htnd (Eventually.of_forall hdist)
  exact dist_eq_zero.mp (le_antisymm hl dist_nonneg)

#print axioms actual_control_solution_unique
end OnlineTreeControl
