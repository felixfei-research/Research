import AABActualStatePath
import AABUniqueness

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {K : ℕ}
attribute [local irreducible] dynamics running proj feasible massBound

theorem robust_same_control_feasible_ode {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ → Rates K) (hu : isControl M u)
      (v : ℝ → State K) (hv : Measurable v) (hf : ∀ t ∈ Set.Icc 0 h, feasible (v t))
      (δ : ℝ) (hδ : 0 ≤ δ)
      (he : ∀ t ∈ Set.Icc 0 h,
        ‖v t - (initial K + ∫ s in 0..t, dynamics (v s) (u s))‖ ≤ δ),
      ∃ z, Solution h u z ∧ ∀ t ∈ Set.Icc 0 h, ‖v t-z t‖ ≤ C*δ := by
  obtain ⟨L,_,B,_,hL,_,hB,_⟩ := uniform_control_model K M
  let D : ℝ≥0 := L*(1+massBound K)
  let r : ℝ := D*h
  have hr : 0 ≤ r := mul_nonneg D.coe_nonneg hh
  have hcoeff : Tendsto (fun n : ℕ => r^n/(n.factorial:ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop r
  have hsmall : ∀ᶠ n in atTop, r^n/(n.factorial:ℝ) < 1/2 :=
    hcoeff.eventually_lt_const (by norm_num)
  obtain ⟨N,hN⟩ := hsmall.exists
  let T : ℝ := ∑ i ∈ Finset.range N, r^i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => pow_nonneg hr i)
  refine ⟨1+2*T*r,by positivity,?_⟩
  intro u hu v hv hf δ hδ he
  obtain ⟨z,hz⟩ := actual_control_solution_exists hh hM hu
  refine ⟨z,hz,?_⟩
  have hExt := extendedField_measurable hu
  have hBe (t : ℝ) (z : State K) : ‖extendedField u t z‖ ≤ B :=
    hB (proj z,u t) ⟨proj_feasible z, hu.2 t⟩
  have hLip := extendedField_lipschitz hu L hL
  let P := picardIntegral hh hExt B hBe (initial K)
  let q : C(Set.Icc 0 h, State K) := ⟨fun t => z t,hz.continuous_path.comp continuous_subtype_val⟩
  have hq : Function.IsFixedPt P q := by
    apply ContinuousMap.ext
    intro t
    unfold P picardIntegral
    change initial K + (∫ s in 0..(t:ℝ), extendedField u s (extendPath hh q s)) = z t
    have hEq : (∫ s in 0..(t:ℝ), extendedField u s (extendPath hh q s)) =
          ∫ s in 0..(t:ℝ), dynamics (z s) (u s) := by
      rw [intervalIntegral.integral_of_le t.2.1,intervalIntegral.integral_of_le t.2.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      let k : Set.Icc 0 h := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
      change dynamics (proj (extendPath hh q k)) (u s) = _
      rw [extend_in, show q k = z s from rfl,proj_eq (hz.feasible_path s k.2)]
    rw [hEq,← hz.drift_integral 0 t le_rfl t.2.1 t.2.2,hz.initial_eq]
    abel
  let f (s : ℝ) := extendedField u s (v s)
  have hm : Measurable f := hExt.comp (measurable_id.prodMk hv)
  have hi (t : Set.Icc 0 h) : IntervalIntegrable f volume 0 t :=
    bounded_interval_integrable_vector hm.stronglyMeasurable t.2.1 (fun s _ => hBe s (v s))
  let p : C(Set.Icc 0 h, State K) :=
    { toFun := fun t => initial K + ∫ s in 0..(t:ℝ), f s
      continuous_toFun := by
        apply (LipschitzWith.of_dist_le_mul (K:=B) ?_).continuous
        intro t s
        rw [dist_eq_norm,add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
          (hi t) (hi s),Subtype.dist_eq,Real.dist_eq]
        exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hBe r (v r)) }
  have hclose (t : Set.Icc 0 h) : dist (v t) (p t) ≤ δ := by
    rw [dist_eq_norm]
    change ‖v t - (initial K + ∫ s in 0..(t:ℝ), f s)‖ ≤ δ
    have hEq : (∫ s in 0..(t:ℝ), f s) = ∫ s in 0..(t:ℝ), dynamics (v s) (u s) := by
      rw [intervalIntegral.integral_of_le t.2.1,intervalIntegral.integral_of_le t.2.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      change dynamics (proj (v s)) (u s) = _
      rw [proj_eq (hf s ⟨hs.1.le,hs.2.trans t.2.2⟩)]
    rw [hEq]
    exact he t t.2
  have hPbound (p q : C(Set.Icc 0 h, State K)) (m : ℕ) :
      dist ((P^[m]) p) ((P^[m]) q) ≤ (r^m/(m.factorial:ℝ))*dist p q := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    refine (picard_iterate_bound hh hExt B D hBe hLip (initial K) p q m t).trans ?_
    have htr : (D:ℝ)*(t:ℝ) ≤ r :=
      mul_le_mul_of_nonneg_left t.2.2 D.coe_nonneg
    gcongr
    exact mul_nonneg D.coe_nonneg t.2.1
  have hApp : dist p (P p) ≤ r*δ := by
    apply (ContinuousMap.dist_le (mul_nonneg hr hδ)).mpr
    intro t
    rw [dist_eq_norm]
    unfold P picardIntegral
    change ‖(initial K + ∫ s in 0..(t:ℝ), f s) -
        (initial K + ∫ s in 0..(t:ℝ), extendedField u s (extendPath hh p s))‖ ≤ r*δ
    rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (hi t)
      (measurableIntegral_integrable hh hExt B hBe p 0 t)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(D:ℝ)*δ) ?_).trans ?_
    · intro s hs
      rw [Set.uIoc_of_le t.2.1] at hs
      let k : Set.Icc 0 h := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
      change ‖extendedField u s (v s)-extendedField u s (extendPath hh p k)‖ ≤ _
      rw [extend_in,← dist_eq_norm]
      exact ((hLip s).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hclose k) D.coe_nonneg)
    · rw [sub_zero,abs_of_nonneg t.2.1]
      calc
        _ ≤ ((D:ℝ)*δ)*h := mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg D.coe_nonneg hδ)
        _ = r*δ := by unfold r; ring
  have hTel (m : ℕ) :
      dist p ((P^[m]) p) ≤ (∑ i ∈ Finset.range m,r^i)*(r*δ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,add_mul]
      refine (dist_triangle p ((P^[m]) p) ((P^[m+1]) p)).trans (add_le_add ih ?_)
      rw [Function.iterate_succ_apply]
      refine (hPbound p (P p) m).trans ?_
      calc
        _ ≤ (r^m/(m.factorial:ℝ))*(r*δ) :=
          mul_le_mul_of_nonneg_left hApp (by positivity)
        _ ≤ r^m*(r*δ) := mul_le_mul_of_nonneg_right
          (div_le_self (pow_nonneg hr _) (by exact_mod_cast Nat.factorial_pos m)) (mul_nonneg hr hδ)
  have hpq : dist p q ≤ 2*T*(r*δ) := by
    have hb : dist ((P^[N]) p) q ≤ (1/2:ℝ)*dist p q := by
      have hpp := hPbound p q N
      rw [hq.iterate N] at hpp
      exact hpp.trans (mul_le_mul_of_nonneg_right hN.le dist_nonneg)
    have ht := (dist_triangle p ((P^[N]) p) q).trans (add_le_add (hTel N) hb)
    change dist p q ≤ T*(r*δ)+(1/2:ℝ)*dist p q at ht
    linarith only [ht]

  intro t ht
  let s : Set.Icc 0 h := ⟨t,ht⟩
  rw [← dist_eq_norm]
  calc
    _ ≤ dist (v t) (p s) + dist (p s) (q s) := dist_triangle _ _ _
    _ ≤ δ + 2*T*(r*δ) := add_le_add (hclose s)
      ((ContinuousMap.dist_apply_le_dist s (f:=p) (g:=q)).trans hpq)
    _ = _ := by ring

#print axioms robust_same_control_feasible_ode
