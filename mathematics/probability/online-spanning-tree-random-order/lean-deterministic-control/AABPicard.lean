import AABProject
import AABSolution
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory Filter
open scoped NNReal Topology
noncomputable section
namespace OnlineTreeControl

section Picard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def extendPath {h : ℝ} (hh : 0 ≤ h) (p : C(Icc 0 h,E)) (t : ℝ) : E :=
  p (Set.projIcc 0 h hh t)

theorem continuous_extend {h : ℝ} (hh : 0 ≤ h) (p : C(Icc 0 h,E)) :
    Continuous (extendPath hh p) := p.continuous.comp continuous_projIcc

theorem extend_in {h : ℝ} (hh : 0 ≤ h) (p : C(Icc 0 h,E)) (t : Icc 0 h) :
    extendPath hh p t = p t := by simp [extendPath]

theorem measurableIntegral_integrable {f : ℝ → E → E} {h : ℝ} (hh : 0 ≤ h)
    (hf : Measurable (fun w : ℝ × E => f w.1 w.2)) (B : ℝ≥0)
    (hB : ∀ t z, ‖f t z‖ ≤ B) (p : C(Icc 0 h,E)) (a b : ℝ) :
    IntervalIntegrable (fun t => f t (extendPath hh p t)) volume a b := by
  have hm : StronglyMeasurable (fun t => f t (extendPath hh p t)) :=
    (hf.comp (measurable_id.prodMk (continuous_extend hh p).measurable)).stronglyMeasurable
  rcases le_total a b with ht | ht
  · exact bounded_interval_integrable_vector hm ht (fun t _ => hB t _)
  · exact (bounded_interval_integrable_vector hm ht (fun t _ => hB t _)).symm

def picardIntegral {f : ℝ → E → E} {h : ℝ} (hh : 0 ≤ h)
    (hf : Measurable (fun w : ℝ × E => f w.1 w.2)) (B : ℝ≥0)
    (hB : ∀ t z, ‖f t z‖ ≤ B) (x : E) (p : C(Icc 0 h,E)) :
    C(Icc 0 h,E) where
  toFun t := x + ∫ s in 0..(t:ℝ), f s (extendPath hh p s)
  continuous_toFun := by
    apply (LipschitzWith.of_dist_le_mul (K := B) ?_).continuous
    intro t s
    rw [dist_eq_norm]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (measurableIntegral_integrable hh hf B hB p 0 t)
      (measurableIntegral_integrable hh hf B hB p 0 s), Subtype.dist_eq, Real.dist_eq]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hB r _)

theorem picard_fixed_gives_integral {f : ℝ → E → E} {h : ℝ} (hh : 0 ≤ h)
    (hf : Measurable (fun w : ℝ × E => f w.1 w.2)) (B : ℝ≥0)
    (hB : ∀ t z, ‖f t z‖ ≤ B) (x : E) (p : C(Icc 0 h,E))
    (hp : Function.IsFixedPt (picardIntegral hh hf B hB x) p) :
    extendPath hh p 0 = x ∧
      ∀ a b, a ∈ Icc 0 h → b ∈ Icc 0 h →
        extendPath hh p b-extendPath hh p a = ∫ t in a..b, f t (extendPath hh p t) := by
  have he (t : Icc 0 h) : extendPath hh p t = x + ∫ s in 0..(t:ℝ), f s (extendPath hh p s) := by
    rw [extend_in]
    exact (congrFun (congrArg DFunLike.coe hp) t).symm
  constructor
  · simpa using he ⟨0,le_rfl,hh⟩
  · intro a b ha hb
    rw [he ⟨a,ha⟩, he ⟨b,hb⟩, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left
        (measurableIntegral_integrable hh hf B hB p 0 b)
        (measurableIntegral_integrable hh hf B hB p 0 a)]

set_option maxHeartbeats 1000000 in
theorem picard_iterate_bound {f : ℝ → E → E} {h : ℝ} (hh : 0 ≤ h)
    (hf : Measurable (fun w : ℝ × E => f w.1 w.2)) (B L : ℝ≥0)
    (hB : ∀ t z, ‖f t z‖ ≤ B) (hL : ∀ t, LipschitzWith L (f t)) (x : E)
    (p q : C(Icc 0 h,E)) (n : ℕ) (t : Icc 0 h) :
    dist (((picardIntegral hh hf B hB x)^[n]) p t)
      (((picardIntegral hh hf B hB x)^[n]) q t) ≤
      (L*(t:ℝ))^n/(n.factorial:ℝ)*dist p q := by
  let P := picardIntegral hh hf B hB x
  change dist ((P^[n]) p t) ((P^[n]) q t) ≤ _
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist t (f:=p) (g:=q)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',dist_eq_norm]
    change ‖(x + ∫ s in 0..(t:ℝ), f s (extendPath hh ((P^[n]) p) s)) -
      (x + ∫ s in 0..(t:ℝ), f s (extendPath hh ((P^[n]) q) s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (measurableIntegral_integrable hh hf B hB _ 0 t)
      (measurableIntegral_integrable hh hf B hB _ 0 t)]
    let D : ℝ := ((L:ℝ)^ (n+1)/(n.factorial:ℝ))*dist p q
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hpoint (s : ℝ) (hs : s ∈ uIoc 0 (t:ℝ)) :
        ‖f s (extendPath hh ((P^[n]) p) s)-f s (extendPath hh ((P^[n]) q) s)‖ ≤ D*s^n := by
      rw [uIoc_of_le t.2.1] at hs
      let r : Icc 0 h := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
      have h1 := (hL s).dist_le_mul ((P^[n]) p r) ((P^[n]) q r)
      rw [dist_eq_norm] at h1
      change ‖f s (extendPath hh ((P^[n]) p) r)-f s (extendPath hh ((P^[n]) q) r)‖ ≤ _
      rw [extend_in, extend_in]
      refine h1.trans ((mul_le_mul_of_nonneg_left (ih r) L.coe_nonneg).trans_eq ?_)
      dsimp [D,r]
      rw [mul_pow, pow_succ]
      ring
    have hint : IntervalIntegrable (fun s : ℝ => D*s^n) volume 0 t :=
      (by fun_prop : Continuous (fun s : ℝ => D*s^n)).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (ae_of_all _ fun s hs => hpoint s (by rwa [uIoc_of_le t.2.1])) hint).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero, Nat.factorial_succ]
    push_cast
    dsimp [D]
    rw [mul_pow]
    field_simp
    <;> ring

theorem measurable_integral_ode {f : ℝ → E → E} {h : ℝ} (hh : 0 ≤ h)
    (hf : Measurable (fun w : ℝ × E => f w.1 w.2)) (B L : ℝ≥0)
    (hB : ∀ t z, ‖f t z‖ ≤ B) (hL : ∀ t, LipschitzWith L (f t)) (x : E) :
    ∃ p : C(Icc 0 h,E), extendPath hh p 0 = x ∧
      ∀ a b, a ∈ Icc 0 h → b ∈ Icc 0 h →
        extendPath hh p b-extendPath hh p a =
          ∫ t in a..b, f t (extendPath hh p t) := by
  let P := picardIntegral hh hf B hB x
  obtain ⟨n,hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ((L:ℝ)*h)).eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).exists
  let c : ℝ≥0 := ⟨((L:ℝ)*h)^n/(n.factorial:ℝ), by positivity⟩
  have hc : ContractingWith c P^[n] := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    apply (ContinuousMap.dist_le (by positivity)).2
    intro t
    refine (picard_iterate_bound hh hf B L hB hL x u v n t).trans ?_
    dsimp [c]
    gcongr
    · exact mul_nonneg L.coe_nonneg t.2.1
    · exact t.2.2
  exact ⟨_, picard_fixed_gives_integral hh hf B hB x _ hc.isFixedPt_fixedPoint_iterate⟩

#print axioms measurable_integral_ode
#print axioms picard_fixed_gives_integral
end Picard
end OnlineTreeControl
