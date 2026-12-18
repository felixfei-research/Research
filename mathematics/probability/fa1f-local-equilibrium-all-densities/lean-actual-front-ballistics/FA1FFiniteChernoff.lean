import FA1FFiniteUniformTilt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FFront

lemma tilt_positive (N : ℕ) {q lam t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {f : Obs N} (hf : ∀ u, 0≤f u) (u : FiniteState N) :
    0≤finiteTiltSemigroup N q lam t f u := by
  rw [finiteTilt_actual_poisson_paths]
  refine mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun k => ?_)
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun a _ => mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i _ => actionLaw_nonneg N hq hQ (a i))
      (Real.exp_nonneg _)) (hf _)

lemma tilt_mono (N : ℕ) {q lam t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {f g : Obs N} (hfg : ∀ u, f u≤g u) (u : FiniteState N) :
    finiteTiltSemigroup N q lam t f u ≤ finiteTiltSemigroup N q lam t g u := by
  have H := tilt_positive N (lam:=lam) hq hQ ht
    (f:=g-f) (fun v => sub_nonneg.mpr (hfg v)) u
  rwa [map_sub,Pi.sub_apply,sub_nonneg] at H

lemma tilt_one_norm_bound (N : ℕ) {q lam t : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hlam : |lam|≤1) (ht : 0≤t) (u : FiniteState N) :
    finiteTiltSemigroup N q lam t 1 u ≤ Real.exp (t*(2*|lam|)) := by
  have H := norm_le_pi_norm (finiteTiltSemigroup N q lam t 1) u
  rw [Real.norm_eq_abs] at H
  exact (le_abs_self _).trans (H.trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (by rw [norm_one,mul_one]; exact finite_physical_tilt_norm N hq hQ hlam ht)))

lemma tilt_one_block_iteration (N : ℕ) {q lam T r : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hT : 0≤T) (hr : 0≤r)
    (H : ∀ u, finiteTiltSemigroup N q lam T 1 u ≤ r) (n : ℕ) (u : FiniteState N) :
    finiteTiltSemigroup N q lam (n*T) 1 u ≤ r^n := by
  induction n with
  | zero => simp [finiteTiltSemigroup]
  | succ n IH =>
    rw [Nat.cast_succ,add_mul,one_mul,finiteTiltSemigroup_add,ContinuousLinearMap.mul_apply]
    let c : Obs N := r • (1 : Obs N)
    have HC : ∀ v, finiteTiltSemigroup N q lam T 1 v ≤ c v := by
      intro v
      simpa [c,Pi.smul_apply,smul_eq_mul] using H v
    refine (tilt_mono N hq hQ (by positivity : 0≤(n:ℝ)*T) HC u).trans ?_
    change (finiteTiltSemigroup N q lam (n*T) (r • (1:Obs N))) u ≤ _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,pow_succ']
    exact mul_le_mul_of_nonneg_left IH hr

lemma tilt_one_bound_all_times (N : ℕ) {q lam T r t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hT : 0<T) (hr : 0≤r) (ht : 0≤t)
    (hlam : |lam|≤1) (H : ∀ u, finiteTiltSemigroup N q lam T 1 u ≤ r)
    (u : FiniteState N) :
    finiteTiltSemigroup N q lam t 1 u ≤ Real.exp (T*(2*|lam|)) * r^(⌊t/T⌋₊) := by
  let n := ⌊t/T⌋₊
  let s := t - (n:ℝ)*T
  have hn : (n:ℝ)≤t/T := Nat.floor_le (by positivity)
  have hn' : t/T<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : 0≤s := sub_nonneg.mpr ((le_div_iff₀ hT).mp hn)
  have hs' : s≤T := by
    have E := (div_lt_iff₀ hT).mp hn'
    dsimp [s]; linarith only [E]
  have ht' : t=s+(n:ℝ)*T := by dsimp [s]; ring
  change finiteTiltSemigroup N q lam t 1 u ≤ Real.exp (T*(2*|lam|)) * r^n
  rw [ht',finiteTiltSemigroup_add,ContinuousLinearMap.mul_apply]
  let c : Obs N := r^n • (1 : Obs N)
  have HC : ∀ v, finiteTiltSemigroup N q lam ((n:ℝ)*T) 1 v ≤ c v := by
    intro v
    simpa [c,Pi.smul_apply,smul_eq_mul] using tilt_one_block_iteration N hq hQ hT.le hr H n v
  refine (tilt_mono N hq hQ hs HC u).trans ?_
  change (finiteTiltSemigroup N q lam s (r^n • (1:Obs N))) u ≤ _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm (Real.exp (T*(2*|lam|)))]
  exact mul_le_mul_of_nonneg_left ((tilt_one_norm_bound N hq hQ hlam hs u).trans <|
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs' (by positivity))) (pow_nonneg hr _)


lemma tiltOne_summable (N : ℕ) (q lam t : ℝ) (u : FiniteState N) :
    Summable (fun k : ℕ => (t*(N+1))^k/(k.factorial:ℝ) *
      ∑ a : Fin k→FrontAction N, traceProb q a *
        Real.exp (lam * ((markedTrace u a).2:ℝ))) := by
  let c : ℝ := t*(N+1)
  let P := tiltStepMap N q lam
  let eval : (Obs N →L[ℝ] Obs N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj u).comp (ContinuousLinearMap.apply ℝ (Obs N) (1:Obs N))
  have HE := eval.summable (NormedSpace.expSeries_summable' (𝕂:=ℝ) (c • P))
  apply HE.congr
  intro k
  have HA (k : ℕ) (g : Obs N) : ((c • P)^k) g = c^k • (P^k) g := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [pow_succ',pow_succ' P,pow_succ' c,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
          IH,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  simp only [eval, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smul_apply,HA,Pi.smul_apply,smul_eq_mul]
  change (k.factorial:ℝ)⁻¹ * (c^k * (P^k) (1:Obs N) u) = _
  rw [tiltStep_pow_markedTrace]
  simp only [Pi.one_apply,mul_one]
  unfold c
  ring

def finitePhysicalFrontLowerTail (N : ℕ) (q t x : ℝ) (u : FiniteState N) : ℝ :=
  Real.exp (-(t*(N+1))) * ∑' k : ℕ, (t*(N+1))^k/(k.factorial:ℝ) *
    ∑ a : Fin k→FrontAction N, traceProb q a * (if ((markedTrace u a).2:ℝ)≤x then 1 else 0)

lemma finite_lower_tail_chernoff (N : ℕ) {q lam t : ℝ} (x : ℝ) (u : FiniteState N)
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (hlam : 0≤lam) :
    finitePhysicalFrontLowerTail N q t x u ≤ Real.exp (lam*x)*finiteTiltSemigroup N q (-lam) t 1 u := by
  unfold finitePhysicalFrontLowerTail
  rw [finiteTilt_actual_poisson_paths]
  simp only [Pi.one_apply,mul_one]
  rw [← mul_assoc,mul_comm (Real.exp (lam*x)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [← tsum_mul_left]
  let A (k : ℕ) := (t*(N+1))^k/(k.factorial:ℝ) *
    ∑ a : Fin k→FrontAction N, traceProb q a * (if ((markedTrace u a).2:ℝ)≤x then 1 else 0)
  let B (k : ℕ) := Real.exp (lam*x)*((t*(N+1))^k/(k.factorial:ℝ) *
    ∑ a : Fin k→FrontAction N, traceProb q a * Real.exp (-lam*((markedTrace u a).2:ℝ)))
  change ∑' k, A k ≤ ∑' k, B k
  have hB : Summable B := (tiltOne_summable N q (-lam) t u).mul_left _
  have hA (k : ℕ) : 0≤A k := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
    exact mul_nonneg (Finset.prod_nonneg fun i _ => actionLaw_nonneg N hq hQ (a i))
       (by split <;> norm_num)
  have HAB (k : ℕ) : A k ≤ B k := by
    dsimp [A,B]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => actionLaw_nonneg N hq hQ (a i))
    split
    · rename_i h
      rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left h hlam]
    · positivity
  exact Summable.tsum_le_tsum HAB (Summable.of_nonneg_of_le hA HAB hB) hB

/-- Exact inequality for the paper's lower-displacement event, including the
entire residual fractional block, uniformly over sufficiently large N. -/
theorem finite_physical_front_ballistic_lower_tail {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ b c C : ℝ, 0<b ∧ 0<c ∧ 0<C ∧
    ∀ᶠ N in atTop, ∀ t≥0, ∀ u : FiniteState N,
      finitePhysicalFrontLowerTail N q t (b*t) u ≤ C * Real.exp (-c*t) := by
  obtain ⟨T,hT,lam,hlam,hlam1,r,hr,hr1,H⟩ := finite_physical_front_block_contraction hq hQ
  let c : ℝ := -Real.log r/(2*T)
  have hc : 0<c := div_pos (neg_pos.mpr (Real.log_neg hr hr1)) (by positivity)
  let b := c/lam
  have hb : 0<b := div_pos hc hlam
  let C := Real.exp (T*(2*lam)-Real.log r)
  refine ⟨b,c,C,hb,hc,Real.exp_pos _,?_⟩
  filter_upwards [H] with N H t ht u
  have Q := tilt_one_bound_all_times N hq.le hQ.le hT hr.le ht
    (lam:=-lam) (by simpa [abs_of_pos hlam] using hlam1) H u
  rw [abs_neg,abs_of_pos hlam] at Q
  apply (finite_lower_tail_chernoff N (b*t) u hq.le hQ.le ht hlam.le).trans
  apply (mul_le_mul_of_nonneg_left Q (Real.exp_nonneg _)).trans
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hr]
  unfold C
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have Hfloor := Nat.lt_floor_add_one (t/T)
  have Hr := mul_le_mul_of_nonpos_left Hfloor.le (Real.log_neg hr hr1).le
  have Hb : lam*b=c := by dsimp [b]; field_simp
  have Hc : Real.log r*(t/T) = -2*c*t := by dsimp [c]; field_simp
  calc
    lam*(b*t)+(T*(2*lam)+Real.log r*(⌊t/T⌋₊:ℝ))
       ≤ lam*b*t + T*(2*lam) + Real.log r*(t/T) - Real.log r := by
          rw [mul_add] at Hr
          linarith only [Hr, show lam*(b*t)=lam*b*t by ring]
    _ = T*(2*lam)-Real.log r + -c*t := by rw [Hb,Hc]; ring

#print axioms finite_physical_front_ballistic_lower_tail

end FA1FFront
