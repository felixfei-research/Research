import FA1FPhysicalTiltBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Filter MeasureTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace FA1FFront

lemma finite_semigroup_deriv (N : ℕ) (A : Obs N →L[ℝ] Obs N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • A)) (NormedSpace.exp ℝ (s • A)*A) s :=
  hasDerivAt_exp_smul_const A s

lemma finite_semigroup_deriv_left (N : ℕ) (A : Obs N →L[ℝ] Obs N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • A)) (A*NormedSpace.exp ℝ (s • A)) s :=
  hasDerivAt_exp_smul_const' A s

lemma finite_semigroup_cont (N : ℕ) (A : Obs N →L[ℝ] Obs N) :
    Continuous (fun t : ℝ => NormedSpace.exp ℝ (t • A)) :=
  continuous_iff_continuousAt.mpr (fun s=>(finite_semigroup_deriv N A s).continuousAt)

lemma linear_exp_duhamel (N : ℕ) (A B : Obs N →L[ℝ] Obs N) (t : ℝ) :
    NormedSpace.exp ℝ (t • A)-NormedSpace.exp ℝ (t • B) =
      ∫ s in 0..t, NormedSpace.exp ℝ (s • A)*(A-B)*NormedSpace.exp ℝ ((t-s) • B) := by
  let Q : ℝ → (Obs N →L[ℝ] Obs N) := fun s=>NormedSpace.exp ℝ (s • A)
  let P : ℝ → (Obs N →L[ℝ] Obs N) := fun s=>NormedSpace.exp ℝ (s • B)
  have HA : Continuous Q := finite_semigroup_cont N A
  have HB : Continuous P := finite_semigroup_cont N B
  have Hd (s : ℝ) : HasDerivAt (fun r => Q r*P (t-r)) (Q s*(A-B)*P (t-s)) s := by
    have Hs : HasDerivAt (fun r : ℝ=>t-r) (-1:ℝ) s := by
      simpa only [zero_sub] using ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have Hp := (finite_semigroup_deriv_left N B (t-s)).scomp s Hs
    have Hq := finite_semigroup_deriv N A s
    have Hk := Hq.mul Hp
    simp only [zero_sub,one_smul,neg_smul] at Hk
    convert Hk using 1
    · change _ = _ + _
      change Q s*(A-B)*P (t-s) = (Q s*A)*P (t-s) + Q s * -(B*P (t-s))
      noncomm_ring
  have Hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _=>Hd s)
    (((HA.mul continuous_const).mul (HB.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t)
  change Q t-P t=∫ s in 0..t,Q s*(A-B)*P (t-s)
  rw [Hi]
  simp [Q,P]

theorem finiteTilt_duhamel_norm (N : ℕ) {q lam t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hlam : |lam| ≤1) (ht : 0≤t) :
    ‖finiteTiltSemigroup N q lam t-finiteFrontSemigroup N q t‖ ≤
      t*(2*|lam|)*Real.exp (t*(2*|lam|)) := by
  have H := linear_exp_duhamel N (finiteTiltGen N q lam) (frontGenMap N q) t
  change finiteTiltSemigroup N q lam t-finiteFrontSemigroup N q t =
    ∫ s in 0..t,finiteTiltSemigroup N q lam s*(finiteTiltGen N q lam-frontGenMap N q)*
       finiteFrontSemigroup N q (t-s) at H
  rw [H]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(2*|lam|)*Real.exp (t*(2*|lam|))) ?_).trans_eq ?_
  · intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have hs0 := hs.1.le
    have hsT := hs.2
    have Hn := finite_physical_tilt_norm N hq hQ hlam hs0
    have Hd := finiteTiltGen_difference_norm N hq hQ hlam
    have Hp := finiteFront_norm_contract N hq hQ (sub_nonneg.mpr hsT)
    have Hx := norm_mul_le (finiteTiltSemigroup N q lam s) (finiteTiltGen N q lam-frontGenMap N q)
    have Hm := mul_le_mul Hx Hp (norm_nonneg _)
      (mul_nonneg (norm_nonneg (finiteTiltSemigroup N q lam s)) (norm_nonneg (finiteTiltGen N q lam-frontGenMap N q)))
    refine (norm_mul_le _ _).trans (Hm.trans ?_)
    rw [mul_one,mul_comm (2*|lam|)]
    apply mul_le_mul
    · exact Hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsT (by positivity)))
    · exact Hd
    · exact norm_nonneg _
    · positivity
  · rw [sub_zero,abs_of_nonneg ht]
    ring

lemma finiteTilt_one_integral (N : ℕ) (q lam t : ℝ) :
    finiteTiltSemigroup N q lam t (fun _=>1)-(fun _=>1) =
      ∫ s in 0..t, finiteTiltSemigroup N q lam s ((finiteTiltGen N q lam-frontGenMap N q) (fun _=>1)) := by
  let A := finiteTiltGen N q lam
  let f : Obs N := fun _=>1
  let ev : (Obs N →L[ℝ] Obs N) →L[ℝ] Obs N := ContinuousLinearMap.apply ℝ (Obs N) f
  have H0 : frontGenMap N q f=0 := by
    funext u
    change (N+1:ℝ)*(frontStep N q f u-f u)=0
    rw [frontStep_one]
    simp [f]
  have Hd (s : ℝ) : HasDerivAt (fun r=>(finiteTiltSemigroup N q lam r) f)
        (finiteTiltSemigroup N q lam s ((A-frontGenMap N q) f)) s := by
    have H := ev.hasFDerivAt.comp_hasDerivAt s (finite_semigroup_deriv N A s)
    change HasDerivAt (fun r => (finiteTiltSemigroup N q lam r) f) ((finiteTiltSemigroup N q lam s) (A f)) s at H
    simpa only [ContinuousLinearMap.sub_apply,H0,sub_zero] using H
  have HP : Continuous (fun s=>finiteTiltSemigroup N q lam s ((A-frontGenMap N q) f)) :=
    (ContinuousLinearMap.apply ℝ (Obs N) ((A-frontGenMap N q) f)).continuous.comp (finite_semigroup_cont N A)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>Hd s) (HP.intervalIntegrable 0 t)
  have HE : finiteTiltSemigroup N q lam 0 f=f := by simp [finiteTiltSemigroup]
  rw [HE] at H
  exact H.symm

lemma finiteDrift_norm_le_one (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖finiteDrift N q‖≤1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro u
  rw [Real.norm_eq_abs]
  unfold finiteDrift frontDrift
  split <;> rw [abs_le] <;> constructor <;> linarith

/-- Uniform quadratic error for the true marked trace exponential moment,
centered at the unmarked integral of the literal physical jump drift. -/
theorem finiteTilt_first_moment_expansion (N : ℕ) {q lam t : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hlam : |lam| ≤1) (ht : 0≤t) (u : FiniteState N) :
    |finiteTiltSemigroup N q lam t (fun _=>1) u-1 -
      lam*(∫ s in 0..t,finiteFrontSemigroup N q s (finiteDrift N q) u)| ≤
      t*Real.exp (2*t)*(1+4*t)*|lam| ^ 2 := by
  let Q (s : ℝ) := finiteTiltSemigroup N q lam s
  let P (s : ℝ) := finiteFrontSemigroup N q s
  let d := finiteDrift N q
  let D := (finiteTiltGen N q lam-frontGenMap N q) (fun _=>1)
  have hd : ‖D-lam • d‖≤|lam| ^2 := by
    rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
    intro v
    rw [Real.norm_eq_abs]
    exact finiteTiltGen_first_order_one N hq hQ hlam v
  have Hdiff (s : ℝ) (hs : s∈Set.uIoc 0 t) :
      ‖Q s D-lam • (P s d)‖≤Real.exp (2*t)*(1+4*t)*|lam| ^ 2 := by
    rw [Set.uIoc_of_le ht] at hs
    have E : Q s D-lam • (P s d)=Q s (D-lam • d)+lam • ((Q s-P s) d) := by
      rw [map_sub,map_smul,ContinuousLinearMap.sub_apply,smul_sub]
      abel
    rw [E]
    refine (norm_add_le _ _).trans ?_
    have HQ := finite_physical_tilt_norm N hq hQ hlam hs.1.le
    have HP := finiteTilt_duhamel_norm N hq hQ hlam hs.1.le
    have HE : Real.exp (s*(2*|lam|))≤Real.exp (2*t) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (show 2*|lam| ≤2 by linarith) hs.1.le).trans
        (by linarith [hs.2])
    have H1 : ‖Q s (D-lam • d)‖≤Real.exp (2*t)*|lam| ^2 :=
      ((Q s).le_opNorm _).trans (mul_le_mul (HQ.trans HE) hd (norm_nonneg _) (by positivity))
    have H2 : ‖lam • ((Q s-P s) d)‖≤4*t*Real.exp (2*t)*|lam| ^2 := by
      rw [norm_smul,Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_left ((Q s-P s).le_opNorm _) (abs_nonneg _)).trans
      have hP : ‖Q s-P s‖≤t*(2*|lam|)*Real.exp (2*t) :=
        HP.trans (mul_le_mul (mul_le_mul_of_nonneg_right hs.2 (by positivity)) HE (by positivity) (by positivity))
      have Hn := mul_le_mul hP (finiteDrift_norm_le_one N hq hQ) (norm_nonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_left Hn (abs_nonneg _)).trans ?_
      have H0 : 0≤t*Real.exp (2*t)*|lam| ^ 2 := by positivity
      nlinarith only [H0]
    exact (add_le_add H1 H2).trans_eq (by ring)
  have HI := finiteTilt_one_integral N q lam t
  have HA := congrArg (fun v : Obs N=>v u) HI
  have HcA : Continuous (fun s=>Q s D u) :=
    ((ContinuousLinearMap.proj u).comp (ContinuousLinearMap.apply ℝ (Obs N) D)).continuous.comp
      (finite_semigroup_cont N (finiteTiltGen N q lam))
  have HcB : Continuous (fun s=>P s d u) :=
    ((ContinuousLinearMap.proj u).comp (ContinuousLinearMap.apply ℝ (Obs N) d)).continuous.comp
      (finite_semigroup_cont N (frontGenMap N q))
  have HI' : Q t (fun _=>1) u-1 = ∫ s in 0..t,Q s D u := by
    have HcV : Continuous (fun s=>Q s D) :=
      (ContinuousLinearMap.apply ℝ (Obs N) D).continuous.comp (finite_semigroup_cont N (finiteTiltGen N q lam))
    let ev : Obs N →L[ℝ] ℝ := ContinuousLinearMap.proj u
    have HE := ev.intervalIntegral_comp_comm (HcV.intervalIntegrable (μ:=volume) 0 t)
    change Q t (fun _=>1) u-1 = (∫ s in 0..t,Q s D) u at HA
    rw [HA]
    exact HE.symm
  change |Q t (fun _=>1) u-1-lam*(∫ s in 0..t,P s d u)|≤_
  rw [HI',← intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (HcA.intervalIntegrable 0 t)
      ((continuous_const.mul HcB).intervalIntegrable 0 t),←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=Real.exp (2*t)*(1+4*t)*|lam| ^ 2) ?_).trans_eq ?_
  · intro s hs
    exact (norm_le_pi_norm (Q s D-lam • (P s d)) u).trans (Hdiff s hs)
  · rw [sub_zero,abs_of_nonneg ht]
    ring

#print axioms finiteTilt_first_moment_expansion
end FA1FFront
