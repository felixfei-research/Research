import FA1FPhysicalTilt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma exp_linear_remainder {x : ℝ} (h : |x| ≤1) :
    |Real.exp x-1-x|≤|x| ^2 := by
  have H := Complex.norm_exp_sub_one_sub_id_le (x:=(x:ℂ)) (by simpa using h)
  simpa only [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] using H

lemma exp_near_one {x : ℝ} (h : |x| ≤1) : |Real.exp x-1|≤2*|x| := by
  rw [show Real.exp x-1=(Real.exp x-1-x)+x by ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add (exp_linear_remainder h) le_rfl).trans (by
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h)])

def finitePush {N : ℕ} (u : FiniteState N) : FiniteState N :=
  restrictState N (push (extendState N u))

def finitePop {N : ℕ} (u : FiniteState N) : FiniteState N :=
  restrictState N (pop (extendState N u))

def finiteVacancy {N : ℕ} (u : FiniteState N) : ℝ := frontVacancy (extendState N u)

lemma finiteVacancy_bounds {N : ℕ} (u : FiniteState N) : 0≤finiteVacancy u ∧ finiteVacancy u≤1 := by
  unfold finiteVacancy frontVacancy
  split <;> norm_num

/-- Exact bounded jump perturbation of the physical unmarked generator. -/
lemma finiteTiltGen_jump_formula (N : ℕ) (q lam : ℝ) (f : Obs N) (u : FiniteState N) :
    (finiteTiltGen N q lam - frontGenMap N q) f u =
      q*(Real.exp lam-1)*f (finitePush u) +
        (1-q)*finiteVacancy u*(Real.exp (-lam)-1)*f (finitePop u) := by
  change (N+1:ℝ)*(actionTiltStep N q lam f u-f u) -
    (N+1:ℝ)*(frontStep N q f u-f u) = _
  have E : (N+1:ℝ)*(actionTiltStep N q lam f u-f u) -
    (N+1:ℝ)*(frontStep N q f u-f u) =
    ∑ a : FrontAction N, proposalWeight q a.2 *
      (Real.exp (lam*(actionDisplacement a u:ℝ))-1)*f (applyAction a u) := by
    unfold actionTiltStep frontStep
    rw [show (N+1:ℝ)*(_-f u)-(N+1:ℝ)*(_-f u) =
      (N+1:ℝ)*((∑ a : FrontAction N, actionLaw N q a *
        Real.exp (lam*(actionDisplacement a u:ℝ))*f (applyAction a u))-
        ∑ a : FrontAction N,actionLaw N q a*f (applyAction a u)) by ring,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold actionLaw
    field_simp
  rw [E,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_bool,actionDisplacement,proposalWeight,applyAction,Int.cast_zero,Int.cast_one,
    mul_zero,mul_one,Real.exp_zero,sub_self,zero_mul,add_zero,Finset.sum_const_zero]
  unfold finiteVacancy frontVacancy finitePush finitePop
  by_cases hb : extendState N u 0=true <;> simp [hb]

def finiteDrift (N : ℕ) (q : ℝ) : Obs N := fun u=>frontDrift q (extendState N u)

lemma finiteTiltGen_first_order_one (N : ℕ) {q lam : ℝ} (hq : 0≤q) (hQ : q≤1) (hlam : |lam| ≤1)
    (u : FiniteState N) :
    |(finiteTiltGen N q lam-frontGenMap N q) (fun _=>1) u-lam*finiteDrift N q u|≤|lam| ^2 := by
  rw [finiteTiltGen_jump_formula]
  simp only [mul_one]
  have h1 := exp_linear_remainder hlam
  have h2 := exp_linear_remainder (x:=-lam) (by simpa only [abs_neg] using hlam)
  rw [abs_neg] at h2
  obtain ⟨hv0,hv1⟩ := finiteVacancy_bounds u
  have E : finiteDrift N q u=q-(1-q)*finiteVacancy u := rfl
  rw [E]
  rw [show q*(Real.exp lam-1)+(1-q)*finiteVacancy u*(Real.exp (-lam)-1) -
    lam*(q-(1-q)*finiteVacancy u) =
    q*(Real.exp lam-1-lam)+(1-q)*finiteVacancy u*(Real.exp (-lam)-1-(-lam)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hQ) hv0)]
  have Hp := sub_nonneg.mpr hQ
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 hq) (mul_le_mul_of_nonneg_left h2 (mul_nonneg Hp hv0))).trans (by
    have HV := mul_le_of_le_one_right Hp hv1
    have := mul_le_mul_of_nonneg_right HV (sq_nonneg |lam|)
    nlinarith only [this])

lemma finiteTiltGen_difference_apply (N : ℕ) {q lam : ℝ} (hq : 0≤q) (hQ : q≤1) (hlam : |lam| ≤1)
    (f : Obs N) (u : FiniteState N) :
    |(finiteTiltGen N q lam-frontGenMap N q) f u| ≤ 2*|lam| *‖f‖ := by
  rw [finiteTiltGen_jump_formula]
  have h1 := exp_near_one hlam
  have h2 := exp_near_one (x:=-lam) (by simpa only [abs_neg] using hlam)
  rw [abs_neg] at h2
  obtain ⟨hv0,hv1⟩ := finiteVacancy_bounds u
  have hp := sub_nonneg.mpr hQ
  have Hf (w) : |f w|≤‖f‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f w
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg hq,abs_of_nonneg hp,abs_of_nonneg hv0]
  have H1 : q*|Real.exp lam-1| * |f (finitePush u)|≤q*(2*|lam|)*‖f‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hq) (Hf _) (abs_nonneg _) (by positivity)
  have H2 : (1-q)*finiteVacancy u*|Real.exp (-lam)-1| * |f (finitePop u)|≤
      (1-q)*(2*|lam|)*‖f‖ := by
    have H0 := mul_le_of_le_one_right hp hv1
    exact mul_le_mul (mul_le_mul H0 h2 (abs_nonneg _) hp) (Hf _) (abs_nonneg _) (by positivity)
  exact (add_le_add H1 H2).trans_eq (by ring)

lemma finiteTiltGen_difference_norm (N : ℕ) {q lam : ℝ} (hq : 0≤q) (hQ : q≤1) (hlam : |lam| ≤1) :
    ‖finiteTiltGen N q lam-frontGenMap N q‖≤2*|lam| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro u
  rw [Real.norm_eq_abs]
  exact finiteTiltGen_difference_apply N hq hQ hlam f u

#print axioms finiteTiltGen_first_order_one

lemma finiteStep_norm_le_one (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖stepMap N q‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have H := stepLinear_norm N q f
  simp_rw [abs_of_nonneg (actionLaw_nonneg N hq hQ _),actionLaw_sum,one_mul] at H
  simpa only [one_mul] using H

lemma finiteTiltStep_norm_bound (N : ℕ) {q lam : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hlam : |lam| ≤1) : ‖tiltStepMap N q lam‖≤1+2*|lam| /(N+1) := by
  let D := finiteTiltGen N q lam-frontGenMap N q
  have HP : tiltStepMap N q lam = stepMap N q+(N+1:ℝ)⁻¹ • D := by
    unfold D finiteTiltGen frontGenMap
    have E : ((N+1:ℝ) • (tiltStepMap N q lam-1) - (N+1:ℝ) • (stepMap N q-1)) =
        (N+1:ℝ) • ((tiltStepMap N q lam-1)-(stepMap N q-1)) := (smul_sub _ _ _).symm
    rw [E,smul_smul,inv_mul_cancel₀ (by positivity : ((N:ℝ)+1)≠0),one_smul]
    abel
  rw [HP]
  refine (norm_add_le _ _).trans (add_le_add (finiteStep_norm_le_one N hq hQ) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (finiteTiltGen_difference_norm N hq hQ hlam) (by positivity)

lemma exp_CLM_norm_bound (N : ℕ) (A : Obs N →L[ℝ] Obs N) :
    ‖NormedSpace.exp ℝ A‖≤Real.exp ‖A‖ := by
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=Obs N→L[ℝ] Obs N)),
    Real.exp_eq_exp_ℝ,congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ))]
  have H : ∀ k : ℕ, ‖(k.factorial:ℝ)⁻¹ • A^k‖≤‖A‖^k/(k.factorial:ℝ) := by
    intro k
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (norm_pow_le _ _) (by positivity)
  have HH : Summable (fun k : ℕ => ‖A‖^k/(k.factorial:ℝ)) := by
    simpa [div_eq_inv_mul,NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable' (𝕂:=ℝ) ‖A‖)
  have Hsum := HH.of_nonneg_of_le (fun _=>norm_nonneg _) H
  exact (norm_tsum_le_tsum_norm Hsum).trans (Hsum.tsum_le_tsum H HH)

theorem finite_physical_tilt_norm (N : ℕ) {q lam t : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hlam : |lam| ≤1) (ht : 0≤t) :
    ‖finiteTiltSemigroup N q lam t‖≤Real.exp (t*(2*|lam|)) := by
  rw [finiteTilt_uniformized,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  have H := exp_CLM_norm_bound N ((t*(N+1)) • tiltStepMap N q lam)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at H
  have HC := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (finiteTiltStep_norm_bound N hq hQ hlam) (by positivity : 0≤t*(N+1)) ))
  refine (mul_le_mul_of_nonneg_left (H.trans HC) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

lemma finiteFront_norm_contract (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) :
    ‖finiteFrontSemigroup N q t‖≤1 := by
  simpa [finiteTiltSemigroup_zero_tilt] using finite_physical_tilt_norm N hq hQ
    (lam:=0) (by norm_num) ht

#print axioms finite_physical_tilt_norm
end FA1FFront
