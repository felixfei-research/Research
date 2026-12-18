import FA1FFrontSeriesLimit
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

abbrev Obs (N : ℕ) := FiniteState N → ℝ

def stepLinear (N : ℕ) (q : ℝ) : Obs N →ₗ[ℝ] Obs N where
  toFun := frontStep N q
  map_add' f g := by
    funext u
    simp only [frontStep,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' t f := by
    funext u
    simp only [frontStep,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

lemma stepLinear_norm (N : ℕ) (q : ℝ) (f : Obs N) :
    ‖stepLinear N q f‖≤(∑ a,|actionLaw N q a|)*‖f‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro u
  change |∑ a : FrontAction N,actionLaw N q a*f (applyAction a u)|≤_
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm f (applyAction a u)

def stepMap (N : ℕ) (q : ℝ) : Obs N →L[ℝ] Obs N :=
  (stepLinear N q).mkContinuous (∑ a,|actionLaw N q a|) (stepLinear_norm N q)

def frontGenMap (N : ℕ) (q : ℝ) : Obs N →L[ℝ] Obs N :=
  (N+1:ℝ) • (stepMap N q - 1)

lemma frontGenMap_apply (N : ℕ) (q : ℝ) (f : Obs N) (u : FiniteState N) :
    frontGenMap N q f u=matrixGenerator N q f u :=
  (matrixGenerator_uniformize N q f u).symm

def finiteFrontSemigroup (N : ℕ) (q t : ℝ) : Obs N →L[ℝ] Obs N :=
  NormedSpace.exp ℝ (t • frontGenMap N q)

lemma finiteFrontSemigroup_add (N : ℕ) (q s t : ℝ) :
    finiteFrontSemigroup N q (s+t) = finiteFrontSemigroup N q s * finiteFrontSemigroup N q t := by
  unfold finiteFrontSemigroup
  rw [add_smul,NormedSpace.exp_add_of_commute]
  exact ((Commute.refl (frontGenMap N q)).smul_left s).smul_right t

lemma clm_pow_application (N : ℕ) (A : Obs N →L[ℝ] Obs N) (k : ℕ) (f : Obs N) :
    (A^k) f = (A : Obs N→Obs N)^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,Function.iterate_succ_apply']

lemma mapTSum_apply {N : ℕ} (f : Obs N) (u : FiniteState N) {a : ℕ→(Obs N →L[ℝ] Obs N)}
    (H : Summable a) : (∑' k,a k) f u = ∑' k,a k f u := by
  let E : (Obs N →L[ℝ] Obs N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj u).comp (ContinuousLinearMap.apply ℝ (Obs N) f)
  exact E.map_tsum H

lemma finiteFrontSemigroup_taylor (N : ℕ) (q t : ℝ) (f : State→ℝ) (x : State) :
    finiteFrontSemigroup N q t (f ∘ extendState N) (restrictState N x) = finiteFrontTaylor N q t f x := by
  unfold finiteFrontSemigroup finiteFrontTaylor
  rw [show NormedSpace.exp ℝ (t • frontGenMap N q) =
    ∑' k : ℕ,(k.factorial:ℝ)⁻¹ • (t • frontGenMap N q)^k from
      congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=Obs N →L[ℝ] Obs N)) _]
  rw [mapTSum_apply _ _ (NormedSpace.expSeries_summable' (𝕂:=ℝ) (t • frontGenMap N q))]
  apply tsum_congr
  intro k
  have HP (k : ℕ) (g : Obs N) :
      ((t • frontGenMap N q)^k) g = t^k • ((frontGenMap N q)^k) g := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [pow_succ',pow_succ' (frontGenMap N q),pow_succ' t,
        ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply, IH,
        ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  simp only [ContinuousLinearMap.smul_apply,HP,Pi.smul_apply,smul_eq_mul,finiteFrontTerm]
  rw [clm_pow_application]
  have H : (frontGenMap N q : Obs N→Obs N)=matrixGenerator N q := by
    funext f u
    exact frontGenMap_apply N q f u
  rw [H]
  ring

end FA1FFront
