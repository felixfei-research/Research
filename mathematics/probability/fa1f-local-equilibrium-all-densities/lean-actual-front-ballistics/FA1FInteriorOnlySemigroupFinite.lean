import FA1FInteriorOnlyUniformization
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

def interiorStepLinear (N : ℕ) (q : ℝ) : Obs N →ₗ[ℝ] Obs N where
  toFun := interiorStep N q
  map_add' f g := by
    funext u
    simp only [interiorStep,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' t f := by
    funext u
    simp only [interiorStep,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

lemma interiorStepLinear_norm (N : ℕ) (q : ℝ) (f : Obs N) :
    ‖interiorStepLinear N q f‖≤(∑ a,|actionLaw N q a|)*‖f‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro u
  change |∑ a : FrontAction N,actionLaw N q a*f (interiorAction a u)|≤_
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm f (interiorAction a u)

def interiorStepMap (N : ℕ) (q : ℝ) : Obs N →L[ℝ] Obs N :=
  (interiorStepLinear N q).mkContinuous (∑ a,|actionLaw N q a|) (interiorStepLinear_norm N q)

def interiorGenMap (N : ℕ) (q : ℝ) : Obs N →L[ℝ] Obs N :=
  (N+1:ℝ) • (interiorStepMap N q - 1)

lemma interiorGenMap_apply (N : ℕ) (q : ℝ) (f : Obs N) (u : FiniteState N) :
    interiorGenMap N q f u=interiorMatrixGenerator N q f u :=
  (interiorMatrixGenerator_uniformize N q f u).symm

def finiteInteriorSemigroup (N : ℕ) (q t : ℝ) : Obs N →L[ℝ] Obs N :=
  NormedSpace.exp ℝ (t • interiorGenMap N q)

lemma finiteInteriorSemigroup_add (N : ℕ) (q s t : ℝ) :
    finiteInteriorSemigroup N q (s+t) = finiteInteriorSemigroup N q s * finiteInteriorSemigroup N q t := by
  unfold finiteInteriorSemigroup
  rw [add_smul,NormedSpace.exp_add_of_commute]
  exact ((Commute.refl (interiorGenMap N q)).smul_left s).smul_right t

lemma finiteInteriorSemigroup_taylor (N : ℕ) (q t : ℝ) (f : State→ℝ) (x : State) :
    finiteInteriorSemigroup N q t (f ∘ extendState N) (restrictState N x) = finiteInteriorTaylor N q t f x := by
  unfold finiteInteriorSemigroup finiteInteriorTaylor
  rw [show NormedSpace.exp ℝ (t • interiorGenMap N q) =
    ∑' k : ℕ,(k.factorial:ℝ)⁻¹ • (t • interiorGenMap N q)^k from
      congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=Obs N →L[ℝ] Obs N)) _]
  rw [mapTSum_apply _ _ (NormedSpace.expSeries_summable' (𝕂:=ℝ) (t • interiorGenMap N q))]
  apply tsum_congr
  intro k
  have HP (k : ℕ) (g : Obs N) :
      ((t • interiorGenMap N q)^k) g = t^k • ((interiorGenMap N q)^k) g := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [pow_succ',pow_succ' (interiorGenMap N q),pow_succ' t,
        ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply, IH,
        ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  simp only [ContinuousLinearMap.smul_apply,HP,Pi.smul_apply,smul_eq_mul,finiteInteriorTerm]
  rw [clm_pow_application]
  have H : (interiorGenMap N q : Obs N→Obs N)=interiorMatrixGenerator N q := by
    funext f u
    exact interiorGenMap_apply N q f u
  rw [H]
  ring

end FA1FFront
