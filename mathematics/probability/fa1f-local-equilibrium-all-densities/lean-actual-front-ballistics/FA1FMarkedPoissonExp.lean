import FA1FMarkedDuhamelSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Filter
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

instance markedEndTopologicalRing (N : ℕ) : IsTopologicalRing (End (FiniteMarkedObs N)) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _ inferInstance
instance markedEndNormSMul (N : ℕ) : NormSMulClass ℝ (End (FiniteMarkedObs N)) :=
  @NormedSpace.toNormSMulClass ℝ (End (FiniteMarkedObs N)) _ _ inferInstance

lemma markedPullback_apply (N : ℕ) (T : FiniteState N × ℤ → FiniteState N × ℤ)
    (f : FiniteMarkedObs N) (x : FiniteState N × ℤ) :
    markedPullback N T f x=f (T x) := rfl

lemma markedPullback_norm_le (N : ℕ) (T : FiniteState N × ℤ → FiniteState N × ℤ) :
    ‖markedPullback N T‖≤1 := by
  apply (markedPullback N T).opNorm_le_bound (by norm_num)
  intro f
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (fun x=>f.norm_coe_le_norm (T x))

lemma boundaryMarkStep_norm (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖boundaryMarkStep N q‖≤1 := by
  unfold boundaryMarkStep
  refine (norm_add_le (q • markedPullback N (finiteMarkedAction (none,true)))
    ((1-q) • markedPullback N (finiteMarkedAction (none,false)))).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq,
    abs_of_nonneg (sub_nonneg.mpr hQ)]
  have E := add_le_add
    (mul_le_mul_of_nonneg_left (markedPullback_norm_le N (finiteMarkedAction (none,true))) hq)
    (mul_le_mul_of_nonneg_left (markedPullback_norm_le N (finiteMarkedAction (none,false))) (sub_nonneg.mpr hQ))
  exact E.trans_eq (by ring)

lemma localMarkStep_norm (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    ‖localMarkStep N q‖≤1 := by
  unfold localMarkStep
  refine (norm_sum_le (Finset.univ : Finset (FrontAction N))
    (fun a=>actionLaw N q a • markedPullback N (finiteInteriorMarkedAction a))).trans ?_
  have H (a : FrontAction N) :
      ‖actionLaw N q a • markedPullback N (finiteInteriorMarkedAction a)‖≤actionLaw N q a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (actionLaw_nonneg N hq hQ a)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (markedPullback_norm_le N (finiteInteriorMarkedAction a)) (actionLaw_nonneg N hq hQ a)
  exact (Finset.sum_le_sum (fun a _=>H a)).trans_eq (actionLaw_sum N q)

lemma clock_exponential_uniformized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : E →L[ℝ] E) (c : ℝ) :
    NormedSpace.exp ℝ (c • (P - 1)) = Real.exp (-c) • NormedSpace.exp ℝ (c • P) := by
  let B := algebraMap ℝ (E →L[ℝ] E) (-c)
  have HB : B=-(c • (1 : E →L[ℝ] E)) := by
    rw [show B = algebraMap ℝ (E →L[ℝ] E) (-c) from rfl, Algebra.algebraMap_eq_smul_one,neg_smul]
  have H : c • (P-1)= B + c • P := by rw [HB,smul_sub]; abel
  rw [H,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left (-c) (c • P))]
  rw [← NormedSpace.algebraMap_exp_comm,← Real.exp_eq_exp_ℝ]
  exact (Algebra.smul_def ..).symm

lemma localMarkedGen_contract (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) :
    ‖NormedSpace.exp ℝ (t • localMarkedGen N q)‖≤1 := by
  let c := t*(N+1:ℝ)
  have hc : 0≤c := by positivity
  change ‖NormedSpace.exp ℝ (t • ((N+1:ℝ) • (localMarkStep N q-1)))‖≤_
  rw [smul_smul,clock_exponential_uniformized,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  have H := genericClockExpNorm (c • localMarkStep N q)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at H
  have HC : c * ‖localMarkStep N q‖ ≤ c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (localMarkStep_norm N hq hQ) hc
  change Real.exp (-c)*‖NormedSpace.exp ℝ (c • localMarkStep N q)‖≤1
  exact (mul_le_mul_of_nonneg_left (H.trans (Real.exp_le_exp.mpr HC)) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

/-- A state-local refresh stage leaves the integer displacement untouched. -/
def atDisplacement (N : ℕ) (j : ℤ) : FiniteMarkedObs N →L[ℝ] Obs N :=
  ContinuousLinearMap.pi (fun u : FiniteState N=>BoundedContinuousFunction.evalCLM ℝ (u,j))

lemma atDisplacement_apply (N : ℕ) (j : ℤ) (f : FiniteMarkedObs N) (u : FiniteState N) :
    atDisplacement N j f u = f (u,j) := rfl

theorem localMarkStep_atDisplacement (N : ℕ) (q : ℝ) (j : ℤ) (f : FiniteMarkedObs N) :
    atDisplacement N j (localMarkStep N q f) = interiorStepMap N q (atDisplacement N j f) := by
  ext u
  simp only [atDisplacement_apply,localMarkStep,ContinuousLinearMap.sum_apply,
    BoundedContinuousFunction.sum_apply,ContinuousLinearMap.smul_apply,BoundedContinuousFunction.smul_apply,
    smul_eq_mul]
  rfl

lemma localMarkedGen_atDisplacement (N : ℕ) (q : ℝ) (j : ℤ) (f : FiniteMarkedObs N) :
    atDisplacement N j (localMarkedGen N q f) = interiorGenMap N q (atDisplacement N j f) := by
  unfold localMarkedGen interiorGenMap
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    map_smul,map_sub,localMarkStep_atDisplacement,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]

theorem localMarkedExp_atDisplacement (N : ℕ) (q t : ℝ) (j : ℤ) (f : FiniteMarkedObs N) :
    atDisplacement N j (NormedSpace.exp ℝ (t • localMarkedGen N q) f) =
    finiteInteriorSemigroup N q t (atDisplacement N j f) := by
  let A := t • localMarkedGen N q
  let B := t • interiorGenMap N q
  have H (g : FiniteMarkedObs N) : atDisplacement N j (A g) = B (atDisplacement N j g) := by
    simp only [A,B,ContinuousLinearMap.smul_apply,map_smul,localMarkedGen_atDisplacement]
  have HP (k : ℕ) : atDisplacement N j ((A^k) f)=(B^k) (atDisplacement N j f) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,H,ih]
  change (atDisplacement N j).comp (ContinuousLinearMap.apply ℝ (FiniteMarkedObs N) f)
    (NormedSpace.exp ℝ A) =
    ContinuousLinearMap.apply ℝ (Obs N) (atDisplacement N j f) (NormedSpace.exp ℝ B)
  simp only [NormedSpace.exp_eq_tsum (𝕂:=ℝ)]
  rw [ContinuousLinearMap.map_tsum _ (NormedSpace.expSeries_summable' (𝕂:=ℝ) A),
    ContinuousLinearMap.map_tsum _ (NormedSpace.expSeries_summable' (𝕂:=ℝ) B)]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,map_smul,
    HP]

#print axioms localMarkedExp_atDisplacement
end FA1FFront
