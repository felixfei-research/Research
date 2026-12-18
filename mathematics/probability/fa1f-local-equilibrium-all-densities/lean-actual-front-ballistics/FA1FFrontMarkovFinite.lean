import FA1FFrontSemigroupFinite
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

lemma stepMap_apply (N : ℕ) (q : ℝ) (f : Obs N) (u : FiniteState N) :
    stepMap N q f u=frontStep N q f u := rfl

lemma finiteFrontSemigroup_uniformized (N : ℕ) (q t : ℝ) :
    finiteFrontSemigroup N q t =
      Real.exp (-(t*(N+1))) • NormedSpace.exp ℝ ((t*(N+1)) • stepMap N q) := by
  unfold finiteFrontSemigroup frontGenMap
  let c : ℝ := t*(N+1)
  let P := stepMap N q
  let A : Obs N →L[ℝ] Obs N := c • P
  let B : Obs N →L[ℝ] Obs N := algebraMap ℝ (Obs N →L[ℝ] Obs N) (-c)
  have HB : B=-(c • (1 : Obs N →L[ℝ] Obs N)) := by
    rw [show B = algebraMap ℝ (Obs N →L[ℝ] Obs N) (-c) from rfl,
      Algebra.algebraMap_eq_smul_one,neg_smul]
  have H : t • ((N+1:ℝ) • (stepMap N q - 1))=B+A := by
    rw [HB,smul_smul,smul_sub]
    change c • P - c • (1 : Obs N →L[ℝ] Obs N) = -(c • 1)+c • P
    abel
  rw [H,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left (-c) A)]
  rw [← NormedSpace.algebraMap_exp_comm,← Real.exp_eq_exp_ℝ,Algebra.smul_def]

lemma scaled_step_pow_positive (N : ℕ) {q c : ℝ} (hq : 0≤q) (hQ : q≤1) (hc : 0≤c)
    (f : Obs N) (hf : ∀ u,0≤f u) (k : ℕ) (u : FiniteState N) :
    0≤((c • stepMap N q)^k) f u := by
  induction k generalizing u with
  | zero => simpa using hf u
  | succ k IH =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      stepMap_apply]
    exact mul_nonneg hc (frontStep_nonneg N hq hQ _ IH _)

lemma scaled_step_pow_one (N : ℕ) (q c : ℝ) (k : ℕ) (u : FiniteState N) :
    ((c • stepMap N q)^k) (fun _=>1) u=c^k := by
  induction k generalizing u with
  | zero => simp
  | succ k IH =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      stepMap_apply,show ((c • stepMap N q)^k) (fun _=>1)=(fun _=>c^k) from funext IH]
    unfold frontStep
    rw [← Finset.sum_mul,actionLaw_sum,one_mul,pow_succ']

theorem finiteFrontSemigroup_positive (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : Obs N) (hf : ∀ u,0≤f u) (u : FiniteState N) :
    0≤finiteFrontSemigroup N q t f u := by
  let c : ℝ := t*(N+1)
  let P := stepMap N q
  have hc : 0≤c := by unfold c; positivity
  rw [finiteFrontSemigroup_uniformized]
  simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  apply mul_nonneg (Real.exp_nonneg _)
  change 0≤NormedSpace.exp ℝ (c • P) f u
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=Obs N→L[ℝ] Obs N)),
    mapTSum_apply _ _ (NormedSpace.expSeries_summable' (𝕂:=ℝ) (c • P))]
  apply tsum_nonneg
  intro k
  simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (by positivity) (scaled_step_pow_positive N hq hQ hc f hf k u)

theorem finiteFrontSemigroup_one (N : ℕ) (q t : ℝ) (u : FiniteState N) :
    finiteFrontSemigroup N q t (fun _=>1) u=1 := by
  let c : ℝ := t*(N+1)
  let P := stepMap N q
  rw [finiteFrontSemigroup_uniformized]
  simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  change Real.exp (-c)*NormedSpace.exp ℝ (c • P) (fun _=>1) u=1
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=Obs N→L[ℝ] Obs N)),
    mapTSum_apply _ _ (NormedSpace.expSeries_summable' (𝕂:=ℝ) (c • P))]
  simp only [ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,P,scaled_step_pow_one,
    ← div_eq_inv_mul]
  rw [← congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) c,← Real.exp_eq_exp_ℝ,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero]

end FA1FFront
