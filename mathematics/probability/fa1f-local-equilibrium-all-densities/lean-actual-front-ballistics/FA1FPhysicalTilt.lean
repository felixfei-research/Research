import FA1FUniformFrontDrift
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

/-- Integer displacement of the same physical front action used in the exact
finite uniformization. A forbidden pop has displacement zero. -/
def actionDisplacement {N : ℕ} (a : FrontAction N) (u : FiniteState N) : ℤ :=
  match a with
  | (some _,_) => 0
  | (none,true) => 1
  | (none,false) => if extendState N u 0 then -1 else 0

def actionTiltStep (N : ℕ) (q lam : ℝ) (f : Obs N) (u : FiniteState N) : ℝ :=
  ∑ a : FrontAction N, actionLaw N q a *
    Real.exp (lam * (actionDisplacement a u : ℝ)) * f (applyAction a u)

def tiltStepLinear (N : ℕ) (q lam : ℝ) : Obs N →ₗ[ℝ] Obs N where
  toFun := actionTiltStep N q lam
  map_add' f g := by
    funext u
    simp only [actionTiltStep,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext u
    simp only [actionTiltStep,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

lemma actionDisplacement_abs {N : ℕ} (a : FrontAction N) (u : FiniteState N) :
    |(actionDisplacement a u : ℝ)|≤1 := by
  rcases a with ⟨none|i,b⟩ <;> cases b <;> simp [actionDisplacement]
  split <;> norm_num

lemma tiltStepLinear_norm (N : ℕ) (q lam : ℝ) (f : Obs N) :
    ‖tiltStepLinear N q lam f‖≤(∑ a,|actionLaw N q a|)*Real.exp |lam| * ‖f‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro u
  change |∑ a : FrontAction N,actionLaw N q a*Real.exp (lam*(actionDisplacement a u:ℝ))* f (applyAction a u)|≤_
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have H : Real.exp (lam*(actionDisplacement a u:ℝ))≤Real.exp |lam| := by
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (actionDisplacement_abs a u))
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left H (abs_nonneg _))
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f (applyAction a u)) (abs_nonneg _) (by positivity)

def tiltStepMap (N : ℕ) (q lam : ℝ) : Obs N →L[ℝ] Obs N :=
  (tiltStepLinear N q lam).mkContinuous ((∑ a,|actionLaw N q a|)*Real.exp |lam|)
    (tiltStepLinear_norm N q lam)

def finiteTiltGen (N : ℕ) (q lam : ℝ) : Obs N →L[ℝ] Obs N :=
  (N+1:ℝ) • (tiltStepMap N q lam - 1)

def finiteTiltSemigroup (N : ℕ) (q lam t : ℝ) : Obs N →L[ℝ] Obs N :=
  NormedSpace.exp ℝ (t • finiteTiltGen N q lam)

lemma finiteTiltSemigroup_add (N : ℕ) (q lam s t : ℝ) :
    finiteTiltSemigroup N q lam (s+t) =
    finiteTiltSemigroup N q lam s * finiteTiltSemigroup N q lam t := by
  unfold finiteTiltSemigroup
  rw [add_smul,NormedSpace.exp_add_of_commute]
  exact ((Commute.refl (finiteTiltGen N q lam)).smul_left s).smul_right t

lemma tiltStepMap_zero (N : ℕ) (q : ℝ) : tiltStepMap N q 0 = stepMap N q := by
  ext f u
  change actionTiltStep N q 0 f u=frontStep N q f u
  simp [actionTiltStep,frontStep]

lemma finiteTiltSemigroup_zero_tilt (N : ℕ) (q t : ℝ) :
    finiteTiltSemigroup N q 0 t=finiteFrontSemigroup N q t := by
  simp [finiteTiltSemigroup,finiteFrontSemigroup,finiteTiltGen,frontGenMap,tiltStepMap_zero]

lemma finiteTilt_uniformized (N : ℕ) (q lam t : ℝ) :
    finiteTiltSemigroup N q lam t =
      Real.exp (-(t*(N+1))) • NormedSpace.exp ℝ ((t*(N+1)) • tiltStepMap N q lam) := by
  unfold finiteTiltSemigroup finiteTiltGen
  let c : ℝ := t*(N+1)
  let P := tiltStepMap N q lam
  let A : Obs N →L[ℝ] Obs N := c • P
  let B : Obs N →L[ℝ] Obs N := algebraMap ℝ (Obs N →L[ℝ] Obs N) (-c)
  have HB : B=-(c • (1 : Obs N →L[ℝ] Obs N)) := by
    rw [show B = algebraMap ℝ (Obs N →L[ℝ] Obs N) (-c) from rfl,
      Algebra.algebraMap_eq_smul_one,neg_smul]
  have H : t • ((N+1:ℝ) • (tiltStepMap N q lam - 1))=B+A := by
    rw [HB,smul_smul,smul_sub]
    change c • P - c • (1 : Obs N →L[ℝ] Obs N) = -(c • 1)+c • P
    abel
  rw [H,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left (-c) A)]
  rw [← NormedSpace.algebraMap_exp_comm,← Real.exp_eq_exp_ℝ,Algebra.smul_def]

def markedTrace {N : ℕ} (u : FiniteState N) : {k : ℕ} → (Fin k → FrontAction N) → FiniteState N × ℤ
  | 0, _ => (u,0)
  | k+1, a =>
      let r := markedTrace (applyAction (a 0) u) (Fin.tail a)
      (r.1, actionDisplacement (a 0) u+r.2)

def traceProb {N k : ℕ} (q : ℝ) (a : Fin k → FrontAction N) : ℝ :=
  ∏ i : Fin k, actionLaw N q (a i)

def traceFrontConsEquiv (N k : ℕ) :
    FrontAction N × (Fin k → FrontAction N) ≃ (Fin (k+1) → FrontAction N) :=
  Fin.consEquiv (fun _ => FrontAction N)

lemma tiltStep_pow_markedTrace {N : ℕ} (q lam : ℝ) (k : ℕ) (f : Obs N) (u : FiniteState N) :
    ((tiltStepMap N q lam)^k) f u =
      ∑ a : Fin k→FrontAction N, traceProb q a *
        Real.exp (lam * ((markedTrace u a).2:ℝ)) * f (markedTrace u a).1 := by
  induction k generalizing u with
  | zero =>
    have HS (a : Fin 0→FrontAction N) : traceProb q a=1 := by simp [traceProb]
    simp only [pow_zero,ContinuousLinearMap.one_apply,markedTrace,Int.cast_zero,mul_zero,Real.exp_zero,
      HS,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_pi,Finset.prod_empty,nsmul_eq_mul,one_mul]
    simp
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    change actionTiltStep N q lam _ u=_
    unfold actionTiltStep
    simp_rw [ih]
    have E (d : FrontAction N) (a : Fin k→FrontAction N) :
        traceProb q (Fin.cons d a) = actionLaw N q d * traceProb q a := by
      unfold traceProb
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    rw [← (Fintype.sum_equiv (traceFrontConsEquiv N k)
      (fun p => traceProb q (Fin.cons p.1 p.2) *
        Real.exp (lam *((markedTrace u (Fin.cons p.1 p.2)).2:ℝ)) *
        f (markedTrace u (Fin.cons p.1 p.2)).1) _ (fun _=>rfl))]
    rw [Fintype.sum_prod_type (fun p : FrontAction N × (Fin k→FrontAction N) =>
      traceProb q (Fin.cons p.1 p.2)*Real.exp (lam*((markedTrace u (Fin.cons p.1 p.2)).2:ℝ))*
        f (markedTrace u (Fin.cons p.1 p.2)).1)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [E]
    simp only [markedTrace, Fin.cons_zero,Fin.tail_cons,Int.cast_add,mul_add,Real.exp_add]
    ring

/-- This is the actual Poissonized marked path, not an abstract exponential
moment premise. The displacement is the sum of the executed shifts. -/
theorem finiteTilt_actual_poisson_paths {N : ℕ} (q lam t : ℝ) (f : Obs N) (u : FiniteState N) :
    finiteTiltSemigroup N q lam t f u = Real.exp (-(t*(N+1))) *
      ∑' k : ℕ, (t*(N+1))^k/(k.factorial:ℝ) *
      (∑ a : Fin k→FrontAction N, traceProb q a *
        Real.exp (lam * ((markedTrace u a).2:ℝ)) * f (markedTrace u a).1) := by
  let c : ℝ := t*(N+1)
  let P := tiltStepMap N q lam
  rw [finiteTilt_uniformized]
  change Real.exp (-c)*NormedSpace.exp ℝ (c • P) f u=_
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=Obs N→L[ℝ] Obs N)),
    mapTSum_apply _ _ (NormedSpace.expSeries_summable' (𝕂:=ℝ) (c • P))]
  congr 1
  apply tsum_congr
  intro k
  have HP (k : ℕ) (g : Obs N) : ((c • P)^k) g = c^k • (P^k) g := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [pow_succ',pow_succ' P,pow_succ' c,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        IH,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  simp only [ContinuousLinearMap.smul_apply,HP,Pi.smul_apply,smul_eq_mul]
  change (k.factorial:ℝ)⁻¹ * (c^k * (P^k) f u) = _
  rw [tiltStep_pow_markedTrace]
  unfold c
  ring

#print axioms finiteTilt_actual_poisson_paths
end FA1FFront
