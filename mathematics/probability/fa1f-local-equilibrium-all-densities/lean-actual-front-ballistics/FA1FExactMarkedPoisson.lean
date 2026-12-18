import FA1FMarkedPoissonExp
import FA1FFiniteChernoff
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

lemma allMarkStep_apply (N : ℕ) (q : ℝ) (f : FiniteMarkedObs N) (x : FiniteState N × ℤ) :
    allMarkStep N q f x=∑ a : FrontAction N, actionLaw N q a * f (finiteMarkedAction a x) := by
  simp only [allMarkStep,ContinuousLinearMap.sum_apply,BoundedContinuousFunction.sum_apply,
    ContinuousLinearMap.smul_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,markedPullback_apply]

lemma allMarkStep_pow_markedTrace {N : ℕ} (q : ℝ) (k : ℕ) (f : FiniteMarkedObs N)
    (u : FiniteState N) (z : ℤ) :
    ((allMarkStep N q)^k) f (u,z) =
      ∑ a : Fin k→FrontAction N, traceProb q a *
        f ((markedTrace u a).1,z+(markedTrace u a).2) := by
  induction k generalizing u z with
  | zero =>
    have HS (a : Fin 0→FrontAction N) : traceProb q a=1 := by simp [traceProb]
    simp only [pow_zero,ContinuousLinearMap.one_apply,markedTrace,add_zero,
      HS,Finset.sum_const,Finset.card_univ,Fintype.card_pi,nsmul_eq_mul,one_mul]
    simp
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,allMarkStep_apply]
    simp_rw [finiteMarkedAction,ih]
    have E (d : FrontAction N) (a : Fin k→FrontAction N) :
        traceProb q (Fin.cons d a) = actionLaw N q d * traceProb q a := by
      unfold traceProb
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    rw [← (Fintype.sum_equiv (traceFrontConsEquiv N k)
      (fun p => traceProb q (Fin.cons p.1 p.2) *
        f ((markedTrace u (Fin.cons p.1 p.2)).1,z+(markedTrace u (Fin.cons p.1 p.2)).2)) _ (fun _=>rfl))]
    rw [Fintype.sum_prod_type (fun p : FrontAction N × (Fin k→FrontAction N) =>
      traceProb q (Fin.cons p.1 p.2) * f ((markedTrace u (Fin.cons p.1 p.2)).1,
        z+(markedTrace u (Fin.cons p.1 p.2)).2))]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [E]
    simp only [markedTrace,Fin.cons_zero,Fin.tail_cons,add_assoc,mul_assoc]

theorem fullMarkedExp_poisson_words {N : ℕ} (q t : ℝ) (f : FiniteMarkedObs N)
    (u : FiniteState N) (z : ℤ) :
    NormedSpace.exp ℝ (t • fullMarkedGen N q) f (u,z) = Real.exp (-(t*(N+1))) *
      ∑' k : ℕ, (t*(N+1))^k/(k.factorial:ℝ) *
      (∑ a : Fin k→FrontAction N, traceProb q a * f ((markedTrace u a).1,z+(markedTrace u a).2)) := by
  let c := t*(N+1:ℝ)
  let P := allMarkStep N q
  let ev : (FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ (u,z)).comp (ContinuousLinearMap.apply ℝ (FiniteMarkedObs N) f)
  unfold fullMarkedGen
  rw [smul_smul,clock_exponential_uniformized]
  change Real.exp (-c)*ev (NormedSpace.exp ℝ (c • P))=_
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N)),
    ev.map_tsum (NormedSpace.expSeries_summable' (𝕂:=ℝ) (c • P))]
  congr 1
  apply tsum_congr
  intro k
  have HP (k : ℕ) (g : FiniteMarkedObs N) : ((c • P)^k) g = c^k • (P^k) g := by
    induction k with
    | zero => simp
    | succ k IH =>
      rw [pow_succ',pow_succ' P,pow_succ' c,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        IH,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  change (k.factorial:ℝ)⁻¹ * (((c • P)^k) f (u,z))=_
  rw [HP,BoundedContinuousFunction.smul_apply,smul_eq_mul,allMarkStep_pow_markedTrace]
  unfold c
  ring

/-- The exact same indicator of ΔX≤x used in the finite Poisson tail proof. -/
def finiteMarkedLowerTest (N : ℕ) (x : ℝ) : FiniteMarkedObs N where
  toContinuousMap := ⟨fun u=>if (u.2:ℝ)≤x then 1 else 0,continuous_of_discreteTopology⟩
  map_bounded' := ⟨2,fun u v=>by simp only [Real.dist_eq]; split <;> split <;> norm_num⟩

theorem fullMarkedExp_lower_event (N : ℕ) (q t x : ℝ) (u : FiniteState N) :
    NormedSpace.exp ℝ (t • fullMarkedGen N q) (finiteMarkedLowerTest N x) (u,0) =
      finitePhysicalFrontLowerTail N q t x u := by
  rw [fullMarkedExp_poisson_words]
  simp only [zero_add]
  rfl

#print axioms fullMarkedExp_lower_event
end FA1FFront
