import FA1FFrontEntropyStationarity
import FA1FFrontEntropy
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

def endChart (m : ℕ) : FiniteState m × Bool ≃ FiniteState (m+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))

lemma endChart_apply (m : ℕ) (u : FiniteState m) (s : Bool) :
    endChart m (u,s)=Fin.snoc u s := rfl

lemma prefixReference_snoc {m : ℕ} (q : ℝ) (u : FiniteState m) (s : Bool) :
    prefixReference q (Fin.snoc u s)=prefixReference q u * proposalWeight q s := by
  unfold prefixReference
  rw [Fin.prod_univ_castSucc]
  simp

lemma prefixReference_cons_true {m : ℕ} (q : ℝ) (u : FiniteState m) :
    prefixReference q (Fin.cons true u)=q * prefixReference q u := by
  unfold prefixReference
  rw [Fin.prod_univ_succ]
  simp [proposalWeight]

lemma prefixLaw_sum_snoc {m : ℕ} (ρ : Measure State) [IsProbabilityMeasure ρ]
    (u : FiniteState m) :
    (∑ s : Bool, prefixLaw ρ (Fin.snoc u s))=prefixLaw ρ u := by
  classical
  have he (x : State) : restrictState (m+1) x = Fin.snoc (restrictState m x) (x m) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [restrictState]
    · simp [restrictState]
  have E : prefixAtom u = prefixAtom (Fin.snoc u false) ∪ prefixAtom (Fin.snoc u true) := by
    ext x
    change restrictState m x=u ↔
      restrictState (m+1) x=Fin.snoc u false ∨ restrictState (m+1) x=Fin.snoc u true
    constructor
    · intro hx
      rw [he,hx]
      cases x m <;> simp
    · rintro (hx|hx)
      all_goals
        funext i
        have H := congrFun hx i.castSucc
        simpa [restrictState] using H
  have D : Disjoint (prefixAtom (Fin.snoc u false)) (prefixAtom (Fin.snoc u true)) := by
    rw [Set.disjoint_left]
    intro x h h'
    change restrictState (m+1) x=Fin.snoc u false at h
    change restrictState (m+1) x=Fin.snoc u true at h'
    have H : @Fin.snoc m (fun _ => Bool) u false = @Fin.snoc m (fun _ => Bool) u true := Eq.trans (Eq.symm h) h'
    simpa using congrFun H (Fin.last m)
  simp only [Fintype.sum_bool, prefixLaw, Measure.real_def]
  rw [E, measure_union D (prefixAtom_measurable _), ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), add_comm]

lemma prefixLaw_cons_mass {m : ℕ} (ρ : Measure State) [IsProbabilityMeasure ρ]
    (u : FiniteState m) :
    (∑ s : Bool, prefixLaw ρ (Fin.cons true (Fin.snoc u s)))=prefixLaw ρ (Fin.cons true u) := by
  convert prefixLaw_sum_snoc ρ (Fin.cons true u) using 2 with s
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · rw [Fin.cons_succ,Fin.snoc_castSucc,
        show k.castSucc.succ = k.succ.castSucc from rfl,Fin.snoc_castSucc,Fin.cons_succ]

lemma restrict_push_snoc {m : ℕ} (x : State) :
    restrictState (m+1) (push x)=Fin.cons true (restrictState m x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

lemma restrict_pop_cons {m : ℕ} (x : State) (h : x 0 = true) :
    restrictState (m+2) x=Fin.cons true (restrictState (m+1) (pop x)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [restrictState] using h
  · simp [restrictState,pop,h]

def actualR (m : ℕ) (ρ : Measure State) (u : FiniteState m) (s : Bool) : ℝ :=
  prefixLaw ρ (Fin.snoc u s)

def actualT (m : ℕ) (ρ : Measure State) (u : FiniteState m) (s : Bool) : ℝ :=
  prefixLaw ρ (Fin.cons true (Fin.snoc u s))

lemma actual_shift_log_ratio {m : ℕ} (q : ℝ) (ρ : Measure State) [IsProbabilityMeasure ρ]
    (u : FiniteState m) (s : Bool) :
    Real.log (FA1F.target (actualT m ρ) q (prefixReference q) u) -
      Real.log (FA1F.source (actualR m ρ) (prefixReference q) (proposalWeight q) u s) =
    Real.log (prefixLaw ρ (Fin.cons true u) / prefixReference q (Fin.cons true u)) -
      Real.log (prefixLaw ρ (Fin.snoc u s) / prefixReference q (Fin.snoc u s)) := by
  unfold FA1F.target FA1F.source FA1F.mass actualR actualT
  rw [prefixLaw_cons_mass,prefixReference_cons_true,prefixReference_snoc]

lemma sum_endChart {m : ℕ} (f : FiniteState (m+1) → ℝ) :
    (∑ v, f v) = ∑ u : FiniteState m, ∑ s : Bool, f (Fin.snoc u s) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (endChart m) (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)).symm

lemma sum_headChart {m : ℕ} (f : FiniteState (m+1) → ℝ) :
    (∑ v, f v) = ∑ s : Bool, ∑ u : FiniteState m, f (Fin.cons s u) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Bool))
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm

def finiteLog {m : ℕ} (q : ℝ) (ρ : Measure State) (u : FiniteState m) : ℝ :=
  Real.log (prefixLaw ρ u / prefixReference q u)

lemma actual_push_expectation (m : ℕ) (q : ℝ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    (∫ x, q * (prefixLogLikelihood (m+1) q ρ (push x) -
      prefixLogLikelihood (m+1) q ρ x) ∂ρ) =
    ∑ u : FiniteState m, ∑ s : Bool, FA1F.A q (actualR m ρ) u s *
      (finiteLog q ρ (Fin.cons true u) - finiteLog q ρ (Fin.snoc u s)) := by
  let f : FiniteState (m+1) → ℝ := fun v => q *
    (finiteLog q ρ (Fin.cons true (fun i => v i.castSucc)) - finiteLog q ρ v)
  have E (x : State) : q * (prefixLogLikelihood (m+1) q ρ (push x) -
      prefixLogLikelihood (m+1) q ρ x) = f (restrictState (m+1) x) := by
    unfold prefixLogLikelihood f finiteLog
    rw [restrict_push_snoc]
    rfl
  simp_rw [E]
  rw [prefix_integral_exact, sum_endChart]
  congr 1
  funext u
  congr 1
  funext s
  simp only [f,Fin.snoc_castSucc,FA1F.A,actualR]
  ring

lemma actual_pop_expectation (m : ℕ) (q : ℝ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    (∫ x, (1-q) * (if x 0 then prefixLogLikelihood (m+1) q ρ (pop x) -
      prefixLogLikelihood (m+1) q ρ x else 0) ∂ρ) =
    ∑ u : FiniteState m, ∑ s : Bool, FA1F.D (1-q) (actualT m ρ) u s *
      (finiteLog q ρ (Fin.snoc u s) - finiteLog q ρ (Fin.cons true u)) := by
  let f : FiniteState (m+2) → ℝ := fun v =>
    if v 0 then (1-q) * (finiteLog q ρ (fun i => v i.succ) -
      finiteLog q ρ (fun i => v i.castSucc)) else 0
  have E (x : State) : (1-q) * (if x 0 then
      prefixLogLikelihood (m+1) q ρ (pop x) - prefixLogLikelihood (m+1) q ρ x else 0) =
      f (restrictState (m+2) x) := by
    cases h : x 0 <;> simp [f,restrictState,pop,h,prefixLogLikelihood,finiteLog]
    exact Or.inl rfl
  simp_rw [E]
  rw [prefix_integral_exact, sum_headChart, Fintype.sum_bool]
  simp only [f,Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [sum_endChart]
  congr 1
  funext u
  congr 1
  funext s
  have H : (fun i : Fin (m+1) => (@Fin.cons (m+1) (fun _ => Bool) true (Fin.snoc u s)) i.castSucc) =
      (@Fin.cons m (fun _ => Bool) true u) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [show j.succ.castSucc = j.castSucc.succ from rfl,Fin.cons_succ,Fin.snoc_castSucc,Fin.cons_succ]
  rw [H]
  simp only [FA1F.D,actualT]
  ring

/-- The actual two moving-front jump contributions, averaged in the actual stationary law,
are the paired physical flows in the entropy identity. -/
theorem actual_front_shift_entropy (m : ℕ) {q : ℝ} (hq : 0<q) (hQ : q<1)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) :
    (∫ x, q * (prefixLogLikelihood (m+1) q ρ (push x) -
      prefixLogLikelihood (m+1) q ρ x) ∂ρ) +
    (∫ x, (1-q) * (if x 0 then prefixLogLikelihood (m+1) q ρ (pop x) -
      prefixLogLikelihood (m+1) q ρ x else 0) ∂ρ) =
    FA1F.theta (1-q) * FA1F.v (actualR m ρ) (actualT m ρ) (1-q) q -
    FA1F.J (actualR m ρ) (actualT m ρ) (1-q) q -
    q * FA1F.entropyIncrement (actualR m ρ) (proposalWeight q) +
    (1-q) * FA1F.entropyIncrement (actualT m ρ) (proposalWeight q) -
    FA1F.crossIncrement (actualR m ρ) (actualT m ρ) (1-q) := by
  rw [← FA1F.shift_identity (actualR m ρ) (actualT m ρ) (1-q) q (prefixReference q)
    (proposalWeight q) (fun u s => prefixLaw_pos _ hq hQ ρ hρ _)
    (fun u s => prefixLaw_pos _ hq hQ ρ hρ _) (sub_pos.mpr hQ) hq
    (prefixReference_pos hq hQ) (fun s => by cases s <;> simp [proposalWeight,hq,sub_pos.mpr hQ])]
  rw [actual_push_expectation,actual_pop_expectation]
  unfold FA1F.shiftTotal
  simp_rw [actual_shift_log_ratio]
  rw [← Finset.sum_add_distrib]
  congr 1
  funext u
  rw [← Finset.sum_add_distrib]
  congr 1
  funext s
  unfold finiteLog
  ring

#print axioms actual_front_shift_entropy

lemma actualR_normalized (m : ℕ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    (∑ u, FA1F.mass (actualR m ρ) u)=1 := by
  unfold FA1F.mass actualR
  rw [← sum_endChart]
  simpa using (prefix_integral_exact (fun _ : FiniteState (m+1) => (1:ℝ)) ρ).symm

lemma actualT_mass (m : ℕ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    (∑ u, FA1F.mass (actualT m ρ) u) = ∫ x, (if x 0 then 1 else 0 : ℝ) ∂ρ := by
  let f : FiniteState (m+2) → ℝ := fun x => if x 0 then 1 else 0
  have E (x : State) : (if x 0 then 1 else 0 : ℝ) = f (restrictState (m+2) x) := rfl
  simp_rw [E]
  rw [prefix_integral_exact, sum_headChart, Fintype.sum_bool]
  simp only [f,Fin.cons_zero,Bool.false_eq_true,↓reduceIte,mul_zero,mul_one,Finset.sum_const_zero,add_zero]
  rw [sum_endChart]
  rfl

/-- The coefficient of the logarithmic shift bias is the true stationary drift. -/
theorem actual_shift_drift (m : ℕ) (q : ℝ) (ρ : Measure State) [IsProbabilityMeasure ρ] :
    FA1F.v (actualR m ρ) (actualT m ρ) (1-q) q = ∫ x,frontDrift q x ∂ρ := by
  rw [FA1F.normalized_front_mass _ _ _ _ (actualR_normalized m ρ),actualT_mass]
  have H : Integrable (fun x : State => (if x 0 then 1 else 0 : ℝ)) ρ :=
    (BoundedContinuousFunction.mkOfCompact ⟨_,continuous_of_prefixObservable (m:=1) (by
      intro x y h
      change (if x 0 then (1:ℝ) else 0) = (if y 0 then 1 else 0)
      rw [h 0 Nat.zero_lt_one])⟩).integrable _
  unfold frontDrift
  rw [integral_sub (integrable_const q) (H.const_mul (1-q)),integral_const_mul]
  simp

#print axioms actual_shift_drift
end FA1FFront
