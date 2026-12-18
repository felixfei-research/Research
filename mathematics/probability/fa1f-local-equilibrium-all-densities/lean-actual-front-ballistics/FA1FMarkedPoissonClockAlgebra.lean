import FA1FInteriorAttemptClock
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

/-- With a displacement coordinate included, even a prefix with only N
bits has a countably infinite discrete state space. Bounded tests let
us take the genuine bounded-generator exponential on that space. -/
abbrev FiniteMarkedObs (N : ℕ) := BoundedContinuousFunction (FiniteState N × ℤ) ℝ

instance finiteMarkedObs_nontrivial (N : ℕ) : Nontrivial (FiniteMarkedObs N) :=
  ⟨⟨0,1,fun h=>zero_ne_one (congrArg (fun f : FiniteMarkedObs N=> f ((fun _=>false),0)) h)⟩⟩

def finiteMarkedAction {N : ℕ} (a : FrontAction N) (x : FiniteState N × ℤ) :
    FiniteState N × ℤ := (applyAction a x.1, x.2 + actionDisplacement a x.1)

def finiteInteriorMarkedAction {N : ℕ} (a : FrontAction N) (x : FiniteState N × ℤ) :
    FiniteState N × ℤ := (interiorAction a x.1,x.2)

def markedPullbackLinear (N : ℕ) (T : FiniteState N × ℤ → FiniteState N × ℤ) :
    FiniteMarkedObs N →ₗ[ℝ] FiniteMarkedObs N where
  toFun f := f.compContinuous ⟨T,continuous_of_discreteTopology⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

def markedPullback (N : ℕ) (T : FiniteState N × ℤ → FiniteState N × ℤ) :
    FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N :=
  (markedPullbackLinear N T).mkContinuous 1 (fun f => by
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    exact fun x=>f.norm_coe_le_norm (T x))

def allMarkStep (N : ℕ) (q : ℝ) : FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N :=
  ∑ a : FrontAction N, actionLaw N q a • markedPullback N (finiteMarkedAction a)

def localMarkStep (N : ℕ) (q : ℝ) : FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N :=
  ∑ a : FrontAction N, actionLaw N q a • markedPullback N (finiteInteriorMarkedAction a)

def boundaryMarkStep (N : ℕ) (q : ℝ) : FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N :=
  q • markedPullback N (finiteMarkedAction (none,true)) +
  (1-q) • markedPullback N (finiteMarkedAction (none,false))

def localMarkedGen (N : ℕ) (q : ℝ) : FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N :=
  (N+1:ℝ) • (localMarkStep N q - 1)

def fullMarkedGen (N : ℕ) (q : ℝ) : FiniteMarkedObs N →L[ℝ] FiniteMarkedObs N :=
  (N+1:ℝ) • (allMarkStep N q - 1)

/-- Exact independent clocks split: the "none" option in the interior
uniformization is idle, while the real full process uses this same
unit-rate option for the physical boundary displacement. -/
theorem marked_gen_clock_split (N : ℕ) (q : ℝ) :
    fullMarkedGen N q = localMarkedGen N q + boundaryMarkStep N q - 1 := by
  ext f x
  have E (i : Fin N) (b : Bool) : finiteMarkedAction (some i,b) x =
      finiteInteriorMarkedAction (some i,b) x := by
    simp [finiteMarkedAction, finiteInteriorMarkedAction, actionDisplacement,interiorAction]
  have I (b : Bool) : finiteInteriorMarkedAction (none,b) x=x := by
    cases x; rfl
  simp only [fullMarkedGen,localMarkedGen,boundaryMarkStep,allMarkStep,localMarkStep,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply,BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
  change (↑N+1) * ((∑ a : FrontAction N, actionLaw N q a * f (finiteMarkedAction a x))-f x) =
    (↑N+1) * ((∑ a : FrontAction N, actionLaw N q a * f (finiteInteriorMarkedAction a x))-f x) +
    (q*f (finiteMarkedAction (none,true) x)+(1-q)*f (finiteMarkedAction (none,false) x))-f x
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_option]
  simp only [E,I,Fintype.sum_bool,actionLaw,proposalWeight,if_true,Bool.false_eq_true,if_false]
  have H : (N+1:ℝ) ≠ 0 := by positivity
  field_simp
  ring

#print axioms marked_gen_clock_split
end FA1FFront
