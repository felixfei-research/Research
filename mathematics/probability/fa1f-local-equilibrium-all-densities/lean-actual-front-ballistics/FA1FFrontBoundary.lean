import FA1FFrontShift
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

def localEntropy (m i : ℕ) (q : ℝ) (ρ : Measure State) (x : State) : ℝ :=
  if legal x i then
    q * (prefixLogLikelihood m q ρ (legalRefresh x i true) - prefixLogLikelihood m q ρ x) +
    (1-q) * (prefixLogLikelihood m q ρ (legalRefresh x i false) - prefixLogLikelihood m q ρ x)
  else 0

lemma restrict_refresh_last (m : ℕ) (x : State) (b : Bool) (h : legal x m = true) :
    restrictState (m+1) (legalRefresh x m b)=Fin.snoc (restrictState m x) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [restrictState,legalRefresh,h]
  · have hn : (j : ℕ) ≠ m := j.isLt.ne
    simp [restrictState,legalRefresh,h,hn]

lemma restrict_snoc_actual (m : ℕ) (x : State) :
    restrictState (m+1) x = Fin.snoc (restrictState m x) (x m) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [restrictState]

def canEnd {m : ℕ} (u : FiniteState m) (r : Bool) : Bool :=
  if h : 0<m then u ⟨m-1, by omega⟩ || r else true

lemma canEnd_actual (m : ℕ) (x : State) :
    canEnd (restrictState m x) (x (m+1))=legal x m := by
  cases m with
  | zero => simp [canEnd,legal]
  | succ n => simp [canEnd,legal,restrictState]

def physicalEdgeMass (m : ℕ) (ρ : Measure State) (u : FiniteState m) (s : Bool) : ℝ :=
  ∑ r : Bool, if canEnd u r then prefixLaw ρ (Fin.snoc (Fin.snoc u s) r) else 0

def boundaryLogDelta (m : ℕ) (q : ℝ) (ρ : Measure State) (u : FiniteState m) : ℝ :=
  finiteLog q ρ (Fin.snoc u true) - finiteLog q ρ (Fin.snoc u false)

theorem exact_far_endpoint_entropy (m : ℕ) (q : ℝ) (ρ : Measure State)
    [IsProbabilityMeasure ρ] :
    (∫ x, localEntropy (m+1) m q ρ x ∂ρ) =
    ∑ u : FiniteState m, (q * physicalEdgeMass m ρ u false -
      (1-q)*physicalEdgeMass m ρ u true) * boundaryLogDelta m q ρ u := by
  let f : FiniteState (m+2) → ℝ := fun v =>
    let u : FiniteState m := fun i => v i.castSucc.castSucc
    if canEnd u (v (Fin.last (m+1))) then
      if v (Fin.last m).castSucc then -(1-q) * boundaryLogDelta m q ρ u
      else q * boundaryLogDelta m q ρ u
    else 0
  have E (x : State) : localEntropy (m+1) m q ρ x = f (restrictState (m+2) x) := by
    have HE : (fun i : Fin m => restrictState (m+2) x i.castSucc.castSucc) = restrictState m x := rfl
    unfold f localEntropy
    dsimp only
    rw [HE]
    change _ = (if canEnd (restrictState m x) (x (m+1)) then
      if x m then -(1-q)*boundaryLogDelta m q ρ (restrictState m x)
      else q*boundaryLogDelta m q ρ (restrictState m x) else 0)
    rw [canEnd_actual]
    by_cases H : legal x m = true
    · simp only [H,↓reduceIte,prefixLogLikelihood,restrict_refresh_last m x true H,
        restrict_refresh_last m x false H, restrict_snoc_actual m x]
      cases hz : x m <;> simp [hz,boundaryLogDelta,finiteLog] <;> ring
    · simp [H]
  simp_rw [E]
  rw [prefix_integral_exact, sum_endChart]
  simp only [f,Fin.snoc_last,Fin.snoc_castSucc]
  rw [sum_endChart]
  simp only [Fin.snoc_last,Fin.snoc_castSucc]
  congr 1
  funext u
  simp [physicalEdgeMass,Fintype.sum_bool]
  split <;> split <;> ring

#print axioms exact_far_endpoint_entropy
end FA1FFront
