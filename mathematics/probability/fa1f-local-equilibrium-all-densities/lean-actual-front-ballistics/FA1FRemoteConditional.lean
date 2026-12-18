import FA1FRemoteBlockTail
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace FA1FFront

def leftPrefix {j l : ℕ} (v : FiniteState (j+l)) : FiniteState j :=
  fun i => v (Fin.castAdd l i)

def rightBlock {j l : ℕ} (v : FiniteState (j+l)) : FiniteState l :=
  fun i => v (Fin.natAdd j i)

def appendChart (j l : ℕ) : FiniteState j × FiniteState l ≃ FiniteState (j+l) where
  toFun z := Fin.append z.1 z.2
  invFun v := (leftPrefix v,rightBlock v)
  left_inv z := by
    apply Prod.ext
    · funext i
      exact Fin.append_left _ _ i
    · funext i
      exact Fin.append_right _ _ i
  right_inv v := Fin.append_castAdd_natAdd

lemma sum_appendChart {j l : ℕ} (f : FiniteState (j+l) → ℝ) :
    (∑ v,f v) = ∑ a : FiniteState j, ∑ u : FiniteState l, f (Fin.append a u) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (appendChart j l) (fun p => f (Fin.append p.1 p.2)) f
    (fun _ => rfl)).symm

lemma restrict_append_actual (j l : ℕ) (x : State) :
    restrictState (j+l) x = Fin.append (restrictState j x) (fun k : Fin l => x (j+k.val)) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

lemma remote_append_restrict_left {j l : ℕ} (a : FiniteState j) (u : FiniteState l)
    (x : State) (h : restrictState (j+l) x=Fin.append a u) : restrictState j x=a := by
  funext i
  have HH := congrFun h (Fin.castAdd l i)
  rwa [Fin.append_left] at HH

lemma prefixLaw_sum_append {j l : ℕ} (ρ : Measure State) [IsProbabilityMeasure ρ]
    (a : FiniteState j) : (∑ u : FiniteState l, prefixLaw ρ (Fin.append a u))=prefixLaw ρ a := by
  classical
  have E : prefixAtom a = ⋃ u : FiniteState l, prefixAtom (Fin.append a u) := by
    ext x
    constructor
    · intro hx
      apply Set.mem_iUnion.mpr
      exact ⟨fun k => x (j+k.val), by
        change restrictState (j+l) x = _
        rw [restrict_append_actual j l x]
        exact congrArg (fun v => Fin.append v _) hx⟩
    · intro hx
      obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hx
      exact remote_append_restrict_left a u x hu
  have hdisj : Pairwise (fun u v : FiniteState l =>
      Disjoint (prefixAtom (Fin.append a u)) (prefixAtom (Fin.append a v))) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hu hv
    have E' : Fin.append a u=Fin.append a v := hu.symm.trans hv
    apply huv
    funext i
    have HR := congrFun E' (Fin.natAdd j i)
    rwa [Fin.append_right,Fin.append_right] at HR
  simp only [prefixLaw,Measure.real_def]
  rw [E,measure_iUnion hdisj (fun i=>prefixAtom_measurable _),tsum_fintype,ENNReal.toReal_sum]
  intro i _
  exact measure_ne_top _ _

def remoteConditional {j l : ℕ} (ρ : Measure State) (a : FiniteState j) (u : FiniteState l) : ℝ :=
  prefixLaw ρ (Fin.append a u)/prefixLaw ρ a

lemma remoteConditional_pos {j l : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1) (ρ : Measure State)
    [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) (a : FiniteState j) (u : FiniteState l) :
    0<remoteConditional ρ a u :=
  div_pos (prefixLaw_pos _ hq hQ ρ hρ _) (prefixLaw_pos _ hq hQ ρ hρ _)

theorem remoteConditional_normalized {j l : ℕ} {q : ℝ} (hq : 0<q) (hQ : q<1) (ρ : Measure State)
    [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ) (a : FiniteState j) :
    (∑ u : FiniteState l, remoteConditional ρ a u)=1 := by
  unfold remoteConditional
  simp_rw [div_eq_mul_inv,← Finset.sum_mul]
  rw [prefixLaw_sum_append]
  exact mul_inv_cancel₀ (prefixLaw_pos _ hq hQ ρ hρ _).ne'

#print axioms remoteConditional_normalized
end FA1FFront
