import KlingerIidGrouping

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def childField (ω : Address→Bool) (i : ℕ) : Address→Bool := fun a=>ω (i::a)

def rootChildCoord (D : ℕ) : Option (Fin D) × Address→Address
  | (none,[]) => []
  | (none,a::as) => D::a::as
  | (some i,a) => i.val::a

theorem rootChildCoord_injective (D : ℕ) : Function.Injective (rootChildCoord D) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases i <;> cases j <;> cases a <;> cases b <;> simp_all [rootChildCoord]
  all_goals (try exact Fin.ext ‹_›)
  all_goals (try omega)

theorem root_children_law (D : ℕ) (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw Address p hp).map (fun ω i a=>ω (rootChildCoord D (i,a))) =
      Measure.pi (fun _ : Option (Fin D)=>siteVacancyLaw Address p hp) := by
  rw [grouped_injection_law (rootChildCoord D) (rootChildCoord_injective D) p hp,
    Measure.infinitePi_eq_pi]

def treeDepth (D : ℕ) : ℕ→(Address→Bool)→Prop
  | 0,ω => ω []=true
  | n+1,ω => ω []=true ∧ ∃ i : Fin D,treeDepth D n (childField ω i.val)

theorem treeDepth_anti_succ (D n : ℕ) (ω : Address→Bool) :
    treeDepth D (n+1) ω→treeDepth D n ω := by
  induction n generalizing ω with
  | zero => exact fun h=>h.1
  | succ n ih =>
    rintro ⟨h,i,hi⟩
    exact ⟨h,i,ih _ hi⟩

theorem treeDepth_anti (D : ℕ) {n m : ℕ} (h : n≤m) (ω : Address→Bool) :
    treeDepth D m ω→treeDepth D n ω := by
  induction m with
  | zero =>
    have he:n=0:=by omega
    subst n; exact id
  | succ m ih =>
    rcases lt_or_eq_of_le h with hlt|rfl
    · exact fun hh=>ih (by omega) (treeDepth_anti_succ D m ω hh)
    · exact id

def treeSurvives (D : ℕ) (ω : Address→Bool) : Prop := ∀ n,treeDepth D n ω

theorem treeSurvives_rec (D : ℕ) (ω : Address→Bool) :
    treeSurvives D ω ↔ ω []=true ∧ ∃ i : Fin D,treeSurvives D (childField ω i.val) := by
  classical
  constructor
  · intro h
    refine ⟨h 0,?_⟩
    by_contra! hn
    simp only [treeSurvives,not_forall] at hn
    let f (i : Fin D) := Classical.choose (hn i)
    let N := Finset.univ.sup f
    obtain ⟨i,hi⟩ := (h (N+1)).2
    have hf : f i≤N := Finset.le_sup (f:=f) (Finset.mem_univ i)
    exact Classical.choose_spec (hn i) (treeDepth_anti D hf _ hi)
  · rintro ⟨h,i,hi⟩ n
    cases n with
    | zero => exact h
    | succ n => exact ⟨h,i,hi n⟩

theorem treeDepth_measurable (D n : ℕ) : MeasurableSet {ω : Address→Bool | treeDepth D n ω} := by
  induction n with
  | zero => exact (measurableSet_singleton true).preimage (measurable_pi_apply [])
  | succ n ih =>
    have he : {ω : Address→Bool | treeDepth D (n+1) ω} =
        {ω | ω []=true} ∩ ⋃ i : Fin D, (fun ω=>childField ω i.val) ⁻¹' {ω | treeDepth D n ω} := by ext ω; simp [treeDepth]
    rw [he]
    exact ((measurableSet_singleton true).preimage (measurable_pi_apply [])).inter
      (MeasurableSet.iUnion (fun i=>ih.preimage (by unfold childField; fun_prop)))

theorem treeSurvives_measurable (D : ℕ) : MeasurableSet {ω : Address→Bool | treeSurvives D ω} := by
  have he : {ω : Address→Bool | treeSurvives D ω}=⋂ n,{ω | treeDepth D n ω} := by ext ω; simp [treeSurvives]
  rw [he]
  exact MeasurableSet.iInter (treeDepth_measurable D)

#print axioms root_children_law
#print axioms treeSurvives_rec
#print axioms treeSurvives_measurable
end PushyBethe
