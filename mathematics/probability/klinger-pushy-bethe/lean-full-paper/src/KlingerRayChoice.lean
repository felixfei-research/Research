import KlingerThinningPositive

noncomputable section
open Set MeasureTheory
open Classical
namespace PushyBethe

instance addressMeasurableSpace : MeasurableSpace Address := ⊤
instance addressMeasurableSingleton : MeasurableSingletonClass Address := ⟨fun _=>trivial⟩

def rayChoiceExists (D : ℕ) (ω : Address→Bool) : Prop :=
  ∃ j : ℕ,j<D ∧ treeSurvives D (childField ω j)

def rayChoice (D : ℕ) (ω : Address→Bool) : ℕ :=
  if h:rayChoiceExists D ω then Nat.find h else 0

theorem rayChoice_good (D : ℕ) (ω : Address→Bool) (h : treeSurvives D ω) :
    rayChoice D ω<D ∧ treeSurvives D (childField ω (rayChoice D ω)) := by
  obtain ⟨_,i,hi⟩:=(treeSurvives_rec D ω).mp h
  have he:rayChoiceExists D ω := ⟨i.val,i.isLt,hi⟩
  rw [rayChoice,dif_pos he]
  exact Nat.find_spec he

theorem rayChoiceExists_measurable (D : ℕ) : MeasurableSet {ω | rayChoiceExists D ω} := by
  have he : {ω | rayChoiceExists D ω}=⋃ j : Fin D,(fun ω=>childField ω j.val) ⁻¹' {w | treeSurvives D w} := by
    ext ω
    simp only [rayChoiceExists,mem_setOf_eq,mem_iUnion,mem_preimage]
    exact ⟨fun ⟨j,hj,h⟩=>⟨⟨j,hj⟩,h⟩,fun ⟨j,h⟩=>⟨j.val,j.isLt,h⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun j=>(treeSurvives_measurable D).preimage (by unfold childField; fun_prop)

set_option maxHeartbeats 1000000 in
theorem rayChoice_measurable (D : ℕ) : Measurable (rayChoice D) := by
  apply measurable_to_countable'
  intro j
  let A (i : ℕ) := {ω : Address→Bool | i<D ∧ treeSurvives D (childField ω i)}
  have hA (i : ℕ) : MeasurableSet (A i) := by
    by_cases h:i<D
    · simpa [A,h] using (treeSurvives_measurable D).preimage (show Measurable (fun ω=>childField ω i) by unfold childField; fun_prop)
    · simp [A,h]
  have he : rayChoice D ⁻¹' {j} =
      (A j ∩ ⋂ i : Fin j,(A i.val)ᶜ) ∪ (if j=0 then {ω | rayChoiceExists D ω}ᶜ else ∅) := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_iInter,mem_compl_iff,mem_setOf_eq,A]
    by_cases h:rayChoiceExists D ω
    · rw [rayChoice,dif_pos h]
      have he' : ω∉(if j=0 then {ω | rayChoiceExists D ω}ᶜ else ∅) := by split_ifs <;> simp [h]
      rw [or_iff_left he']
      constructor
      · intro he
        subst j
        exact ⟨Nat.find_spec h,fun i=>Nat.find_min h i.isLt⟩
      · rintro ⟨hj,hmin⟩
        exact le_antisymm (Nat.find_min' h hj) (by
          by_contra! hn
          exact hmin ⟨Nat.find h,hn⟩ (Nat.find_spec h))
    · rw [rayChoice,dif_neg h]
      have hbad : ¬(j<D ∧ treeSurvives D (childField ω j)) := fun hj=>h ⟨j,hj⟩
      simp [hbad,h]
      tauto
  rw [he]
  exact ((hA j).inter (MeasurableSet.iInter (fun i : Fin j=>(hA i.val).compl))).union
    (by by_cases h:j=0; simpa [h] using (rayChoiceExists_measurable D).compl; simp [h])

def rayWord (D : ℕ) (ω : Address→Bool) : ℕ→Address
  | 0 => []
  | n+1 => let i:=rayChoice D ω; i::rayWord D (childField ω i) n

theorem rayWord_length (D : ℕ) (ω : Address→Bool) (n : ℕ) : (rayWord D ω n).length=n := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => simp [rayWord,ih]

theorem rayWord_take (D : ℕ) (ω : Address→Bool) (n m : ℕ) (h : m≤n) :
    (rayWord D ω n).take m=rayWord D ω m := by
  induction n generalizing m ω with
  | zero =>
    have he:m=0:=by omega
    subst m; rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m => simp [rayWord,ih _ _ (by omega : m≤n)]

theorem rayWord_measurable (D n : ℕ) : Measurable (fun ω=>rayWord D ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hc := rayChoice_measurable D
    have hf : Measurable (fun ω=>childField ω (rayChoice D ω)) := by
      apply measurable_pi_lambda
      intro a
      apply measurable_to_countable'
      intro bit
      have he : (fun ω=>childField ω (rayChoice D ω) a) ⁻¹' {bit} =
          ⋃ j : ℕ, (rayChoice D ⁻¹' {j}) ∩ ((fun ω : Address→Bool=>ω (j::a)) ⁻¹' {bit}) := by
        ext ω
        simp [childField]
      rw [he]
      exact MeasurableSet.iUnion fun j=>((measurableSet_singleton j).preimage hc).inter
        ((measurableSet_singleton bit).preimage (measurable_pi_apply (j::a)))
    have hm : Measurable (fun ω=> (rayChoice D ω,rayWord D (childField ω (rayChoice D ω)) n)) :=
      hc.prodMk (ih.comp hf)
    exact (measurable_of_countable (fun q : ℕ×Address=>q.1::q.2)).comp hm

#print axioms rayChoice_measurable
#print axioms rayWord_take
#print axioms rayWord_measurable
end PushyBethe
