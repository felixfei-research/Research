import KlingerWalkerChoice

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace PushyBethe
variable {α : Type*} [MeasurableSpace α]

def genericCons (q : α × (ℕ→α)) : ℕ→α
  | 0 => q.1
  | n+1 => q.2 n

theorem genericCons_measurable : Measurable (genericCons (α:=α)) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem generic_cons_law (μ : Measure α) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi (fun _ : ℕ=>μ))).map genericCons =
      Measure.infinitePi (fun _ : ℕ=>μ) := by
  classical
  apply Measure.eq_infinitePi
  intro S t ht
  let T : Finset ℕ := (S.erase 0).image Nat.pred
  let A : Set α := if 0∈S then t 0 else Set.univ
  have hT (n : ℕ) : n∈T ↔ n+1∈S := by
    simp only [T,Finset.mem_image,Finset.mem_erase]
    constructor
    · rintro ⟨i,⟨hi,his⟩,he⟩
      cases i with
      | zero => contradiction
      | succ i => simpa using he ▸ his
    · intro hi
      exact ⟨n+1,⟨by omega,hi⟩,rfl⟩
  have he : genericCons ⁻¹' (Set.pi S t)=A ×ˢ Set.pi T (fun n=>t (n+1)) := by
    ext q
    rcases q with ⟨bit,w⟩
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe]
    constructor
    · intro h
      refine ⟨?_,fun n hn=>h (n+1) ((hT n).mp hn)⟩
      by_cases h0:0∈S
      · simpa [A,h0,genericCons] using h 0 h0
      · simp [A,h0]
    · rintro ⟨hA,hW⟩ n hn
      cases n with
      | zero => simpa [A,hn,genericCons] using hA
      | succ n => exact hW n ((hT n).mpr hn)
  rw [Measure.map_apply genericCons_measurable (MeasurableSet.pi (Set.toFinite (S : Set ℕ)).countable (fun i hi=>ht i hi)),he,
    Measure.prod_prod,Measure.infinitePi_pi (fun (_:ℕ)=>μ) (fun n hn=>ht _ ((hT n).mp hn))]
  have hprod : (∏ n∈T, μ (t (n+1))) =
      ∏ n∈S.erase 0, μ (t n) := by
    unfold T
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      have hi0 : i.pred+1=i := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hne)
      rw [hi0]
    · intro i hi j hj he
      have hi' := (Finset.mem_erase.mp hi).1
      have hj' := (Finset.mem_erase.mp hj).1
      cases i <;> cases j <;> simp_all
  rw [hprod]
  by_cases h0:0∈S
  · simp only [A,if_pos h0]
    exact Finset.mul_prod_erase S (fun n=>μ (t n)) h0
  · simp only [A,if_neg h0,Finset.erase_eq_of_notMem h0,measure_univ,one_mul]

#print axioms generic_cons_law
end PushyBethe
