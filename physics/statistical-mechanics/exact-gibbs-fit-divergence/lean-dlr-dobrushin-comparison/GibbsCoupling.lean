import GibbsHeatBathKernel
open scoped BigOperators
open Set Function
namespace GibbsFit.Binary
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev WordPair (I : Type*) := Word I × Word I
abbrev Coupling (I : Type*) := WordPair I → ℝ
def hasMarginals (p q : Word I → ℝ) (m : Coupling I) : Prop :=
  (∀ x, (∑ y, m (x,y))=p x) ∧ (∀ y, (∑ x, m (x,y))=q y)
def couplingSet (p q : Word I → ℝ) : Set (Coupling I) :=
  {m | (∀ z, 0 ≤ m z) ∧ hasMarginals p q m}
noncomputable def discrepancy (i : I) (m : Coupling I) : ℝ :=
  ∑ z, if z.1 i ≠ z.2 i then m z else 0
noncomputable def totalDisagreement (m : Coupling I) : ℝ := ∑ i, discrepancy i m
theorem couplingSet_closed (p q : Word I → ℝ) : IsClosed (couplingSet p q) := by
  classical
  have hc (x : Word I) : Continuous (fun m : Coupling I => ∑ y : Word I, m (x,y)) :=
    continuous_finset_sum _ (fun y _ => continuous_apply (x,y))
  have hd (y : Word I) : Continuous (fun m : Coupling I => ∑ x : Word I, m (x,y)) :=
    continuous_finset_sum _ (fun x _ => continuous_apply (x,y))
  change IsClosed {m : Coupling I | (∀ z,0 ≤ m z) ∧
    (∀ x,(∑ y, m (x,y))=p x) ∧ (∀ y,(∑ x, m (x,y))=q y)}
  simp only [setOf_and, setOf_forall]
  exact (isClosed_iInter (fun _ => isClosed_le continuous_const (continuous_apply _))).inter
    ((isClosed_iInter (fun x => isClosed_eq (hc x) continuous_const)).inter
      (isClosed_iInter (fun y => isClosed_eq (hd y) continuous_const)))
theorem couplingSet_compact (p q : Word I → ℝ) (hp : ∀ x, p x ≤ 1) :
    IsCompact (couplingSet p q) := by
  classical
  apply (isCompact_univ_pi (fun _ : WordPair I => isCompact_Icc (α:=ℝ) (a:=0) (b:=1))).of_isClosed_subset
    (couplingSet_closed p q)
  intro m hm z _
  refine ⟨hm.1 z,?_⟩
  have h := Finset.single_le_sum (f:=fun y : Word I => m (z.1,y))
    (fun y _ => hm.1 (z.1,y)) (Finset.mem_univ z.2)
  exact h.trans ((hm.2.1 z.1).le.trans (hp z.1))
theorem totalDisagreement_continuous : Continuous (totalDisagreement (I:=I)) := by
  classical
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro z _
  by_cases h : z.1 i ≠ z.2 i <;> simp [h,continuous_apply,continuous_const]
theorem exists_optimal_hamming_coupling (p q : Word I → ℝ)
    (hp : ∀ x, 0≤p x) (hq : ∀ y, 0≤q y) (hps : ∑ x, p x=1) (hqs : ∑ y, q y=1) :
    ∃ m ∈ couplingSet p q, IsMinOn totalDisagreement (couplingSet p q) m := by
  classical
  have hp1 (x : Word I) : p x ≤ 1 := by
    rw [← hps]
    exact Finset.single_le_sum (fun y _=>hp y) (Finset.mem_univ x)
  let prod : Coupling I := fun z => p z.1*q z.2
  have hprod : prod ∈ couplingSet p q := by
    refine ⟨fun z=>mul_nonneg (hp _) (hq _),?_,?_⟩
    · intro x
      simp only [prod]
      rw [← Finset.mul_sum,hqs,mul_one]
    · intro y
      simp only [prod]
      rw [← Finset.sum_mul,hps,one_mul]
  exact (couplingSet_compact p q hp1).exists_isMinOn ⟨prod,hprod⟩
    totalDisagreement_continuous.continuousOn
#print axioms exists_optimal_hamming_coupling
end GibbsFit.Binary

