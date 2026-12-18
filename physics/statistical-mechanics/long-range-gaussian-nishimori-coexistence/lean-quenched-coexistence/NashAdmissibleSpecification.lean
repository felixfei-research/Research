import NashGaugeFields
import NashKernelContinuity
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def omittedTerm (A : Finset ℤ) (i : ℤ) (p : Joint) (j : ℕ) : ℝ :=
  (if i+(j:ℤ)+1∈A then sign (p.2 (i+(j:ℤ)+1))*p.1 (positiveRay i j) else 0) +
  (if i-(j:ℤ)-1∈A then sign (p.2 (i-(j:ℤ)-1))*p.1 (negativeRay i j) else 0)

def boundaryFieldCutoff (A : Finset ℤ) (i : ℤ) (p : Joint) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1),
    ((if i+(j:ℤ)+1∈A then 0 else sign (p.2 (i+(j:ℤ)+1))*p.1 (positiveRay i j)) +
    (if i-(j:ℤ)-1∈A then 0 else sign (p.2 (i-(j:ℤ)-1))*p.1 (negativeRay i j)))

lemma boundaryFieldCutoff_eq (A : Finset ℤ) (i : ℤ) (p : Joint) (n : ℕ) :
    boundaryFieldCutoff A i p n = spinExteriorCutoff i p n -
      ∑ j ∈ Finset.range (n+1),omittedTerm A i p j := by
  unfold boundaryFieldCutoff spinExteriorCutoff
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold omittedTerm
  split_ifs <;> ring

lemma omittedTerm_eventually_zero (A : Finset ℤ) (i : ℤ) (p : Joint) :
    ∀ j ≥ A.sup (fun t=>Int.natAbs (t-i)), omittedTerm A i p j=0 := by
  intro j hj
  have h₁ : i+(j:ℤ)+1∉A := by
    intro H
    have hh := Finset.le_sup (f:=fun t=>Int.natAbs (t-i)) H
    dsimp only at hh
    omega
  have h₂ : i-(j:ℤ)-1∉A := by
    intro H
    have hh := Finset.le_sup (f:=fun t=>Int.natAbs (t-i)) H
    dsimp only at hh
    omega
  simp [omittedTerm,h₁,h₂]

def finiteDeletion (A : Finset ℤ) (i : ℤ) (p : Joint) : ℝ :=
  ∑ j ∈ Finset.range (A.sup (fun t=>Int.natAbs (t-i))+1),omittedTerm A i p j

lemma finiteDeletion_eventually (A : Finset ℤ) (i : ℤ) (p : Joint) :
    ∀ᶠ n in atTop, (∑ j ∈ Finset.range (n+1),omittedTerm A i p j)=finiteDeletion A i p := by
  let d := A.sup (fun t=>Int.natAbs (t-i))
  filter_upwards [eventually_ge_atTop d] with n hn
  unfold finiteDeletion
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
    (fun j hj hsmall=>omittedTerm_eventually_zero A i p j (Nat.le_of_lt (not_lt.mp (fun hz=>hsmall (Finset.mem_range.mpr hz))) |> fun hh=>by omega))).symm

lemma boundaryField_tendsto_of_spinExterior {A : Finset ℤ} {i : ℤ} {p : Joint} {c : ℝ}
    (h : Tendsto (spinExteriorCutoff i p) atTop (𝓝 c)) :
    Tendsto (boundaryFieldCutoff A i p) atTop (𝓝 (c-finiteDeletion A i p)) := by
  apply (h.sub_const (finiteDeletion A i p)).congr'
  filter_upwards [finiteDeletion_eventually A i p] with n hn
  rw [boundaryFieldCutoff_eq,hn]

def boundaryField (A : Finset ℤ) (p : Joint) (i : A) : ℝ :=
  limUnder atTop (boundaryFieldCutoff A i.val p)

lemma boundaryField_measurable_cutoff (A : Finset ℤ) (i : ℤ) (n : ℕ) :
    Measurable (fun p=>boundaryFieldCutoff A i p n) := by
  apply Finset.measurable_sum _; intro j _
  have H₁ : Measurable (fun p : Joint=>sign (p.2 (i+(j:ℤ)+1))*p.1 (positiveRay i j)) :=
    ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)).mul
      ((measurable_pi_apply _).comp measurable_fst)
  have H₂ : Measurable (fun p : Joint=>sign (p.2 (i-(j:ℤ)-1))*p.1 (negativeRay i j)) :=
    ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)).mul
      ((measurable_pi_apply _).comp measurable_fst)
  by_cases h₁ : i+(j:ℤ)+1∈A <;> by_cases h₂ : i-(j:ℤ)-1∈A <;>
    simp [h₁,h₂,H₁,H₂,H₁.add H₂]

lemma boundaryFieldCutoff_exterior_only (A : Finset ℤ) (i : ℤ) (n : ℕ) {p q : Joint}
    (hJ : p.1=q.1) (hspin : ∀ j∉A,p.2 j=q.2 j) :
    boundaryFieldCutoff A i p n=boundaryFieldCutoff A i q n := by
  unfold boundaryFieldCutoff
  apply Finset.sum_congr rfl
  intro j _
  have H₁ := hspin (i+(j:ℤ)+1)
  have H₂ := hspin (i-(j:ℤ)-1)
  by_cases h₁ : i+(j:ℤ)+1∈A <;> by_cases h₂ : i-(j:ℤ)-1∈A <;>
    simp [hJ,h₁,h₂,H₁,H₂]

lemma boundaryField_exterior_only (A : Finset ℤ) (i : A) {p q : Joint}
    (hJ : p.1=q.1) (hspin : ∀ j∉A,p.2 j=q.2 j) :
    boundaryField A p i=boundaryField A q i := by
  unfold boundaryField
  congr 1
  exact funext (fun n=>boundaryFieldCutoff_exterior_only A i.val n hJ hspin)

lemma real_actual_boundary_field_ae {P : Measure Joint} (α β : ℝ) (ha : 1<α)
    (hG : P.map realGauge=disorderLaw α β) (A : Finset ℤ) :
    ∀ᵐ p ∂P, ∀ i : A,
      Tendsto (boundaryFieldCutoff A i.val p) atTop (𝓝 (boundaryField A p i)) := by
  filter_upwards [spinExterior_ae α β ha hG] with p hp
  intro i
  obtain ⟨c,hc⟩ := hp i.val
  have H := boundaryField_tendsto_of_spinExterior (A:=A) hc
  rwa [show boundaryField A p i=c-finiteDeletion A i.val p from H.limUnder_eq]

#print axioms real_actual_boundary_field_ae
end NishimoriCoexistence
