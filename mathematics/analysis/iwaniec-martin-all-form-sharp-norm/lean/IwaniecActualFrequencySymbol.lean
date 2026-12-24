import IwaniecActualTransverseWitness

/-! The literal frequency-dependent exterior multiplication and adjoint
contraction on the actual coefficient Hilbert space. The coordinate CAR
give the weighted nilpotence, complementary projection identity and
the exact Hodge reflection symbol away from zero frequency. -/
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]

def actualFrequencyWedge (ξ : d→ℝ) : ActualExteriorSpace d→L[ℝ]ActualExteriorSpace d :=
  ∑ i,ξ i • actualExteriorWedge i

def actualFrequencyContraction (ξ : d→ℝ) : ActualExteriorSpace d→L[ℝ]ActualExteriorSpace d :=
  ∑ i,ξ i • (actualExteriorWedge i).adjoint

def actualFrequencySquare (ξ : d→ℝ) : ℝ := ∑ i,(ξ i)^2

theorem actual_frequency_wedge_apply (ξ : d→ℝ) (u : ActualExteriorSpace d) :
    actualFrequencyWedge ξ u=∑ i,ξ i • actualExteriorWedge i u := by
  simp [actualFrequencyWedge,ContinuousLinearMap.sum_apply]

theorem actual_frequency_contraction_apply (ξ : d→ℝ) (u : ActualExteriorSpace d) :
    actualFrequencyContraction ξ u=∑ i,ξ i • (actualExteriorWedge i).adjoint u := by
  simp [actualFrequencyContraction,ContinuousLinearMap.sum_apply]

theorem actual_frequency_wedge_nilpotent (ξ : d→ℝ) (u : ActualExteriorSpace d) :
    actualFrequencyWedge ξ (actualFrequencyWedge ξ u)=0 := by
  simp_rw [actual_frequency_wedge_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]
  let A := ∑ i,∑ j,(ξ i*ξ j) • actualExteriorWedge i (actualExteriorWedge j u)
  have h : A=∑ i,∑ j,(ξ i*ξ j) • actualExteriorWedge j (actualExteriorWedge i u) := by
    unfold A
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have hz : A+A=0 := by
    conv_lhs => arg 2; rw [h]
    unfold A
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [←smul_add,actual_wedge_anticommutation,smul_zero]
  have h2 : (2:ℝ) • A=0 := by simpa [two_smul] using hz
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem actual_frequency_adjoint (ξ : d→ℝ) :
    (actualFrequencyWedge ξ).adjoint=actualFrequencyContraction ξ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,actual_frequency_wedge_apply,actual_frequency_contraction_apply,
    sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

theorem actual_frequency_contraction_nilpotent (ξ : d→ℝ) (u : ActualExteriorSpace d) :
    actualFrequencyContraction ξ (actualFrequencyContraction ξ u)=0 := by
  rw [←actual_frequency_adjoint]
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    actual_frequency_wedge_nilpotent]
  simp

theorem actual_frequency_CAR (ξ : d→ℝ) (u : ActualExteriorSpace d) :
    actualFrequencyContraction ξ (actualFrequencyWedge ξ u)+
      actualFrequencyWedge ξ (actualFrequencyContraction ξ u)=actualFrequencySquare ξ • u := by
  simp_rw [actual_frequency_wedge_apply,actual_frequency_contraction_apply,map_sum,map_smul,
    Finset.smul_sum,smul_smul]
  have hSwap : (∑ i,∑ j,(ξ i*ξ j) • actualExteriorWedge i ((actualExteriorWedge j).adjoint u))=
      ∑ i,∑ j,(ξ i*ξ j) • actualExteriorWedge j ((actualExteriorWedge i).adjoint u) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  rw [hSwap,←Finset.sum_add_distrib,actualFrequencySquare,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  simp_rw [←smul_add,actual_exterior_CAR]
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ hji
    simp [hji.symm]
  · simp

def actualHodgeReflectionSymbol (ξ : d→ℝ) : ActualExteriorSpace d→L[ℝ]ActualExteriorSpace d :=
  (actualFrequencySquare ξ)⁻¹ •
    ((actualFrequencyWedge ξ).comp (actualFrequencyContraction ξ)-
      (actualFrequencyContraction ξ).comp (actualFrequencyWedge ξ))

theorem actual_frequency_square_pos (ξ : d→ℝ) (hξ : ξ≠0) :
    0<actualFrequencySquare ξ := by
  have he : ∃ i,ξ i≠0 := by
    by_contra h
    push_neg at h
    exact hξ (funext h)
  obtain ⟨i,hi⟩ := he
  exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f:=fun j=>(ξ j)^2)
    (fun j _=>sq_nonneg _) (Finset.mem_univ i))

theorem actual_Hodge_symbol_on_exact (ξ : d→ℝ) (hξ : ξ≠0) (u : ActualExteriorSpace d) :
    actualHodgeReflectionSymbol ξ (actualFrequencyWedge ξ u)=actualFrequencyWedge ξ u := by
  have h0 := actual_frequency_wedge_nilpotent ξ u
  have h1 := actual_frequency_CAR ξ (actualFrequencyWedge ξ u)
  rw [h0,map_zero,zero_add] at h1
  change (actualFrequencySquare ξ)⁻¹ •
    (actualFrequencyWedge ξ (actualFrequencyContraction ξ (actualFrequencyWedge ξ u))-
      actualFrequencyContraction ξ (actualFrequencyWedge ξ (actualFrequencyWedge ξ u)))=_
  rw [h0,map_zero,sub_zero]
  rw [h1,smul_smul,inv_mul_cancel₀ (actual_frequency_square_pos ξ hξ).ne',one_smul]

theorem actual_Hodge_symbol_on_coexact (ξ : d→ℝ) (hξ : ξ≠0) (u : ActualExteriorSpace d) :
    actualHodgeReflectionSymbol ξ (actualFrequencyContraction ξ u)= -actualFrequencyContraction ξ u := by
  have h0 := actual_frequency_contraction_nilpotent ξ u
  have h1 := actual_frequency_CAR ξ (actualFrequencyContraction ξ u)
  rw [h0,map_zero,add_zero] at h1
  change (actualFrequencySquare ξ)⁻¹ •
    (actualFrequencyWedge ξ (actualFrequencyContraction ξ (actualFrequencyContraction ξ u))-
      actualFrequencyContraction ξ (actualFrequencyWedge ξ (actualFrequencyContraction ξ u)))=_
  rw [h0,map_zero,zero_sub]
  rw [h1,smul_neg,smul_smul,inv_mul_cancel₀ (actual_frequency_square_pos ξ hξ).ne',one_smul]

#print axioms IwaniecMartin.actual_frequency_wedge_nilpotent
#print axioms IwaniecMartin.actual_frequency_adjoint
#print axioms IwaniecMartin.actual_frequency_contraction_nilpotent
#print axioms IwaniecMartin.actual_frequency_CAR
#print axioms IwaniecMartin.actual_Hodge_symbol_on_exact
#print axioms IwaniecMartin.actual_Hodge_symbol_on_coexact
end IwaniecMartin
