import IwaniecActualFrequencySymbol

/-! Literal real Hodge symbol: complementary exact/coexact ranges,
self-adjoint involution and Hilbert isometry, and the two extreme
homogeneous exterior degrees. -/
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]

theorem actual_frequency_exact_coexact_orthogonal (ξ : d→ℝ) (u v : ActualExteriorSpace d) :
    inner ℝ (actualFrequencyWedge ξ u) (actualFrequencyContraction ξ v)=0 := by
  rw [←actual_frequency_adjoint,ContinuousLinearMap.adjoint_inner_right,actual_frequency_wedge_nilpotent]
  simp

theorem actual_Hodge_symbol_involution (ξ : d→ℝ) (hξ : ξ≠0) (u : ActualExteriorSpace d) :
    actualHodgeReflectionSymbol ξ (actualHodgeReflectionSymbol ξ u)=u := by
  have h := actual_frequency_CAR ξ u
  change actualHodgeReflectionSymbol ξ ((actualFrequencySquare ξ)⁻¹ •
    (actualFrequencyWedge ξ (actualFrequencyContraction ξ u)-
      actualFrequencyContraction ξ (actualFrequencyWedge ξ u)))=u
  rw [map_smul,map_sub,actual_Hodge_symbol_on_exact ξ hξ,actual_Hodge_symbol_on_coexact ξ hξ,
    sub_neg_eq_add,add_comm,h,smul_smul,inv_mul_cancel₀ (actual_frequency_square_pos ξ hξ).ne',one_smul]

theorem actual_Hodge_symbol_selfadjoint (ξ : d→ℝ) :
    (actualHodgeReflectionSymbol ξ).adjoint=actualHodgeReflectionSymbol ξ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ ((actualFrequencySquare ξ)⁻¹ •
    (actualFrequencyWedge ξ (actualFrequencyContraction ξ v)-
      actualFrequencyContraction ξ (actualFrequencyWedge ξ v))) u =
      inner ℝ v ((actualFrequencySquare ξ)⁻¹ •
      (actualFrequencyWedge ξ (actualFrequencyContraction ξ u)-
      actualFrequencyContraction ξ (actualFrequencyWedge ξ u)))
  rw [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right]
  congr 1
  have h1 (a b : ActualExteriorSpace d) :
      inner ℝ (actualFrequencyWedge ξ a) b=inner ℝ a (actualFrequencyContraction ξ b) := by
    rw [←actual_frequency_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have h2 (a b : ActualExteriorSpace d) :
      inner ℝ (actualFrequencyContraction ξ a) b=inner ℝ a (actualFrequencyWedge ξ b) := by
    rw [←actual_frequency_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rw [h1 (actualFrequencyContraction ξ v) u,h2 (actualFrequencyWedge ξ v) u,
    ←h2 v (actualFrequencyContraction ξ u),←h1 v (actualFrequencyWedge ξ u)]

theorem actual_Hodge_symbol_norm (ξ : d→ℝ) (hξ : ξ≠0) (u : ActualExteriorSpace d) :
    ‖actualHodgeReflectionSymbol ξ u‖=‖u‖ := by
  have h : ‖actualHodgeReflectionSymbol ξ u‖^2=‖u‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←ContinuousLinearMap.adjoint_inner_right,actual_Hodge_symbol_selfadjoint ξ,
      actual_Hodge_symbol_involution ξ hξ,real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem actual_frequency_contraction_degree_zero (ξ : d→ℝ) (u : ActualExteriorSpace d)
    (h : ActualExteriorDegree 0 u) : actualFrequencyContraction ξ u=0 := by
  rw [actual_frequency_contraction_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hz : (actualExteriorWedge i).adjoint u=0 := by
    apply PiLp.ext
    intro S
    rw [actual_contraction_coordinate,PiLp.zero_apply]
    by_cases hi : i∈S
    · rw [if_pos hi]
    · rw [if_neg hi,h _ (by rw [Finset.card_insert_of_notMem hi]; omega),mul_zero]
  rw [hz,smul_zero]

theorem actual_frequency_wedge_degree_top (ξ : d→ℝ) (u : ActualExteriorSpace d)
    (h : ActualExteriorDegree (Fintype.card d) u) : actualFrequencyWedge ξ u=0 := by
  rw [actual_frequency_wedge_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hz : actualExteriorWedge i u=0 := by
    apply PiLp.ext
    intro S
    rw [actual_wedge_coordinate,PiLp.zero_apply]
    by_cases hi : i∈S
    · rw [if_pos hi]
      have hn : (S.erase i).card≠Fintype.card d := by
        have h0 : S.card≤Fintype.card d := Finset.card_le_univ _
        have h1 := Finset.card_erase_add_one hi
        omega
      rw [h _ hn,mul_zero]
    · rw [if_neg hi]
  rw [hz,smul_zero]

theorem actual_Hodge_symbol_degree_zero (ξ : d→ℝ) (hξ : ξ≠0) (u : ActualExteriorSpace d)
    (h : ActualExteriorDegree 0 u) : actualHodgeReflectionSymbol ξ u= -u := by
  have hz := actual_frequency_contraction_degree_zero ξ u h
  have hC := actual_frequency_CAR ξ u
  rw [hz,map_zero,add_zero] at hC
  change (actualFrequencySquare ξ)⁻¹ • (actualFrequencyWedge ξ (actualFrequencyContraction ξ u)-
    actualFrequencyContraction ξ (actualFrequencyWedge ξ u))=_
  rw [hz,map_zero,zero_sub,hC,smul_neg,smul_smul,inv_mul_cancel₀ (actual_frequency_square_pos ξ hξ).ne',one_smul]

theorem actual_Hodge_symbol_degree_top (ξ : d→ℝ) (hξ : ξ≠0) (u : ActualExteriorSpace d)
    (h : ActualExteriorDegree (Fintype.card d) u) : actualHodgeReflectionSymbol ξ u=u := by
  have hz := actual_frequency_wedge_degree_top ξ u h
  have hC := actual_frequency_CAR ξ u
  rw [hz,map_zero,zero_add] at hC
  change (actualFrequencySquare ξ)⁻¹ • (actualFrequencyWedge ξ (actualFrequencyContraction ξ u)-
    actualFrequencyContraction ξ (actualFrequencyWedge ξ u))=_
  rw [hz,map_zero,sub_zero,hC,smul_smul,inv_mul_cancel₀ (actual_frequency_square_pos ξ hξ).ne',one_smul]

#print axioms IwaniecMartin.actual_frequency_exact_coexact_orthogonal
#print axioms IwaniecMartin.actual_Hodge_symbol_involution
#print axioms IwaniecMartin.actual_Hodge_symbol_selfadjoint
#print axioms IwaniecMartin.actual_Hodge_symbol_norm
#print axioms IwaniecMartin.actual_Hodge_symbol_degree_zero
#print axioms IwaniecMartin.actual_Hodge_symbol_degree_top
end IwaniecMartin
