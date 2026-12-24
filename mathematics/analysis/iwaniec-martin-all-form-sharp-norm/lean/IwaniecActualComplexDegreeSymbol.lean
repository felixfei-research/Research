import IwaniecActualLpSharpOperator
/-! Actual degree preservation and the two endpoint actions of the
literal complex exterior Hodge symbol. This is not an argument using
a sum of separately estimated degrees. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open Complex
open scoped RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "V" => ActualComplexExteriorSpace d

theorem actual_complex_degree_smul (k : ℕ) (z : V) (hz : ActualComplexExteriorDegree k z) (a : ℂ) :
    ActualComplexExteriorDegree k (a • z) := by
  intro S hS
  rw [PiLp.smul_apply,hz S hS,smul_zero]

theorem actual_complex_degree_sub (k : ℕ) (z w : V) (hz : ActualComplexExteriorDegree k z)
    (hw : ActualComplexExteriorDegree k w) :
    ActualComplexExteriorDegree k (z-w) := by
  intro S hS
  rw [PiLp.sub_apply,hz S hS,hw S hS,sub_self]

theorem actual_complex_degree_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι→V)
    (h : ∀ i∈s,ActualComplexExteriorDegree k (f i)) :
    ActualComplexExteriorDegree k (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ActualComplexExteriorDegree]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    intro S hs
    rw [PiLp.add_apply,h i (Finset.mem_insert_self _ _) S hs,
      ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)) S hs,add_zero]

theorem actual_complex_degree_wedge (k : ℕ) (i : d) (z : V) (hz : ActualComplexExteriorDegree k z) :
    ActualComplexExteriorDegree (k+1) (actualComplexExteriorWedge i z) := by
  intro S hs
  rw [actual_complex_wedge_coordinate]
  by_cases hi : i∈S
  · rw [if_pos hi]
    have hn : (S.erase i).card≠k := by
      intro he
      exact hs (by rw [←Finset.card_erase_add_one hi,he])
    rw [hz _ hn,mul_zero]
  · rw [if_neg hi]

theorem actual_complex_degree_contraction (k : ℕ) (i : d) (z : V)
    (hz : ActualComplexExteriorDegree (k+1) z) :
    ActualComplexExteriorDegree k ((actualComplexExteriorWedge i).adjoint z) := by
  intro S hs
  rw [actual_complex_contraction_coordinate]
  by_cases hi : i∈S
  · rw [if_pos hi]
  · rw [if_neg hi]
    have hn : (insert i S).card≠k+1 := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    rw [hz _ hn,mul_zero]

theorem actual_complex_frequency_degree_wedge (k : ℕ) (ξ : d→ℝ) (z : V)
    (hz : ActualComplexExteriorDegree k z) :
    ActualComplexExteriorDegree (k+1) (actualComplexFrequencyWedge ξ z) := by
  unfold actualComplexFrequencyWedge
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  exact actual_complex_degree_sum _ _ _ (fun i _=>actual_complex_degree_smul _ _ (actual_complex_degree_wedge k i z hz) _)

theorem actual_complex_frequency_degree_contraction (k : ℕ) (ξ : d→ℝ) (z : V)
    (hz : ActualComplexExteriorDegree (k+1) z) :
    ActualComplexExteriorDegree k (actualComplexFrequencyContraction ξ z) := by
  unfold actualComplexFrequencyContraction
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  exact actual_complex_degree_sum _ _ _ (fun i _=>actual_complex_degree_smul _ _ (actual_complex_degree_contraction k i z hz) _)

theorem actual_complex_frequency_contraction_degree_zero (ξ : d→ℝ) (z : V)
    (hz : ActualComplexExteriorDegree 0 z) :
    actualComplexFrequencyContraction ξ z=0 := by
  unfold actualComplexFrequencyContraction
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply smul_eq_zero_of_right
  apply PiLp.ext
  intro S
  rw [actual_complex_contraction_coordinate]
  by_cases hi:i∈S
  · simp [hi]
  · rw [if_neg hi]
    have hn : (insert i S).card≠0 := by rw [Finset.card_insert_of_notMem hi]; omega
    rw [hz _ hn,mul_zero,PiLp.zero_apply]

theorem actual_literal_complex_Hodge_symbol_preserves_degree (k : ℕ) (ξ : d→ℝ) (z : V)
    (hz : ActualComplexExteriorDegree k z) :
    ActualComplexExteriorDegree k (actualLiteralComplexHodgeSymbol ξ z) := by
  change ActualComplexExteriorDegree k (((actualFrequencySquare ξ)⁻¹:ℝ) •
    (actualComplexFrequencyWedge ξ (actualComplexFrequencyContraction ξ z)-
      actualComplexFrequencyContraction ξ (actualComplexFrequencyWedge ξ z)))
  change ActualComplexExteriorDegree k ((((actualFrequencySquare ξ)⁻¹:ℝ):ℂ) • _)
  apply actual_complex_degree_smul
  apply actual_complex_degree_sub
  · cases k with
    | zero =>
      rw [actual_complex_frequency_contraction_degree_zero ξ z hz,map_zero]
      intro S hs
      simp
    | succ k =>
      exact actual_complex_frequency_degree_wedge k ξ _ (actual_complex_frequency_degree_contraction k ξ z hz)
  · exact actual_complex_frequency_degree_contraction k ξ _ (actual_complex_frequency_degree_wedge k ξ z hz)

theorem actual_complex_degree_real_imag (k : ℕ) (z : V) (hz : ActualComplexExteriorDegree k z) :
    ActualExteriorDegree k (actualComplexExteriorReal z) ∧ ActualExteriorDegree k (actualComplexExteriorImag z) := by
  constructor
  · intro S hS
    change (z S).re=0
    rw [hz S hS,Complex.zero_re]
  · intro S hS
    change (z S).im=0
    rw [hz S hS,Complex.zero_im]

theorem actual_literal_complex_Hodge_degree_zero (ξ : d→ℝ) (hξ : ξ≠0) (z : V)
    (hz : ActualComplexExteriorDegree 0 z) :
    actualLiteralComplexHodgeSymbol ξ z= -z := by
  rw [actual_literal_complex_Hodge_symbol_eq,actualComplexHodgeSymbol]
  obtain ⟨hR,hI⟩ := actual_complex_degree_real_imag 0 z hz
  rw [actual_Hodge_symbol_degree_zero ξ hξ _ hR,actual_Hodge_symbol_degree_zero ξ hξ _ hI]
  apply PiLp.ext
  intro S
  change ((-(z S).re:ℝ):ℂ)+Complex.I*((-(z S).im:ℝ):ℂ)=-(z S)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem actual_literal_complex_Hodge_degree_top (ξ : d→ℝ) (hξ : ξ≠0) (z : V)
    (hz : ActualComplexExteriorDegree (Fintype.card d) z) :
    actualLiteralComplexHodgeSymbol ξ z=z := by
  rw [actual_literal_complex_Hodge_symbol_eq,actualComplexHodgeSymbol]
  obtain ⟨hR,hI⟩ := actual_complex_degree_real_imag _ z hz
  rw [actual_Hodge_symbol_degree_top ξ hξ _ hR,actual_Hodge_symbol_degree_top ξ hξ _ hI,
    actual_complex_exterior_pair_reconstruct]

#print axioms IwaniecMartin.actual_complex_frequency_degree_wedge
#print axioms IwaniecMartin.actual_complex_frequency_degree_contraction
#print axioms IwaniecMartin.actual_literal_complex_Hodge_symbol_preserves_degree
#print axioms IwaniecMartin.actual_literal_complex_Hodge_degree_zero
#print axioms IwaniecMartin.actual_literal_complex_Hodge_degree_top
end IwaniecMartin
