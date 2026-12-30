import IwaniecActualHodgeL2Degree
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal BigOperators ComplexConjugate
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "U" => ActualExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W

def actualExteriorConjLinear : W→ₗ[ℝ]W where
  toFun z:=WithLp.toLp 2 (fun S=>conj (z S))
  map_add' z w:=by
    apply PiLp.ext
    intro S
    change conj (z S+w S)=conj (z S)+conj (w S)
    exact map_add _ _ _
  map_smul' c z:=by
    apply PiLp.ext
    intro S
    change conj ((c:ℂ)*z S)=(c:ℂ)*conj (z S)
    simp

def actualExteriorConj : W→L[ℝ]W:=actualExteriorConjLinear.toContinuousLinearMap

theorem actual_exterior_conj_apply (z:W) (S:Finset I) :
    actualExteriorConj z S=conj (z S) := rfl

theorem actual_exterior_conj_fixed (z:W) :
    actualExteriorConj z=z ↔ actualComplexExteriorImag z=0 := by
  constructor
  · intro h
    apply PiLp.ext
    intro S
    have hS:=congrArg (fun w:W=>(w S).im) h
    change -(z S).im=(z S).im at hS
    change (z S).im=0
    linarith
  · intro h
    apply PiLp.ext
    intro S
    have hS:=congrArg (fun w:U=>w S) h
    change (z S).im=0 at hS
    rw [actual_exterior_conj_apply]
    apply Complex.ext <;> simp [hS]

theorem actual_exterior_conj_pair (a b:U) :
    actualExteriorConj (actualComplexExteriorPair a b)=actualComplexExteriorPair a (-b) := by
  apply PiLp.ext
  intro S
  change conj ((a S:ℂ)+Complex.I*(b S:ℂ))=(a S:ℂ)+Complex.I*((-b S:ℝ):ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem actual_hodge_frequency_conj_commute (ξ:V) (z:W) :
    actualExteriorConj (actualHodgeFrequency ξ z)=actualHodgeFrequency ξ (actualExteriorConj z) := by
  rw [actualHodgeFrequency,actual_literal_complex_Hodge_symbol_eq,actual_literal_complex_Hodge_symbol_eq]
  rw [←actual_complex_exterior_pair_reconstruct z]
  rw [actual_exterior_conj_pair,actual_complex_Hodge_symbol_pair,actual_complex_Hodge_symbol_pair,
    actual_exterior_conj_pair,map_neg]

theorem actual_hodge_frequency_even (ξ:V) (z:W) :
    actualHodgeFrequency (-ξ) z=actualHodgeFrequency ξ z := by
  have hSq:actualFrequencySquare (-ξ).ofLp=actualFrequencySquare ξ.ofLp := by
    rw [actual_frequency_square_norm,actual_frequency_square_norm,norm_neg]
  have hW:actualComplexFrequencyWedge (-ξ).ofLp= -actualComplexFrequencyWedge ξ.ofLp := by
    unfold actualComplexFrequencyWedge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ((-(ξ i):ℝ):ℂ) • actualComplexExteriorWedge i = -((ξ i:ℂ) • actualComplexExteriorWedge i)
    rw [Complex.ofReal_neg]
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,neg_smul]
  have hC:actualComplexFrequencyContraction (-ξ).ofLp= -actualComplexFrequencyContraction ξ.ofLp := by
    unfold actualComplexFrequencyContraction
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ((-(ξ i):ℝ):ℂ) • (actualComplexExteriorWedge i).adjoint = -((ξ i:ℂ) • (actualComplexExteriorWedge i).adjoint)
    rw [Complex.ofReal_neg,neg_smul]
  unfold actualHodgeFrequency actualLiteralComplexHodgeSymbol
  rw [hSq,hW,hC]
  simp [ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,map_neg]

#print axioms IwaniecMartin.actualExteriorConj
#print axioms IwaniecMartin.actual_exterior_conj_fixed
#print axioms IwaniecMartin.actual_exterior_conj_pair
#print axioms IwaniecMartin.actual_hodge_frequency_conj_commute
#print axioms IwaniecMartin.actual_hodge_frequency_even
end IwaniecMartin
