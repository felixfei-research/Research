import IwaniecActualGenericHodgePotentialUpper
/-! Literal complex exterior frequency matrices and actual noncompact
Euclidean upper. The complex symbol used in the prior true Fourier lower
witness is identified with the literal complex wedge/contraction
expression, and the genuine realification upper transfers without loss. -/
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]
local notation "U" => ActualExteriorSpace d
local notation "V" => ActualComplexExteriorSpace d

theorem actual_complex_exterior_pair_real_smul (a : ℝ) (u v : U) :
    (a:ℂ) • actualComplexExteriorPair u v=actualComplexExteriorPair (a • u) (a • v) := by
  apply PiLp.ext
  intro S
  change (a:ℂ)*((u S:ℂ)+Complex.I*(v S:ℂ))=((a*u S:ℝ):ℂ)+Complex.I*((a*v S:ℝ):ℂ)
  push_cast
  ring

theorem actual_complex_exterior_pair_sum {ι : Type*} (A : Finset ι) (u v : ι→U) :
    (∑ i∈A,actualComplexExteriorPair (u i) (v i))=actualComplexExteriorPair (∑ i∈A,u i) (∑ i∈A,v i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [actual_complex_exterior_pair_zero]
  | insert i A hi ih =>
    simp only [Finset.sum_insert hi,ih,actual_complex_exterior_pair_add]

theorem actual_complex_exterior_pair_sub (u v a b : U) :
    actualComplexExteriorPair u v-actualComplexExteriorPair a b=actualComplexExteriorPair (u-a) (v-b) := by
  apply PiLp.ext
  intro S
  change ((u S:ℂ)+Complex.I*(v S:ℂ))-((a S:ℂ)+Complex.I*(b S:ℂ))=
    ((u S-a S:ℝ):ℂ)+Complex.I*((v S-b S:ℝ):ℂ)
  push_cast
  ring

def actualComplexFrequencyWedge (ξ : d→ℝ) : V→L[ℂ]V :=
  ∑ i,(ξ i:ℂ) • actualComplexExteriorWedge i

def actualComplexFrequencyContraction (ξ : d→ℝ) : V→L[ℂ]V :=
  ∑ i,(ξ i:ℂ) • (actualComplexExteriorWedge i).adjoint

theorem actual_complex_frequency_wedge_pair (ξ : d→ℝ) (u v : U) :
    actualComplexFrequencyWedge ξ (actualComplexExteriorPair u v)=
      actualComplexExteriorPair (actualFrequencyWedge ξ u) (actualFrequencyWedge ξ v) := by
  unfold actualComplexFrequencyWedge
  simp_rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,actual_complex_wedge_pair,
    actual_complex_exterior_pair_real_smul,actual_complex_exterior_pair_sum,actual_frequency_wedge_apply]

theorem actual_complex_frequency_contraction_pair (ξ : d→ℝ) (u v : U) :
    actualComplexFrequencyContraction ξ (actualComplexExteriorPair u v)=
      actualComplexExteriorPair (actualFrequencyContraction ξ u) (actualFrequencyContraction ξ v) := by
  unfold actualComplexFrequencyContraction
  simp_rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,actual_complex_contraction_pair,
    actual_complex_exterior_pair_real_smul,actual_complex_exterior_pair_sum,actual_frequency_contraction_apply]

def actualLiteralComplexHodgeSymbol (ξ : d→ℝ) : V→L[ℂ]V :=
  ((actualFrequencySquare ξ)⁻¹:ℝ) •
    ((actualComplexFrequencyWedge ξ).comp (actualComplexFrequencyContraction ξ)-
      (actualComplexFrequencyContraction ξ).comp (actualComplexFrequencyWedge ξ))

theorem actual_literal_complex_Hodge_symbol_eq (ξ : d→ℝ) (z : V) :
    actualLiteralComplexHodgeSymbol ξ z=actualComplexHodgeSymbol ξ z := by
  let u := actualComplexExteriorReal z
  let v := actualComplexExteriorImag z
  rw [←actual_complex_exterior_pair_reconstruct z,actual_complex_Hodge_symbol_pair]
  change ((actualFrequencySquare ξ)⁻¹:ℝ) •
    (actualComplexFrequencyWedge ξ (actualComplexFrequencyContraction ξ (actualComplexExteriorPair u v))-
      actualComplexFrequencyContraction ξ (actualComplexFrequencyWedge ξ (actualComplexExteriorPair u v)))=_
  rw [actual_complex_frequency_contraction_pair,actual_complex_frequency_wedge_pair,
    actual_complex_frequency_wedge_pair,actual_complex_frequency_contraction_pair,actual_complex_exterior_pair_sub]
  change (((actualFrequencySquare ξ)⁻¹:ℝ):ℂ) •
    actualComplexExteriorPair
      (actualFrequencyWedge ξ (actualFrequencyContraction ξ u)-actualFrequencyContraction ξ (actualFrequencyWedge ξ u))
      (actualFrequencyWedge ξ (actualFrequencyContraction ξ v)-actualFrequencyContraction ξ (actualFrequencyWedge ξ v))=_
  rw [actual_complex_exterior_pair_real_smul]
  rfl

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "N" => ((n+1:ℕ):ℝ)
local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

theorem literal_complex_euclidean_Hodge_potential_sharp_upper
    (P : ActualEuclideanC2Potential I W)
    (R C E D H p : ℝ) (hR : 1≤R) (hC : 0≤C) (hE : 0≤E) (hD : 0≤D) (hH : 0≤H) (hp : 2<p)
    (hF : ∀ x,R≤‖x‖→‖(actualCARExactPrimitive actualComplexRealWedge P).value x‖≤C*‖x‖^(1-N))
    (hG : ∀ x,R≤‖x‖→‖(actualCARCoexactPrimitive actualComplexRealWedge P).value x‖≤E*‖x‖^(1-N))
    (hX : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous actualComplexRealWedge
      (actualCARExactPrimitive actualComplexRealWedge P) x‖≤D*‖x‖^(-N))
    (hY : ∀ x,R≤‖x‖→‖actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint)
      (actualCARCoexactPrimitive actualComplexRealWedge P) x‖≤H*‖x‖^(-N)) :
    let X := actualEuclideanExteriorContinuous actualComplexRealWedge (actualCARExactPrimitive actualComplexRealWedge P)
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualComplexRealWedge j).adjoint) (actualCARCoexactPrimitive actualComplexRealWedge P)
    (∫ x,‖X x-Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖actualCARNegativeLaplacian P x‖^p)^(1/p) := by
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩
  exact literal_euclidean_CAR_hodge_potential_sharp_upper actualComplexRealWedge actual_complex_real_CAR
    actual_complex_real_anticommutation P R C E D H p hR hC hE hD hH hp hF hG hX hY

#print axioms IwaniecMartin.actual_complex_frequency_wedge_pair
#print axioms IwaniecMartin.actual_complex_frequency_contraction_pair
#print axioms IwaniecMartin.actual_literal_complex_Hodge_symbol_eq
#print axioms IwaniecMartin.literal_complex_euclidean_Hodge_potential_sharp_upper
end IwaniecMartin
