import IwaniecActualComplexFourierCoefficient

/-! Complex coefficient model of the real frequency symbol.
The complex Fourier exponential coefficient of a real exterior field is
literally its cosine part minus i times its sine part, and the actual
complex extension of the Hodge symbol acts on both parts. -/
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]

abbrev ActualComplexExteriorSpace (d : Type*) [Fintype d] := EuclideanSpace ℂ (Finset d)

def actualComplexExteriorPair (a b : ActualExteriorSpace d) : ActualComplexExteriorSpace d :=
  WithLp.toLp 2 (fun S=>((a S:ℂ)+Complex.I*(b S:ℂ)))

def actualComplexExteriorReal (z : ActualComplexExteriorSpace d) : ActualExteriorSpace d :=
  WithLp.toLp 2 (fun S=>(z S).re)

def actualComplexExteriorImag (z : ActualComplexExteriorSpace d) : ActualExteriorSpace d :=
  WithLp.toLp 2 (fun S=>(z S).im)

theorem actual_complex_exterior_pair_real (a b : ActualExteriorSpace d) :
    actualComplexExteriorReal (actualComplexExteriorPair a b)=a := by
  apply PiLp.ext
  intro S
  change (((a S:ℂ)+Complex.I*(b S:ℂ))).re=a S
  simp [Complex.mul_re]

theorem actual_complex_exterior_pair_imag (a b : ActualExteriorSpace d) :
    actualComplexExteriorImag (actualComplexExteriorPair a b)=b := by
  apply PiLp.ext
  intro S
  change (((a S:ℂ)+Complex.I*(b S:ℂ))).im=b S
  simp [Complex.mul_im]

theorem actual_complex_exterior_pair_reconstruct (z : ActualComplexExteriorSpace d) :
    actualComplexExteriorPair (actualComplexExteriorReal z) (actualComplexExteriorImag z)=z := by
  apply PiLp.ext
  intro S
  change (((z S).re:ℂ)+Complex.I*((z S).im:ℂ))=z S
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem actual_complex_exterior_pair_norm_square (a b : ActualExteriorSpace d) :
    ‖actualComplexExteriorPair a b‖^2=‖a‖^2+‖b‖^2 := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq a,EuclideanSpace.norm_eq b,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [Complex.sq_norm,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  change (((a S:ℂ)+Complex.I*(b S:ℂ))).re*(((a S:ℂ)+Complex.I*(b S:ℂ))).re+
    (((a S:ℂ)+Complex.I*(b S:ℂ))).im*(((a S:ℂ)+Complex.I*(b S:ℂ))).im=_
  simp [Complex.mul_re,Complex.mul_im,pow_two]

def actualComplexHodgeSymbol (ξ : d→ℝ) (z : ActualComplexExteriorSpace d) : ActualComplexExteriorSpace d :=
  actualComplexExteriorPair (actualHodgeReflectionSymbol ξ (actualComplexExteriorReal z))
    (actualHodgeReflectionSymbol ξ (actualComplexExteriorImag z))

theorem actual_complex_Hodge_symbol_pair (ξ : d→ℝ) (a b : ActualExteriorSpace d) :
    actualComplexHodgeSymbol ξ (actualComplexExteriorPair a b)=
      actualComplexExteriorPair (actualHodgeReflectionSymbol ξ a) (actualHodgeReflectionSymbol ξ b) := by
  simp [actualComplexHodgeSymbol,actual_complex_exterior_pair_real,actual_complex_exterior_pair_imag]

theorem actual_complex_Hodge_symbol_norm (ξ : d→ℝ) (hξ : ξ≠0) (z : ActualComplexExteriorSpace d) :
    ‖actualComplexHodgeSymbol ξ z‖=‖z‖ := by
  have h : ‖actualComplexHodgeSymbol ξ z‖^2=‖z‖^2 := by
    rw [actualComplexHodgeSymbol,actual_complex_exterior_pair_norm_square,actual_Hodge_symbol_norm ξ hξ,
      actual_Hodge_symbol_norm ξ hξ,←actual_complex_exterior_pair_norm_square,
      actual_complex_exterior_pair_reconstruct]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem actual_complex_Hodge_symbol_involution (ξ : d→ℝ) (hξ : ξ≠0) (z : ActualComplexExteriorSpace d) :
    actualComplexHodgeSymbol ξ (actualComplexHodgeSymbol ξ z)=z := by
  unfold actualComplexHodgeSymbol
  rw [actual_complex_exterior_pair_real,actual_complex_exterior_pair_imag,
    actual_Hodge_symbol_involution ξ hξ,actual_Hodge_symbol_involution ξ hξ,
    actual_complex_exterior_pair_reconstruct]

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "U" => ActualExteriorSpace I

def actualComplexFourierExterior (F : (I→ℝ)→U) (ξ : I→ℝ) : ActualComplexExteriorSpace I :=
  WithLp.toLp 2 (fun S=>actualComplexFourierCoefficient F ξ S)

theorem actual_complex_FourierExterior_pair
    (F : C(I→ℝ,U)) (ξ : I→ℝ) (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F) :
    actualComplexFourierExterior F ξ=actualComplexExteriorPair (actualFourierCos F ξ) (-actualFourierSin F ξ) := by
  apply PiLp.ext
  intro S
  change actualComplexFourierCoefficient F ξ S=
    (actualFourierCos F ξ S:ℂ)+Complex.I*((-actualFourierSin F ξ) S:ℂ)
  rw [actual_complex_Fourier_cos_sin F ξ c hc hF S,PiLp.neg_apply,Complex.ofReal_neg,mul_neg,←sub_eq_add_neg]

theorem actual_complex_Fourier_Hodge_action
    (F G : ActualEuclideanC1Test I U) (ξ : I→ℝ) (hξ : ξ≠0)
    (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F.value) (hG : ActualCubeSupport c G.value)
    (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j)) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    actualComplexHodgeSymbol ξ (actualComplexFourierExterior (fun x=>X x+Y x) ξ)=
      actualComplexFourierExterior (fun x=>X x-Y x) ξ := by
  dsimp only
  let X := actualEuclideanExteriorContinuous actualExteriorWedge F
  let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
  have hX := actual_euclidean_exterior_support actualExteriorWedge F c hFj
  have hY := actual_euclidean_exterior_support (fun j=>(actualExteriorWedge j).adjoint) G c hGj
  have hP : ActualCubeSupport c (X+Y) := fun x hx=>by
    change X x+Y x=0
    rw [hX x hx,hY x hx,add_zero]
  have hM : ActualCubeSupport c (X-Y) := fun x hx=>by
    change X x-Y x=0
    rw [hX x hx,hY x hx,sub_self]
  change actualComplexHodgeSymbol ξ (actualComplexFourierExterior (⇑(X+Y)) ξ)=actualComplexFourierExterior (⇑(X-Y)) ξ
  rw [actual_complex_FourierExterior_pair (X+Y) ξ c hc hP,actual_complex_FourierExterior_pair (X-Y) ξ c hc hM,
    actual_complex_Hodge_symbol_pair,map_neg]
  obtain ⟨hC,hS⟩ := actual_Fourier_Hodge_action_on_compact_primitives F G ξ hξ c hc hF hG hFj hGj
  change actualHodgeReflectionSymbol ξ (actualFourierCos (⇑(X+Y)) ξ)=actualFourierCos (⇑(X-Y)) ξ at hC
  change actualHodgeReflectionSymbol ξ (actualFourierSin (⇑(X+Y)) ξ)=actualFourierSin (⇑(X-Y)) ξ at hS
  rw [hC,hS]

#print axioms IwaniecMartin.actual_complex_exterior_pair_reconstruct
#print axioms IwaniecMartin.actual_complex_exterior_pair_norm_square
#print axioms IwaniecMartin.actual_complex_Hodge_symbol_norm
#print axioms IwaniecMartin.actual_complex_Hodge_symbol_involution
#print axioms IwaniecMartin.actual_complex_FourierExterior_pair
#print axioms IwaniecMartin.actual_complex_Fourier_Hodge_action
end IwaniecMartin
