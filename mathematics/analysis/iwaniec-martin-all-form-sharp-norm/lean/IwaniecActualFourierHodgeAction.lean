import IwaniecActualFourierCoordinateDerivative

/-! Literal multidimensional Fourier action of the actual Euclidean
compact exact/coexact primitives. Both real and sine components are
checked; the frequency symbol sends the actual plus field to the actual
minus field at every nonzero frequency. -/
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d

theorem actual_Fourier_exterior_weight_integral
    (F : ActualEuclideanC1Test d U) (B : d→U→L[ℝ]U) (w : (d→ℝ)→ℝ)
    (c : ℝ) (hc : 0≤c) (hJ : ∀ j,ActualCubeSupport c (F.jet j)) (hw : Continuous w) :
    (∫ x,w x • actualEuclideanExteriorContinuous B F x)=
      ∑ j,B j (∫ x,w x • F.jet j x) := by
  have hI (j : d) : Integrable (fun x=>w x • F.jet j x) :=
    actual_cube_support_weight_integrable (F.jet j) w c hc (hJ j) hw
  have hIB (j : d) := (B j).integrable_comp (hI j)
  change (∫ x,w x • ∑ j,B j (F.jet j x))=_
  simp_rw [Finset.smul_sum,←map_smul]
  rw [integral_finset_sum _ (fun j _=>hIB j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (B j).integral_comp_comm (hI j)

theorem actual_Fourier_exterior_derivative_apply
    (F : ActualEuclideanC1Test d U) (B : d→U→L[ℝ]U) (ξ : d→ℝ)
    (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F.value) (hJ : ∀ j,ActualCubeSupport c (F.jet j)) :
    actualFourierCos (actualEuclideanExteriorContinuous B F) ξ=
      (2*Real.pi) • ∑ j,ξ j • B j (actualFourierSin F.value ξ) ∧
    actualFourierSin (actualEuclideanExteriorContinuous B F) ξ=
      -(2*Real.pi) • ∑ j,ξ j • B j (actualFourierCos F.value ξ) := by
  have hD (j : d) := actual_Fourier_coordinate_derivative F ξ c hc hF hJ j
  have hC : Continuous (fun x : d→ℝ=>Real.cos (actualFourierPhase ξ x)) :=
    Real.continuous_cos.comp (actual_Fourier_phase_continuous ξ)
  have hS : Continuous (fun x : d→ℝ=>Real.sin (actualFourierPhase ξ x)) :=
    Real.continuous_sin.comp (actual_Fourier_phase_continuous ξ)
  constructor
  · unfold actualFourierCos
    rw [actual_Fourier_exterior_weight_integral F B _ c hc hJ hC]
    have he (j : d) : (∫ x,Real.cos (actualFourierPhase ξ x) • F.jet j x)=
        (2*Real.pi*ξ j) • actualFourierSin F.value ξ := (hD j).1
    simp_rw [he,map_smul,mul_smul,←Finset.smul_sum]
  · unfold actualFourierSin
    rw [actual_Fourier_exterior_weight_integral F B _ c hc hJ hS]
    have he (j : d) : (∫ x,Real.sin (actualFourierPhase ξ x) • F.jet j x)=
        -(2*Real.pi*ξ j) • actualFourierCos F.value ξ := (hD j).2
    simp_rw [he,map_smul,←neg_mul,mul_smul,←Finset.smul_sum]

theorem actual_Fourier_Hodge_cos_sin_primitive
    (F G : ActualEuclideanC1Test d U) (ξ : d→ℝ) (hξ : ξ≠0)
    (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F.value) (hG : ActualCubeSupport c G.value)
    (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j)) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    actualHodgeReflectionSymbol ξ (actualFourierCos X ξ+actualFourierCos Y ξ)=
      actualFourierCos X ξ-actualFourierCos Y ξ ∧
    actualHodgeReflectionSymbol ξ (actualFourierSin X ξ+actualFourierSin Y ξ)=
      actualFourierSin X ξ-actualFourierSin Y ξ := by
  dsimp only
  obtain ⟨hXC,hXS⟩ := actual_Fourier_exterior_derivative_apply F actualExteriorWedge ξ c hc hF hFj
  obtain ⟨hYC,hYS⟩ := actual_Fourier_exterior_derivative_apply G (fun j=>(actualExteriorWedge j).adjoint) ξ c hc hG hGj
  rw [←actual_frequency_wedge_apply] at hXC hXS
  rw [←actual_frequency_contraction_apply] at hYC hYS
  constructor
  · rw [hXC,hYC,map_add,map_smul,map_smul,actual_Hodge_symbol_on_exact ξ hξ,
      actual_Hodge_symbol_on_coexact ξ hξ,smul_neg,←sub_eq_add_neg]
  · rw [hXS,hYS,map_add,map_smul,map_smul,actual_Hodge_symbol_on_exact ξ hξ,
      actual_Hodge_symbol_on_coexact ξ hξ,smul_neg,←sub_eq_add_neg]

theorem actual_Fourier_add_sub
    (X Y : C(d→ℝ,U)) (ξ : d→ℝ) (c : ℝ) (hc : 0≤c)
    (hX : ActualCubeSupport c X) (hY : ActualCubeSupport c Y) :
    actualFourierCos (fun x=>X x+Y x) ξ=actualFourierCos X ξ+actualFourierCos Y ξ ∧
    actualFourierCos (fun x=>X x-Y x) ξ=actualFourierCos X ξ-actualFourierCos Y ξ ∧
    actualFourierSin (fun x=>X x+Y x) ξ=actualFourierSin X ξ+actualFourierSin Y ξ ∧
    actualFourierSin (fun x=>X x-Y x) ξ=actualFourierSin X ξ-actualFourierSin Y ξ := by
  have hC : Continuous (fun x : d→ℝ=>Real.cos (actualFourierPhase ξ x)) :=
    Real.continuous_cos.comp (actual_Fourier_phase_continuous ξ)
  have hS : Continuous (fun x : d→ℝ=>Real.sin (actualFourierPhase ξ x)) :=
    Real.continuous_sin.comp (actual_Fourier_phase_continuous ξ)
  have hCX := actual_cube_support_weight_integrable X _ c hc hX hC
  have hCY := actual_cube_support_weight_integrable Y _ c hc hY hC
  have hSX := actual_cube_support_weight_integrable X _ c hc hX hS
  have hSY := actual_cube_support_weight_integrable Y _ c hc hY hS
  unfold actualFourierCos actualFourierSin
  simp_rw [smul_add,smul_sub,integral_add hCX hCY,integral_sub hCX hCY,integral_add hSX hSY,integral_sub hSX hSY]
  simp

theorem actual_Fourier_Hodge_action_on_compact_primitives
    (F G : ActualEuclideanC1Test d U) (ξ : d→ℝ) (hξ : ξ≠0)
    (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F.value) (hG : ActualCubeSupport c G.value)
    (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j)) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    actualHodgeReflectionSymbol ξ (actualFourierCos (fun x=>X x+Y x) ξ)=
      actualFourierCos (fun x=>X x-Y x) ξ ∧
    actualHodgeReflectionSymbol ξ (actualFourierSin (fun x=>X x+Y x) ξ)=
      actualFourierSin (fun x=>X x-Y x) ξ := by
  dsimp only
  let X := actualEuclideanExteriorContinuous actualExteriorWedge F
  let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
  have hX := actual_euclidean_exterior_support actualExteriorWedge F c hFj
  have hY := actual_euclidean_exterior_support (fun j=>(actualExteriorWedge j).adjoint) G c hGj
  obtain ⟨h1,h2,h3,h4⟩ := actual_Fourier_add_sub X Y ξ c hc hX hY
  rw [h1,h2,h3,h4]
  exact actual_Fourier_Hodge_cos_sin_primitive F G ξ hξ c hc hF hG hFj hGj

#print axioms IwaniecMartin.actual_Fourier_exterior_weight_integral
#print axioms IwaniecMartin.actual_Fourier_exterior_derivative_apply
#print axioms IwaniecMartin.actual_Fourier_Hodge_cos_sin_primitive
#print axioms IwaniecMartin.actual_Fourier_add_sub
#print axioms IwaniecMartin.actual_Fourier_Hodge_action_on_compact_primitives
end IwaniecMartin
