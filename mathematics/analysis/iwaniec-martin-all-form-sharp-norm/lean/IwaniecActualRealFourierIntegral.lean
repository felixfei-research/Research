import IwaniecActualCoordinateFourierInversion
/-! Identification of the real compact primitive witness with the actual
complex Hilbert Fourier integral, including the single zero frequency. -/
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped FourierTransform RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "V" => ActualComplexExteriorSpace d

def actualRealExteriorEmbed (u : U) : V := actualComplexExteriorPair u 0

theorem actual_real_exterior_embed_apply (u : U) (S : Finset d) :
    actualRealExteriorEmbed u S=(u S:ℂ) := by
  change (u S:ℂ)+Complex.I*((0:U) S:ℂ)=_
  simp

theorem actual_real_exterior_embed_continuous : Continuous (actualRealExteriorEmbed (n:=n)) := by
  change Continuous (fun u : U=>WithLp.toLp 2 (fun S : Finset d=>(u S:ℂ)+Complex.I*((0:U) S:ℂ)))
  apply (PiLp.continuous_toLp 2 (fun _ : Finset d=>ℂ)).comp
  apply continuous_pi
  intro S
  exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj S).continuous).add continuous_const

theorem actual_real_exterior_embed_norm (u : U) : ‖actualRealExteriorEmbed u‖=‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actualRealExteriorEmbed,actual_complex_exterior_pair_norm_square,norm_zero,zero_pow (by decide),add_zero]

theorem actual_real_exterior_Fourier_integral (F : (d→ℝ)→U) (hF : Continuous F)
    (hI : Integrable F) (ξ : d→ℝ) :
    actualCoordinateFourier (fun x=>actualRealExteriorEmbed (F x)) ξ=actualComplexFourierExterior F ξ := by
  have hI' : Integrable (fun x=>actualRealExteriorEmbed (F x)) := by
    apply hI.norm.mono' (actual_real_exterior_embed_continuous.comp hF).aestronglyMeasurable
    filter_upwards [] with x
    change ‖actualRealExteriorEmbed (F x)‖ ≤ ‖F x‖
    rw [actual_real_exterior_embed_norm]
  have hC : Continuous (fun x : d→ℝ=>Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (actual_Fourier_phase_continuous ξ)).neg.mul continuous_const)
  have hJ : Integrable (fun x : d→ℝ=>Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I) • actualRealExteriorEmbed (F x)) := by
    apply hI'.norm.mono' (hC.aestronglyMeasurable.smul hI'.aestronglyMeasurable)
    filter_upwards [] with x
    rw [norm_smul,Complex.norm_exp]
    simp [Complex.mul_re]
  apply PiLp.ext
  intro S
  let L : V→L[ℂ]ℂ := EuclideanSpace.proj S
  have h := L.integral_comp_comm hJ
  change (∫ x,L (Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I) • actualRealExteriorEmbed (F x)))=
    actualCoordinateFourier (fun x=>actualRealExteriorEmbed (F x)) ξ S at h
  rw [←h]
  change (∫ x,L (Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I) • actualRealExteriorEmbed (F x)))=
    actualComplexFourierCoefficient F ξ S
  unfold actualComplexFourierCoefficient
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_smul]
  change Complex.exp (-↑(actualFourierPhase ξ x)*Complex.I)*actualRealExteriorEmbed (F x) S=_
  rw [actual_real_exterior_embed_apply]

theorem actual_complex_Hodge_symbol_zero (ξ : d→ℝ) :
    actualComplexHodgeSymbol ξ (0:V)=0 := by
  unfold actualComplexHodgeSymbol
  have hr : actualComplexExteriorReal (0:V)=0 := by
    apply PiLp.ext
    intro S
    change ((0:V) S).re=(0:U) S
    simp
  have hi : actualComplexExteriorImag (0:V)=0 := by
    apply PiLp.ext
    intro S
    change ((0:V) S).im=(0:U) S
    simp
  rw [hr,hi]
  simp only [map_zero]
  apply PiLp.ext
  intro S
  change ((0:U) S:ℂ)+Complex.I*((0:U) S:ℂ)=(0:V) S
  simp

theorem actual_real_compact_Fourier_Hodge_all_frequencies
    (F G : ActualEuclideanC1Test d U)
    (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F.value) (hG : ActualCubeSupport c G.value)
    (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j))
    (ξ : d→ℝ) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    actualComplexHodgeSymbol ξ (actualCoordinateFourier (fun x=>actualRealExteriorEmbed (X x+Y x)) ξ)=
      actualCoordinateFourier (fun x=>actualRealExteriorEmbed (X x-Y x)) ξ := by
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
  have hI (Z : C(d→ℝ,U)) (hZ : ActualCubeSupport c Z) : Integrable Z := by
    have h := actual_cube_support_weight_integrable Z (fun _=>1) c hc hZ continuous_const
    simpa using h
  change actualComplexHodgeSymbol ξ (actualCoordinateFourier (fun x=>actualRealExteriorEmbed ((X+Y) x)) ξ)=
    actualCoordinateFourier (fun x=>actualRealExteriorEmbed ((X-Y) x)) ξ
  rw [actual_real_exterior_Fourier_integral (X+Y) (X+Y).continuous (hI _ hP),
    actual_real_exterior_Fourier_integral (X-Y) (X-Y).continuous (hI _ hM)]
  by_cases hξ : ξ=0
  · subst ξ
    obtain ⟨hXC,hXS⟩ := actual_Fourier_exterior_derivative_apply F actualExteriorWedge 0 c hc hF hFj
    obtain ⟨hYC,hYS⟩ := actual_Fourier_exterior_derivative_apply G (fun j=>(actualExteriorWedge j).adjoint) 0 c hc hG hGj
    change actualFourierCos X 0 = _ at hXC
    change actualFourierSin X 0 = _ at hXS
    change actualFourierCos Y 0 = _ at hYC
    change actualFourierSin Y 0 = _ at hYS
    simp at hXC hXS hYC hYS
    obtain ⟨h1,h2,h3,h4⟩ := actual_Fourier_add_sub X Y 0 c hc hX hY
    change actualFourierCos (X+Y) 0 = _ at h1
    change actualFourierCos (X-Y) 0 = _ at h2
    change actualFourierSin (X+Y) 0 = _ at h3
    change actualFourierSin (X-Y) 0 = _ at h4
    rw [hXC,hYC,add_zero] at h1
    rw [hXC,hYC,sub_self] at h2
    rw [hXS,hYS,add_zero] at h3
    rw [hXS,hYS,sub_self] at h4
    have h0 : actualComplexExteriorPair (0:U) 0=0 := by
      apply PiLp.ext
      intro S
      change ((0:U) S:ℂ)+Complex.I*((0:U) S:ℂ)=(0:V) S
      simp
    rw [actual_complex_FourierExterior_pair (X+Y) 0 c hc hP,actual_complex_FourierExterior_pair (X-Y) 0 c hc hM,
      h1,h2,h3,h4,neg_zero,h0,actual_complex_Hodge_symbol_zero]
  · exact actual_complex_Fourier_Hodge_action F G ξ hξ c hc hF hG hFj hGj

#print axioms IwaniecMartin.actual_real_exterior_embed_norm
#print axioms IwaniecMartin.actual_real_exterior_Fourier_integral
#print axioms IwaniecMartin.actual_complex_Hodge_symbol_zero
#print axioms IwaniecMartin.actual_real_compact_Fourier_Hodge_all_frequencies
end IwaniecMartin
