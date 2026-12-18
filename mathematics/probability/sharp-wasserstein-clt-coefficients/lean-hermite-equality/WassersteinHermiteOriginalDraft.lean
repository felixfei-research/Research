import WassersteinHermiteSourceDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

def standardGaussianMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : Measure E :=
  gaussianMeasure E (gaussianConstant E)

def CubicTensor.HasGaussianSource (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) (U : E → E) : Prop :=
  ∀ φ, SmoothTest φ →
    (∫ x, fderiv ℝ φ x (U x) ∂standardGaussianMeasure E) =
      ∫ x, φ x*K.sourcePolynomial b x ∂standardGaussianMeasure E

def lpCost (p : ℝ) (μ : Measure E) (U : E → E) : ℝ := (momentAction p μ U)^(1/p)

def CubicTensor.IsOriginalMin (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) (p : ℝ) : Prop :=
  let V := K.hermiteField (K.traceIn b)
  let μ := standardGaussianMeasure E
  AEStronglyMeasurable V μ ∧ Integrable (fun x => ‖V x‖^p) μ ∧ K.HasGaussianSource b V ∧
    ∀ U : E → E, AEStronglyMeasurable U μ → Integrable (fun x=>‖U x‖^p) μ →
      K.HasGaussianSource b U → lpCost p μ V ≤ lpCost p μ U

theorem lpCost_mono_iff (p : ℝ) (hp : 0<p) (μ : Measure E) (V U : E → E) :
    lpCost p μ V ≤ lpCost p μ U ↔ momentAction p μ V ≤ momentAction p μ U := by
  unfold lpCost
  have hV : 0≤momentAction p μ V := integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)
  have hU : 0≤momentAction p μ U := integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.rpow_le_rpow_iff hV hU (by positivity)

set_option maxHeartbeats 400000 in
theorem test_pair_integrable {μ : Measure E} (U : E → E)
    (hU : AEStronglyMeasurable U μ) (hI : Integrable (fun x=>‖U x‖) μ)
    (φ : E → ℝ) (hφ : SmoothTest φ) :
    Integrable (fun x=>fderiv ℝ φ x (U x)) μ := by
  have hcont : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hK : HasCompactSupport (fderiv ℝ φ) := hφ.2.fderiv (𝕜:=ℝ)
  obtain ⟨M,hM⟩ := (hK.image hcont.norm).bddAbove
  have hb (x : E) : ‖fderiv ℝ φ x‖≤max 0 M := by
    by_cases hx : x∈tsupport (fderiv ℝ φ)
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_left _ _
  have hm : AEStronglyMeasurable (fun x=>fderiv ℝ φ x (U x)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hU hcont.aestronglyMeasurable
  have hg : Integrable (fun x=>max 0 M*‖U x‖) μ := hI.const_mul (max 0 M)
  refine hg.mono' hm ?_
  exact Eventually.of_forall fun x=>
    ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

set_option maxHeartbeats 1600000 in
theorem CubicTensor.standard_gaussian_original_optimal_iff [Nontrivial E]
    (p : ℝ) (hp : 2≤p) (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) :
    K.IsOriginalMin b p ↔ p=2 ∨ K.UnitCube := by
  let c := gaussianConstant E
  let μ := standardGaussianMeasure E
  let V := K.hermiteField (K.traceIn b)
  have hpos : 0<p := by linarith
  have hV : AEStronglyMeasurable V μ :=
    (K.hermiteField_smooth (K.traceIn b) (m:=1)).continuous.aestronglyMeasurable
  have hI := K.hermite_integrable c p hpos.le (K.traceIn b)
  have hSource : K.HasGaussianSource b V :=
    fun φ hφ=>K.hermite_actual_distributional_source b c φ hφ
  have testI {U : E → E} (hU : AEStronglyMeasurable U μ)
      (hU' : Integrable (fun x=>‖U x‖^p) μ) (φ : E → ℝ) (hφ : SmoothTest φ) :
      Integrable (fun x=>fderiv ℝ φ x (U x)) μ := by
    apply test_pair_integrable U hU _ φ hφ
    simpa using gaussian_moment_mul_of_norm_rpow c p 0 hp le_rfl U hU hU'
  have hOpt : K.IsOriginalMin b p ↔ IsGaussianOpt c p V := by
    constructor
    · rintro ⟨_,_,_,hall⟩ W hW hWint hdiv
      have hU := hV.add hW
      have hUint := norm_power_add_integrable p hpos.le μ V W hV hW hI hWint
      have hs : K.HasGaussianSource b (V+W) := by
        intro φ hφ
        change (∫ x, fderiv ℝ φ x (V x+W x) ∂μ)=_
        simp_rw [map_add]
        rw [integral_add (μ:=μ) (testI (U:=V) hV hI φ hφ)
          (testI (U:=W) hW hWint φ hφ) ,hSource φ hφ]
        have hd : (∫ x, fderiv ℝ φ x (W x) ∂μ)=0 := hdiv φ hφ
        rw [hd,add_zero]
      exact (lpCost_mono_iff p hpos μ V (V+W)).mp (hall (V+W) hU hUint hs)
    · intro h
      refine ⟨hV,hI,hSource,?_⟩
      intro U hU hUint hUS
      let W := U-V
      have hW : AEStronglyMeasurable W μ := hU.sub hV
      have hIneg : Integrable (fun x=>‖(-V) x‖^p) μ := by simpa using hI
      have hI' : Integrable (fun x=>‖W x‖^p) μ := by
        simpa only [W,sub_eq_add_neg,Pi.add_apply] using
          norm_power_add_integrable p hpos.le μ U (-V) hU hV.neg hUint hIneg
      have hdiv : ZeroWeightedDivergence μ W := by
        intro φ hφ
        change (∫ x, fderiv ℝ φ x (U x-V x) ∂μ)=0
        simp_rw [map_sub]
        rw [integral_sub (μ:=μ) (testI (U:=U) hU hUint φ hφ)
          (testI (U:=V) hV hI φ hφ),hUS φ hφ,hSource φ hφ,sub_self]
      have hb := h W hW hI' hdiv
      rw [show V+W=U by unfold W; abel] at hb
      exact (lpCost_mono_iff p hpos μ V U).mpr hb
  exact hOpt.trans (K.gaussian_optimizer_classification c gaussianConstant_pos p hp b)

#print axioms CubicTensor.standard_gaussian_original_optimal_iff
end WassersteinHermite
