import IwaniecActualFourierTests

/-! The actual periodic C¹ tests contain real and imaginary Fourier
characters times arbitrary fixed vectors. Fourier uniqueness therefore
turns vanishing cutoff pairings into almost-everywhere vanishing of
the actual residual in finite-dimensional coefficient spaces. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Complex UnitAddTorus
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
local notation "μ" => actualTorusHaar d

def actualFourierHaar (d : Type*) [Fintype d] : Measure (ActualTorus d) :=
  Measure.pi (fun _=> (AddCircle.haarAddCircle : Measure UnitAddCircle))

theorem actualTorusHaar_eq_FourierHaar :
    μ=actualFourierHaar d := by
  unfold actualTorusHaar actualFourierHaar
  congr 1
  funext j
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  norm_num

theorem actual_fourier_scalar_uniqueness (f : ActualTorus d→ℂ)
    (hf : MemLp f 2 μ) (hZero : ∀ k : d→ℤ,(∫ q,mFourier k q*f q ∂μ)=0) :
    f=ᵐ[μ] 0 := by
  have hμ : μ=actualFourierHaar d := actualTorusHaar_eq_FourierHaar (d:=d)
  have hf' : MemLp f 2 (actualFourierHaar d) := hμ ▸ hf
  let F : Lp ℂ 2 (actualFourierHaar d) := hf'.toLp f
  have hcoeff (k : d→ℤ) : (mFourierBasis (d:=d)).repr F k=0 := by
    rw [mFourierBasis_repr]
    change (∫ q,mFourier (-k) q • F q ∂(actualFourierHaar d))=0
    have hre : (F:ActualTorus d→ℂ)=ᵐ[actualFourierHaar d] f := hf'.coeFn_toLp
    calc
      _ = ∫ q,mFourier (-k) q*f q ∂(actualFourierHaar d) := by
        apply integral_congr_ae
        filter_upwards [hre] with q hq
        rw [hq,smul_eq_mul]
      _ = _ := by rw [←hμ]; exact hZero (-k)
  have hF0 : F=0 := by
    apply (mFourierBasis (d:=d)).repr.injective
    ext k
    rw [map_zero]
    exact hcoeff k
  have hrep := hf'.coeFn_toLp
  change (F:ActualTorus d→ℂ)=ᵐ[actualFourierHaar d] f at hrep
  rw [hF0] at hrep
  rw [hμ]
  exact hrep.symm.trans (Lp.coeFn_zero ℂ 2 (actualFourierHaar d))

theorem actual_cutoff_scalar_projection_zero
    (S : ℝ) (h : H2 μ U) (z : H2 μ E)
    (hPair : ∀ φ : ActualTorusC1Test d U,
      (∫ q,⟪h q,actualSlackCutoff S (z q) • φ.value q⟫ ∂μ)=0)
    (v : U) : ∀ᵐ q ∂μ,actualSlackCutoff S (z q)*⟪h q,v⟫=0 := by
  let g (q : ActualTorus d) : ℝ := actualSlackCutoff S (z q)*⟪h q,v⟫
  let f (q : ActualTorus d) : ℂ := (g q:ℂ)
  have hχ : Continuous (actualSlackCutoff S : E→ℝ) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.pow 2))
  have hgMeas : AEStronglyMeasurable g μ :=
    (hχ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z)).mul ((Lp.aestronglyMeasurable h).inner_const (c:=v))
  have hfMeas : AEStronglyMeasurable f μ := Complex.continuous_ofReal.comp_aestronglyMeasurable hgMeas
  have hfBound : ∀ᵐ q ∂μ,‖f q‖≤‖v‖*‖h q‖ := by
    filter_upwards [] with q
    unfold f g actualSlackCutoff
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc
      _ ≤ |⟪h q,v⟫| := mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
      _ ≤ ‖h q‖*‖v‖ := abs_real_inner_le_norm _ _
      _ = _ := mul_comm _ _
  have hfLp : MemLp f 2 μ := (Lp.memLp h).of_le_mul hfMeas hfBound
  have hfI : Integrable f μ := memLp_one_iff_integrable.mp (hfLp.mono_exponent (by norm_num))
  have hfCoeff (k : d→ℤ) : (∫ q,mFourier k q*f q ∂μ)=0 := by
    have hI : Integrable (fun q=>mFourier k q*f q) μ := by
      apply hfI.norm.mono' ((mFourier k).continuous.aestronglyMeasurable.mul hfMeas)
      filter_upwards [] with q
      change ‖mFourier k q*f q‖≤‖f q‖
      rw [norm_mul]
      have hb : ‖mFourier k q‖≤1 := by
        exact (ContinuousMap.norm_coe_le_norm (mFourier k) q).trans_eq (mFourier_norm (n:=k))
      exact mul_le_of_le_one_left (norm_nonneg _) hb
    have hr := hPair (actualFourierRealTest k v)
    have hi := hPair (actualFourierImagTest k v)
    apply Complex.ext
    · change RCLike.re (∫ q,mFourier k q*f q ∂μ)=0
      rw [←integral_re hI]
      change (∫ q,(mFourier k q*f q).re ∂μ)=0
      calc
        _ = ∫ q,⟪h q,actualSlackCutoff S (z q) • (actualFourierRealTest k v).value q⟫ ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with q
          change (mFourier k q*f q).re=⟪h q,actualSlackCutoff S (z q) • (mFourier k q).re • v⟫
          rw [Complex.mul_re,inner_smul_right,inner_smul_right]
          simp [f,g]
          ring
        _ = 0 := hr
    · change RCLike.im (∫ q,mFourier k q*f q ∂μ)=0
      rw [←integral_im hI]
      change (∫ q,(mFourier k q*f q).im ∂μ)=0
      calc
        _ = ∫ q,⟪h q,actualSlackCutoff S (z q) • (actualFourierImagTest k v).value q⟫ ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with q
          change (mFourier k q*f q).im=⟪h q,actualSlackCutoff S (z q) • (mFourier k q).im • v⟫
          rw [Complex.mul_im,inner_smul_right,inner_smul_right]
          simp [f,g]
          ring
        _ = 0 := hi
  have hfZero := actual_fourier_scalar_uniqueness f hfLp hfCoeff
  filter_upwards [hfZero] with q hq
  change (g q:ℂ)=0 at hq
  exact_mod_cast hq

theorem actual_cutoff_residual_zero_on_slack [FiniteDimensional ℝ U] (S : ℝ)
    (h : H2 μ U) (z : H2 μ E)
    (hPair : ∀ φ : ActualTorusC1Test d U,
      (∫ q,⟪h q,actualSlackCutoff S (z q) • φ.value q⟫ ∂μ)=0) :
    ∀ᵐ q ∂μ,‖z q‖<S→h q=0 := by
  let b := Module.finBasis ℝ U
  have hB : ∀ᵐ q ∂μ,∀ i,actualSlackCutoff S (z q)*⟪h q,b i⟫=0 :=
    ae_all_iff.mpr (fun i=>actual_cutoff_scalar_projection_zero S h z hPair (b i))
  filter_upwards [hB] with q hq
  intro hz
  have hχ := actualSlackCutoff_pos S (z q) hz
  have he (i) : ⟪h q,b i⟫=0 := (mul_eq_zero.mp (hq i)).resolve_left hχ.ne'
  have hSelf : ⟪h q,h q⟫=0 := calc
    _ = ⟪h q,∑ i,(b.repr (h q)) i • b i⟫ := congrArg (fun u=>⟪h q,u⟫) (b.sum_repr (h q)).symm
    _ = 0 := by simp only [inner_sum,real_inner_smul_right,he,mul_zero,Finset.sum_const_zero]
  rw [real_inner_self_eq_norm_sq] at hSelf
  exact norm_eq_zero.mp (by nlinarith only [hSelf])

#print axioms IwaniecMartin.actualTorusHaar_eq_FourierHaar
#print axioms IwaniecMartin.actual_fourier_scalar_uniqueness
#print axioms IwaniecMartin.actual_cutoff_scalar_projection_zero
#print axioms IwaniecMartin.actual_cutoff_residual_zero_on_slack
end IwaniecMartin

