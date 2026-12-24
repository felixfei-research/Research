import IwaniecActualFourierCenteredLimits

/-! The actual real/imaginary Fourier test vectors are total in the
finite-dimensional-coefficient Haar L² space. Orthogonality to d of
every genuine Fourier mode therefore yields the coclosed derivative
identity for the actual Hilbert gauge after strong derivative limits. -/
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Complex UnitAddTorus
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem actual_fourier_modes_total [FiniteDimensional ℝ U] (h : H2 μ U)
    (hr : ∀ k : d→ℤ,∀ v : U,⟪h,actualWeakTestValue (actualFourierRealTest k v)⟫=0)
    (hi : ∀ k : d→ℤ,∀ v : U,⟪h,actualWeakTestValue (actualFourierImagTest k v)⟫=0) :
    h=0 := by
  have hProj (v : U) : ∀ᵐ q ∂μ,⟪h q,v⟫=0 := by
    let f (q : ActualTorus d) : ℂ := ((inner ℝ (h q) v):ℂ)
    have hfMeas : AEStronglyMeasurable f μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable h).inner_const (c:=v))
    have hfBound : ∀ᵐ q ∂μ,‖f q‖≤‖v‖*‖h q‖ := by
      filter_upwards [] with q
      unfold f
      rw [Complex.norm_real,Real.norm_eq_abs,mul_comm]
      exact abs_real_inner_le_norm _ _
    have hfLp : MemLp f 2 μ := (Lp.memLp h).of_le_mul hfMeas hfBound
    have hfI : Integrable f μ := memLp_one_iff_integrable.mp (hfLp.mono_exponent (by norm_num))
    have hfCoeff (k : d→ℤ) : (∫ q,mFourier k q*f q ∂μ)=0 := by
      have hI : Integrable (fun q=>mFourier k q*f q) μ := by
        apply hfI.norm.mono' ((mFourier k).continuous.aestronglyMeasurable.mul hfMeas)
        filter_upwards [] with q
        change ‖mFourier k q*f q‖≤‖f q‖
        rw [norm_mul]
        have hb : ‖mFourier k q‖≤1 := (ContinuousMap.norm_coe_le_norm (mFourier k) q).trans_eq (mFourier_norm (n:=k))
        exact mul_le_of_le_one_left (norm_nonneg _) hb
      apply Complex.ext
      · change RCLike.re (∫ q,mFourier k q*f q ∂μ)=0
        rw [←integral_re hI]
        have hzr := hr k v
        rw [L2.inner_def] at hzr
        change (∫ q,(mFourier k q*f q).re ∂μ)=0
        rw [←hzr]
        apply integral_congr_ae
        have he : (actualWeakTestValue (actualFourierRealTest k v):ActualTorus d→U)=ᵐ[μ]
          (actualFourierRealTest k v).value := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ _
        filter_upwards [he] with q hq
        rw [hq]
        change (mFourier k q*f q).re=⟪h q,(mFourier k q).re • v⟫
        simp [f,Complex.mul_re,real_inner_smul_right,mul_comm]
      · change RCLike.im (∫ q,mFourier k q*f q ∂μ)=0
        rw [←integral_im hI]
        have hzi := hi k v
        rw [L2.inner_def] at hzi
        change (∫ q,(mFourier k q*f q).im ∂μ)=0
        rw [←hzi]
        apply integral_congr_ae
        have he : (actualWeakTestValue (actualFourierImagTest k v):ActualTorus d→U)=ᵐ[μ]
          (actualFourierImagTest k v).value := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ _
        filter_upwards [he] with q hq
        rw [hq]
        change (mFourier k q*f q).im=⟪h q,(mFourier k q).im • v⟫
        simp [f,Complex.mul_im,real_inner_smul_right,mul_comm]
    have hfZero := actual_fourier_scalar_uniqueness f hfLp hfCoeff
    filter_upwards [hfZero] with q hq
    change ((inner ℝ (h q) v):ℂ)=0 at hq
    exact_mod_cast hq
  let b := Module.finBasis ℝ U
  have hb : ∀ᵐ q ∂μ,∀ i,⟪h q,b i⟫=0 := ae_all_iff.mpr (fun i=>hProj (b i))
  apply Lp.ext
  filter_upwards [hb,Lp.coeFn_zero U 2 μ] with q hq hz
  rw [hz]
  have hSelf : ⟪h q,h q⟫=0 := calc
    _ = ⟪h q,∑ i,(b.repr (h q)) i • b i⟫ := congrArg (fun u=>⟪h q,u⟫) (b.sum_repr (h q)).symm
    _ = 0 := by simp only [inner_sum,real_inner_smul_right,hq,mul_zero,Finset.sum_const_zero]
  rw [real_inner_self_eq_norm_sq] at hSelf
  exact norm_eq_zero.mp (by nlinarith only [hSelf])

theorem actualL2Coefficient_continuous (B : U→L[ℝ]U) (f : C(ActualTorus d,U)) :
    actualL2Coefficient B (torusContinuousL2 f)=
      torusContinuousL2 ⟨fun q=>B (f q),B.continuous.comp f.continuous⟩ := by
  apply Lp.ext
  filter_upwards [actualL2Coefficient_rep B (torusContinuousL2 f),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (⟨fun q=>B (f q),B.continuous.comp f.continuous⟩ : C(ActualTorus d,U))] with q h1 h2 h3
  change torusContinuousL2 f q=f q at h2
  change torusContinuousL2 (⟨fun q=>B (f q),B.continuous.comp f.continuous⟩ : C(ActualTorus d,U)) q=B (f q) at h3
  rw [h1,h2,h3]

theorem actualExteriorContinuous_L2_sum (B : d→U→L[ℝ]U) (φ : ActualTorusC1Test d U) :
    (∑ j,actualL2Coefficient (B j) (torusContinuousL2 (φ.jet j)))=
      torusContinuousL2 (actualExteriorContinuous B φ) := by
  simp_rw [actualL2Coefficient_continuous,←map_sum]
  congr 1
  ext q
  simp [actualExteriorContinuous,ContinuousMap.sum_apply]

theorem actual_gauge_fourier_jet_orthogonality (B : d→U→L[ℝ]U)
    (hB : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (u : H2 μ U) (hu : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) u=u)
    (k : d→ℤ) (v : U) :
    ⟪u,torusContinuousL2 (actualExteriorContinuous B (actualFourierRealTest k v))⟫=0 ∧
    ⟪u,torusContinuousL2 (actualExteriorContinuous B (actualFourierImagTest k v))⟫=0 := by
  have ho := weakGaugePi_mem μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) u
  rw [hu,Submodule.mem_orthogonal] at ho
  constructor
  · rw [real_inner_comm]
    exact ho _ (actualFourier_real_exterior_kernel B hB k v)
  · rw [real_inner_comm]
    exact ho _ (actualFourier_imag_exterior_kernel B hB k v)

theorem actual_centered_weak_adjoint_limit (B : d→U→L[ℝ]U)
    (u : H2 μ U) (Du : d→H2 μ U) (φ : ActualTorusC1Test d U) (ts : ℕ→ℝ)
    (hu : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u)
      atTop (𝓝 (Du j)))
    (hv : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k)
      (actualWeakTestValue φ)) atTop (𝓝 (torusContinuousL2 (φ.jet j)))) :
    ⟪∑ j,actualL2Coefficient (B j).adjoint (Du j),actualWeakTestValue φ⟫ =
      -⟪u,torusContinuousL2 (actualExteriorContinuous B φ)⟫ := by
  rw [←actualExteriorContinuous_L2_sum,inner_sum, sum_inner,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [actualL2Coefficient_adj,ContinuousLinearMap.adjoint_adjoint]
  have hu' : Tendsto (fun k=>⟪actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u,
    actualL2Coefficient (B j) (actualWeakTestValue φ)⟫) atTop
    (𝓝 ⟪Du j,actualL2Coefficient (B j) (actualWeakTestValue φ)⟫) :=
      (hu j).inner tendsto_const_nhds
  have hv' : Tendsto (fun k=> -⟪u,actualL2Coefficient (B j)
      (actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) (actualWeakTestValue φ))⟫) atTop
    (𝓝 (-⟪u,actualL2Coefficient (B j) (torusContinuousL2 (φ.jet j))⟫)) :=
      (tendsto_const_nhds.inner (((actualL2Coefficient («d»:=d) (B j)).continuous.tendsto _).comp (hv j))).neg
  apply tendsto_nhds_unique hu'
  apply hv'.congr'
  filter_upwards [] with k
  rw [actualCenteredDifference_skew,actualCenteredDifference_coefficient]

theorem actual_gauge_coclosed_from_centered_limits [FiniteDimensional ℝ U]
    (B : d→U→L[ℝ]U) (hB : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (u : H2 μ U) (Du : d→H2 μ U) (ts : ℕ→ℝ)
    (hu : weakGaugePi μ (actualWeakTestAdjoint (fun j=>(B j).adjoint)) u=u)
    (ht0 : Tendsto ts atTop (𝓝 0)) (htn : ∀ k,ts k≠0)
    (hDu : ∀ j,Tendsto (fun k=>actualCenteredDifference (actualCoordinateShift j (ts k)) (ts k) u)
      atTop (𝓝 (Du j))) :
    (∑ j,actualL2Coefficient (B j).adjoint (Du j))=0 := by
  apply actual_fourier_modes_total
  · intro k v
    rw [actual_centered_weak_adjoint_limit B u Du _ ts hDu
      (fun j=>actualFourier_real_centered_limit k v j ts ht0 htn),
      (actual_gauge_fourier_jet_orthogonality B hB u hu k v).1,neg_zero]
  · intro k v
    rw [actual_centered_weak_adjoint_limit B u Du _ ts hDu
      (fun j=>actualFourier_imag_centered_limit k v j ts ht0 htn),
      (actual_gauge_fourier_jet_orthogonality B hB u hu k v).2,neg_zero]

#print axioms IwaniecMartin.actual_fourier_modes_total
#print axioms IwaniecMartin.actualExteriorContinuous_L2_sum
#print axioms IwaniecMartin.actual_gauge_fourier_jet_orthogonality
#print axioms IwaniecMartin.actual_centered_weak_adjoint_limit
#print axioms IwaniecMartin.actual_gauge_coclosed_from_centered_limits
end IwaniecMartin
