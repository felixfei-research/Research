import IwaniecActualMollifiedC1
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The true L² Bochner average with a density is represented by the
actual Haar convolution constructed above. A measure-preserving shear
and Fubini transport the paired integrals, and the actual radius and
L¹ derivative estimates are direct. -/
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def actualKernelMeasure (ρ : C(ActualTorus d,ℝ)) : Measure (ActualTorus d) :=
  (μ).withDensity (fun q=>ENNReal.ofReal (ρ q))

theorem actual_kernel_probability (ρ : C(ActualTorus d,ℝ))
    (hnon : ∀ q,0≤ρ q) (hMass : (∫ q,ρ q ∂μ)=1) :
    IsProbabilityMeasure (actualKernelMeasure ρ) := by
  constructor
  unfold actualKernelMeasure
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,←ofReal_integral_eq_lintegral_ofReal]
  · rw [hMass,ENNReal.ofReal_one]
  · exact ρ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Eventually.of_forall hnon

theorem actual_convolution_kernel_bound (ρ : C(ActualTorus d,ℝ)) (z : H2 μ U) (R : ℝ)
    (hR : 0≤R) (hz : z∈pointRadius μ R) (q : ActualTorus d) :
    ‖actualTorusConvolution ρ z q‖≤R*(∫ r,|ρ r| ∂μ) := by
  let g (r : ActualTorus d) := R*|ρ (r-q)|
  have hgi : Integrable g μ :=
    ((continuous_const.mul (ρ.continuous.comp (continuous_id.sub continuous_const)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hb : ∀ᵐ r ∂μ,‖ρ (r-q) • z r‖≤g r := by
    filter_upwards [hz] with r hr
    change ‖z r‖≤R at hr
    rw [norm_smul,Real.norm_eq_abs]
    unfold g
    exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hInt := norm_integral_le_of_norm_le hgi hb
  change ‖actualTorusConvolution ρ z q‖≤∫ r,g r ∂μ at hInt
  have hh := (actualTorusTranslation_preserving (-q)).integral_comp' (fun r=>|ρ r|)
  have he : (∫ r,g r ∂μ)=R*(∫ r,|ρ r| ∂μ) := by
    unfold g
    rw [integral_const_mul]
    congr 1
    simpa [actualTorusTranslation,sub_eq_add_neg] using hh
  exact hInt.trans_eq he

theorem actual_mollified_kernel_jet_bound (ρ : ActualTorusC1Test d ℝ)
    (z : H2 μ U) (R : ℝ) (hR : 0≤R) (hz : z∈pointRadius μ R)
    (hnon : ∀ q,0≤ρ.value q) (hMass : (∫ q,ρ.value q ∂μ)=1) :
    (∀ q,‖(actualMollifiedC1 ρ z).value q‖≤R) ∧
      ∀ j q,‖(actualMollifiedC1 ρ z).jet j q‖≤R*(∫ r,|ρ.jet j r| ∂μ) := by
  constructor
  · intro q
    have h := actual_convolution_kernel_bound ρ.value z R hR hz q
    simp_rw [abs_of_nonneg (hnon _),hMass,mul_one] at h
    exact h
  · intro j q
    change ‖-actualTorusConvolution (ρ.jet j) z q‖≤_
    rw [norm_neg]
    exact actual_convolution_kernel_bound (ρ.jet j) z R hR hz q

theorem actual_kernel_average_withDensity (ρ : C(ActualTorus d,ℝ))
    (z : H2 μ U) (hnon : ∀ q,0≤ρ q) :
    actualPeriodicAverage (actualKernelMeasure ρ) z = ∫ y,ρ y • actualTorusShift y z ∂μ := by
  unfold actualPeriodicAverage actualKernelMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun q=>ENNReal.ofReal (ρ q))
    (ENNReal.measurable_ofReal.comp ρ.continuous.measurable) (Eventually.of_forall (fun q=>ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hnon _)]

theorem actual_torus_shear_preserving :
    MeasurePreserving (fun p : ActualTorus d×ActualTorus d=>(p.1,p.1+p.2)) ((μ).prod μ) ((μ).prod μ) := by
  apply MeasurePreserving.skew_product (g:=fun x y : ActualTorus d=>x+y) (MeasurePreserving.id μ)
    (measurable_fst.add measurable_snd)
  apply Eventually.of_forall
  intro q
  convert (actualTorusTranslation_preserving q).map_eq using 1
  congr 1
  funext r
  exact add_comm _ _

theorem actual_convolution_pairing_average [FiniteDimensional ℝ U] (ρ : C(ActualTorus d,ℝ))
    (z : H2 μ U) (hnon : ∀ q,0≤ρ q) (hMass : (∫ q,ρ q ∂μ)=1)
    (φ : C(ActualTorus d,U)) :
    ⟪torusContinuousL2 φ,torusContinuousL2 (actualTorusConvolution ρ z)⟫ =
      ⟪torusContinuousL2 φ,actualPeriodicAverage (actualKernelMeasure ρ) z⟫ := by
  let f (p : ActualTorus d×ActualTorus d) := ρ (p.2-p.1)*⟪φ p.1,z p.2⟫
  have hz : Integrable (z:ActualTorus d→U) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp z).mono_exponent (by norm_num))
  have hzm : AEStronglyMeasurable (fun p : ActualTorus d×ActualTorus d=>z p.2) ((μ).prod μ) :=
    hz.comp_snd μ |>.aestronglyMeasurable
  have hFi : Integrable f ((μ).prod μ) := by
    have hdom : Integrable (fun p : ActualTorus d×ActualTorus d=> (‖ρ‖*‖φ‖)*‖z p.2‖) ((μ).prod μ) :=
      (hz.norm.const_mul (‖ρ‖*‖φ‖)).comp_snd μ
    apply hdom.mono'
      ((ρ.continuous.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
        (((φ.continuous.comp continuous_fst).aestronglyMeasurable).inner hzm))
    filter_upwards [] with p
    change ‖ρ (p.2-p.1)*⟪φ p.1,z p.2⟫‖≤_
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hI := (abs_real_inner_le_norm (φ p.1) (z p.2)).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm φ p.1) (norm_nonneg _))
    have hh := mul_le_mul (ContinuousMap.norm_coe_le_norm ρ (p.2-p.1)) hI (abs_nonneg _) (norm_nonneg _)
    exact hh.trans_eq (by ring)
  let g (p : ActualTorus d×ActualTorus d) := ρ p.2*⟪φ p.1,z (p.1+p.2)⟫
  let e : ActualTorus d×ActualTorus d≃ᵐActualTorus d×ActualTorus d := MeasurableEquiv.shearAddRight (ActualTorus d)
  have he : MeasurePreserving e ((μ).prod μ) ((μ).prod μ) := actual_torus_shear_preserving
  have hfg : f ∘ e=g := by
    funext p
    change ρ ((p.1+p.2)-p.1)*⟪φ p.1,z (p.1+p.2)⟫=ρ p.2*⟪φ p.1,z (p.1+p.2)⟫
    rw [add_sub_cancel_left]
  have hGi : Integrable g ((μ).prod μ) := by
    rw [←hfg]
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hFi
  have hIeq : (∫ p,f p ∂((μ).prod μ))=∫ p,g p ∂((μ).prod μ) := by
    rw [←hfg]
    exact (he.integral_comp' f).symm
  have h1 : ⟪torusContinuousL2 φ,torusContinuousL2 (actualTorusConvolution ρ z)⟫ =
      ∫ q,∫ r,f (q,r) ∂μ ∂μ := by
    rw [actualContinuousL2_inner]
    apply integral_congr_ae
    filter_upwards [] with q
    change (innerSL ℝ (φ q)) (∫ r,ρ (r-q) • z r ∂μ)=_
    rw [←(innerSL ℝ (φ q)).integral_comp_comm (actual_torus_kernel_translate_integrable ρ z q)]
    apply integral_congr_ae
    filter_upwards [] with r
    simp [f,innerSL_apply,real_inner_smul_right]
  haveI : IsProbabilityMeasure (actualKernelMeasure ρ) := actual_kernel_probability ρ hnon hMass
  have h2 : ⟪torusContinuousL2 φ,actualPeriodicAverage (actualKernelMeasure ρ) z⟫ =
      ∫ y,∫ q,g (q,y) ∂μ ∂μ := by
    rw [actualPeriodicAverage_inner]
    unfold actualKernelMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (f:=fun q=>ENNReal.ofReal (ρ q))
      (ENNReal.measurable_ofReal.comp ρ.continuous.measurable) (Eventually.of_forall (fun q=>ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (hnon _),smul_eq_mul,L2.inner_def,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ φ,actualTorusShift_rep y z] with q hq hy
    change (ρ y)*⟪(torusContinuousL2 φ) q,(actualTorusShift y z) q⟫=g (q,y)
    change torusContinuousL2 φ q=φ q at hq
    rw [hq,hy]
  rw [h1,h2,←integral_prod f hFi,←integral_prod_symm g hGi]
  exact hIeq

theorem actual_convolution_represents_average [FiniteDimensional ℝ U] (ρ : C(ActualTorus d,ℝ))
    (z : H2 μ U) (hnon : ∀ q,0≤ρ q) (hMass : (∫ q,ρ q ∂μ)=1) :
    torusContinuousL2 (actualTorusConvolution ρ z)=actualPeriodicAverage (actualKernelMeasure ρ) z := by
  let h := torusContinuousL2 (actualTorusConvolution ρ z)-actualPeriodicAverage (actualKernelMeasure ρ) z
  suffices hh : h=0 by exact sub_eq_zero.mp hh
  apply actual_fourier_modes_total
  · intro k v
    unfold h actualWeakTestValue
    rw [inner_sub_left,real_inner_comm (torusContinuousL2 ((actualFourierRealTest k v).value)),
      real_inner_comm (torusContinuousL2 ((actualFourierRealTest k v).value)),
      actual_convolution_pairing_average ρ z hnon hMass,sub_self]
  · intro k v
    unfold h actualWeakTestValue
    rw [inner_sub_left,real_inner_comm (torusContinuousL2 ((actualFourierImagTest k v).value)),
      real_inner_comm (torusContinuousL2 ((actualFourierImagTest k v).value)),
      actual_convolution_pairing_average ρ z hnon hMass,sub_self]

#print axioms IwaniecMartin.actual_kernel_probability
#print axioms IwaniecMartin.actual_convolution_kernel_bound
#print axioms IwaniecMartin.actual_mollified_kernel_jet_bound
#print axioms IwaniecMartin.actual_convolution_pairing_average
#print axioms IwaniecMartin.actual_convolution_represents_average
end IwaniecMartin
