import ASEPGenericDyadicPolygonUniform
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepDyadicThresholdBase:ℝ:=Real.sqrt (Real.sqrt 2)
theorem asepDyadicThresholdBasePos:0<asepDyadicThresholdBase:=by unfold asepDyadicThresholdBase;positivity
theorem asepDyadicThresholdBasePow:asepDyadicThresholdBase^8=4:=by
  unfold asepDyadicThresholdBase
  rw [show (8:ℕ)=2*2*2 by decide,pow_mul,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
  norm_num
theorem asepInfiniteGaussianCoordinateTail (I:Type*) (i:I)(R:ℝ)(hR:0<R):
    asepInfiniteGaussian I {z|R < |z i|}≤ENNReal.ofReal ((∫x:ℝ,|x|^8 ∂gaussianReal 0 1)/R^8):=by
  let μ:=asepInfiniteGaussian I
  let S:Set (I→ℝ):={z|R < |z i|}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply i))
  have hI:Integrable (fun z:I→ℝ=>|z i|^8) μ:=by
    have H:=(asepInfiniteGaussianCoordinateMemLp I i 8).norm_rpow (by norm_num) (by simp)
    have H':Integrable (fun z:I→ℝ=>‖z i‖^(8:ℝ)) μ:=memLp_one_iff_integrable.mp (by simpa only [ENNReal.toReal_ofNat] using H)
    simpa only [Real.norm_eq_abs,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast] using H' 
  have H:=integral_mono ((integrable_const (R^8)).indicator hS) hI (fun z=>by
    by_cases hz:z∈S
    · rw [Set.indicator_of_mem hz]
      exact pow_le_pow_left₀ hR.le (show R≤|z i| from hz.le) _
    · rw [Set.indicator_of_notMem hz];positivity)
  rw [integral_indicator hS,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ] at H
  have hM:=measurePreserving_eval_infinitePi (fun _ : I=>gaussianReal 0 1) i
  have hE:(∫z:I→ℝ,|z i|^8 ∂μ)=(∫x:ℝ,|x|^8 ∂gaussianReal 0 1):=by
    have HH:=integral_map (μ:=μ) (f:=fun x:ℝ=>|x|^8) hM.measurable.aemeasurable (continuous_abs.pow 8).measurable.aestronglyMeasurable
    unfold μ asepInfiniteGaussian at HH
    rw [hM.map_eq] at HH
    exact HH.symm
  rw [hE] at H
  have H':μ.real S≤(∫x:ℝ,|x|^8 ∂gaussianReal 0 1)/R^8:=(le_div_iff₀ (pow_pos hR 8)).2 H
  have H'':=ENNReal.ofReal_le_ofReal H'
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at H''
theorem asepDyadicGaussianEventuallyNoiseBound (I:Type*) (index:ℕ→I):
    ∀ᵐz∂asepInfiniteGaussian I,∀ᶠn:ℕ in atTop,∀k<2^n,|z (index (2^n+k))|≤asepDyadicThresholdBase^n:=by
  let μ:=asepInfiniteGaussian I
  let C:=∫x:ℝ,|x|^8 ∂gaussianReal 0 1
  have hC:0≤C:=integral_nonneg fun _=>by positivity
  let S:=fun n:ℕ=>{z:I→ℝ|∃k<2^n,asepDyadicThresholdBase^n < |z (index (2^n+k))|}
  have H(n:ℕ):μ (S n)≤ENNReal.ofReal (C*(1/2:ℝ)^n):=by
    let E:=fun k:Fin (2^n)=>{z:I→ℝ|asepDyadicThresholdBase^n < |z (index (2^n+k.val))|}
    have he:S n=⋃k:Fin (2^n),E k:=by
      ext z
      simp only [S,E,Set.mem_setOf_eq,Set.mem_iUnion]
      exact ⟨fun ⟨k,hk,h⟩=>⟨⟨k,hk⟩,h⟩,fun ⟨k,h⟩=>⟨k.val,k.isLt,h⟩⟩
    rw [he]
    apply (measure_iUnion_fintype_le μ E).trans
    calc
      _≤∑k:Fin (2^n),ENNReal.ofReal (C/(asepDyadicThresholdBase^n)^8):=Finset.sum_le_sum fun k _=>asepInfiniteGaussianCoordinateTail I (index (2^n+k.val)) _ (pow_pos asepDyadicThresholdBasePos _)
      _=ENNReal.ofReal (((2^n:ℕ):ℝ)*(C/(asepDyadicThresholdBase^n)^8)):=by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _=_:=by
        congr 1
        rw [←pow_mul,Nat.mul_comm n 8,pow_mul _ 8,asepDyadicThresholdBasePow]
        push_cast
        calc
          _=C*((2:ℝ)/4)^n:=by rw [div_pow];ring
          _=_:=by norm_num
  have hSum:∑'n:ℕ,μ (S n)≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum H)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) ((summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).mul_left C)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hSum] with z hz
  exact hz.mono fun n hn k hk=>le_of_not_gt fun h=>hn ⟨k,hk,h⟩
#print axioms asepDyadicThresholdBasePow
#print axioms asepInfiniteGaussianCoordinateTail
#print axioms asepDyadicGaussianEventuallyNoiseBound
end
end ASEPTwoPin
