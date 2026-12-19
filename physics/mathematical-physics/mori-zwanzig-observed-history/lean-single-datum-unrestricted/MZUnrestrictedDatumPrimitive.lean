import MZUnrestrictedDatumResolvent
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)
local notation "F2" => HorizonL2 E

theorem primitive_norm_horizon (T : ℝ) (f : F2 T) (t : ℝ) (ht : t∈Icc 0 T) :
    ‖MZRaw.prim (extendHorizon T f) t‖≤Real.sqrt T*‖f‖ := by
  let r := extendHorizon T f
  rw [MZRaw.prim,intervalIntegral.integral_of_le ht.1]
  apply (norm_integral_le_integral_norm _).trans
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable r |>.mono_measure Measure.restrict_le_self),
    ← eLpNorm_one_eq_lintegral_enorm]
  have H : eLpNorm (r : ℝ→E) 1 (HorizonMeasure t) ≤
      eLpNorm (r : ℝ→E) 2 (HorizonMeasure t) * (HorizonMeasure t) univ ^ (1/2:ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p:=1) (q:=2) (by norm_num)
      (Lp.aestronglyMeasurable r |>.mono_measure (Measure.restrict_le_self (s:=Ioc 0 t))) using 1
    norm_num
  have hNorm : eLpNorm (r : ℝ→E) 2 (HorizonMeasure t) ≤ eLpNorm (r : ℝ→E) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hFt : (HorizonMeasure t) univ < ∞ := by simp [HorizonMeasure,Real.volume_Ioc]
  have hHt : (HorizonMeasure t) univ ^ (1/2:ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hFt.ne
  have HH := H.trans (mul_le_mul_right' hNorm ((HorizonMeasure t) univ ^ (1/2:ℝ)))
  have hfinite : eLpNorm (r : ℝ→E) 2 volume * (HorizonMeasure t) univ ^ (1/2:ℝ) ≠ ∞ :=
    (ENNReal.mul_lt_top (Lp.eLpNorm_ne_top r).lt_top hHt).ne
  have K := ENNReal.toReal_mono hfinite HH
  have he : (((HorizonMeasure t) univ) ^ (1/2:ℝ)).toReal=Real.sqrt t := by
    rw [← ENNReal.toReal_rpow,Real.sqrt_eq_rpow]
    simp [HorizonMeasure,Real.volume_Ioc,ENNReal.toReal_ofReal ht.1]
  rw [ENNReal.toReal_mul,he,← Lp.norm_def] at K
  change _ ≤ Real.sqrt T*‖f‖
  change _ ≤ ‖extendHorizon T f‖*Real.sqrt t at K
  rw [norm_extendHorizon,mul_comm] at K
  exact K.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _))

theorem horizonPrimitive_memLp (T : ℝ) (f : F2 T) :
    MemLp (MZRaw.prim (extendHorizon T f)) 2 (HorizonMeasure T) := by
  haveI : IsFiniteMeasure (HorizonMeasure T) := ⟨by simp [HorizonMeasure,Real.volume_Ioc]⟩
  apply MemLp.of_bound
    (locallyIntegrable_continuous_primitive _ (lp_locally_integrable (extendHorizon T f))).aestronglyMeasurable
    (Real.sqrt T*‖f‖)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 T) measurableSet_Ioc] with t ht
  exact primitive_norm_horizon T f t ⟨ht.1.le,ht.2⟩

def horizonPrimitive (T : ℝ) (f : F2 T) : F2 T :=
  (horizonPrimitive_memLp T f).toLp (MZRaw.prim (extendHorizon T f))

theorem horizonPrimitive_ae (T : ℝ) (f : F2 T) :
    (horizonPrimitive T f : ℝ→E)=ᵐ[HorizonMeasure T] MZRaw.prim (extendHorizon T f) :=
  MemLp.coeFn_toLp _

theorem horizonPrimitive_eval (T : ℝ) (f : F2 T) (t : ℝ) (ht : t∈Icc 0 T) :
    MZRaw.prim (extendHorizon T (horizonPrimitive T f)) t =
      MZRaw.prim (MZRaw.prim (extendHorizon T f)) t :=
  feedback_primitive_eq_on_horizon ht
    ((extendHorizon_ae_local T (horizonPrimitive T f)).trans (horizonPrimitive_ae T f))

theorem norm_horizonPrimitive (T : ℝ) (f : F2 T) :
    ‖horizonPrimitive T f‖≤(max T 0)*‖f‖ := by
  unfold horizonPrimitive
  rw [Lp.norm_toLp]
  have H := eLpNorm_le_of_ae_bound (p:=2) (C:=Real.sqrt T*‖f‖)
      (show ∀ᵐ t ∂(HorizonMeasure T),‖MZRaw.prim (extendHorizon T f) t‖≤Real.sqrt T*‖f‖ from by
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 T) measurableSet_Ioc] with t ht
        exact primitive_norm_horizon T f t ⟨ht.1.le,ht.2⟩)
  have hM : (HorizonMeasure T) univ≠∞ := by simp [HorizonMeasure,Real.volume_Ioc]
  have hf : ((HorizonMeasure T) univ)^(2:ℝ≥0∞).toReal⁻¹ *
      ENNReal.ofReal (Real.sqrt T*‖f‖) ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM) ENNReal.ofReal_lt_top).ne
  have h := ENNReal.toReal_mono hf H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  have hs : (((HorizonMeasure T) univ)^(2:ℝ≥0∞).toReal⁻¹).toReal=Real.sqrt T := by
    rw [← ENNReal.toReal_rpow]
    simp only [ENNReal.toReal_ofNat,HorizonMeasure,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
    rcases le_or_gt 0 T with hT|hT
    · rw [ENNReal.toReal_ofReal hT,Real.sqrt_eq_rpow]; congr 1 <;> norm_num
    · rw [ENNReal.ofReal_eq_zero.mpr hT.le,ENNReal.toReal_zero,Real.zero_rpow (by norm_num),
        Real.sqrt_eq_zero_of_nonpos hT.le]
  have hSq : Real.sqrt T * Real.sqrt T=max T 0 := by
    rcases le_or_gt 0 T with hT|hT
    · rw [Real.mul_self_sqrt hT,max_eq_left hT]
    · rw [Real.sqrt_eq_zero_of_nonpos hT.le,zero_mul,max_eq_right hT.le]
  rw [hs,← mul_assoc,hSq] at h
  exact h

def horizonPrimitiveCLM (T : ℝ) : F2 T →L[ℂ] F2 T := by
  let A : F2 T →ₗ[ℂ] F2 T := {
    toFun := horizonPrimitive T
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [horizonPrimitive_ae T (f+g),horizonPrimitive_ae T f,horizonPrimitive_ae T g,
        Lp.coeFn_add (horizonPrimitive T f) (horizonPrimitive T g),
        ae_restrict_mem (μ:=volume) (s:=Ioc 0 T) measurableSet_Ioc] with t h₀ h₁ h₂ ha ht
      rw [h₀,ha,Pi.add_apply,h₁,h₂]
      have hA : extendHorizon T (f+g)=extendHorizon T f+extendHorizon T g := map_add (extendHorizonCLM T) _ _
      rw [hA]
      have he := (Lp.coeFn_add (extendHorizon T f) (extendHorizon T g)).filter_mono
        (ae_mono (Measure.restrict_le_self (s:=Ioc 0 T)))
      rw [feedback_primitive_eq_on_horizon ⟨ht.1.le,ht.2⟩ he]
      exact feedback_primitive_add_loc _ _ (lp_locally_integrable _) (lp_locally_integrable _) _
    map_smul' := by
      intro a f
      apply Lp.ext
      simp only [RingHom.id_apply]
      filter_upwards [horizonPrimitive_ae T (a • f),horizonPrimitive_ae T f,
        Lp.coeFn_smul a (horizonPrimitive T f),
        ae_restrict_mem (μ:=volume) (s:=Ioc 0 T) measurableSet_Ioc] with t h₀ h₁ ha ht
      rw [h₀,ha,Pi.smul_apply,h₁]
      have hA : extendHorizon T (a • f)=a • extendHorizon T f := map_smul (extendHorizonCLM T) _ _
      rw [hA]
      have he := (Lp.coeFn_smul a (extendHorizon T f)).filter_mono
        (ae_mono (Measure.restrict_le_self (s:=Ioc 0 T)))
      rw [feedback_primitive_eq_on_horizon ⟨ht.1.le,ht.2⟩ he,feedback_primitive_const_smul]
  }
  exact A.mkContinuous ((max T 0)) (norm_horizonPrimitive T)

#print axioms horizonPrimitiveCLM
end MZFeedbackUnrestricted
