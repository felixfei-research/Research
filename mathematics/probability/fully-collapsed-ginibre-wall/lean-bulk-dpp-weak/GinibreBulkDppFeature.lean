import GinibreBulkDppIsometry
import GinibreBulkPhysicalColumnGram

open MeasureTheory Set Filter
open scoped ENNReal Topology Real ComplexConjugate
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3500000

def bulkWallFeature (a : ℝ) (x : ℝ × ℝ) (p : ℝ) : ℂ :=
  ((Real.sqrt (2*Real.pi))⁻¹:ℝ) •
    (Complex.exp (((x.2*p:ℝ):ℂ)*Complex.I) * (bulkWallNormalAmplitude a x.1 p:ℂ))

def bulkWallPhaseFree (y a : ℝ) (x z : ℝ × ℝ) : ℂ :=
  (((2*Real.pi)⁻¹:ℝ):ℂ) *
    ∫ p in bulkMomentumInterval y, bulkKernelIntegrand a x.1 x.2 z.1 z.2 p

lemma bulkWallFeature_pair (a : ℝ) (x z : ℝ × ℝ) (p : ℝ) (hp : 0 < a-p) :
    bulkWallFeature a x p * conj (bulkWallFeature a z p) =
      (((2*Real.pi)⁻¹:ℝ):ℂ) * bulkKernelIntegrand a x.1 x.2 z.1 z.2 p := by
  have hpos : 0 ≤ 2*Real.pi := by positivity
  have hs : Real.sqrt (2*Real.pi) * Real.sqrt (2*Real.pi) = 2*Real.pi :=
    Real.mul_self_sqrt hpos
  have hq : Real.sqrt (2*(a-p))*Real.sqrt (2*(a-p)) = 2*(a-p) :=
    Real.mul_self_sqrt (by positivity)
  have hr : (Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt (2*Real.pi))⁻¹ = (2*Real.pi)⁻¹ := by
    rw [← mul_inv,hs]
  unfold bulkWallFeature bulkWallNormalAmplitude bulkKernelIntegrand
  simp only [Complex.real_smul, map_mul,Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    Complex.ofReal_mul]
  have he : (Complex.exp (((x.2*p:ℝ):ℂ)*Complex.I)) *
      Complex.exp (((z.2*p:ℝ):ℂ)*(-Complex.I)) *
      (Real.exp (-(a-p)*x.1):ℂ) * (Real.exp (-(a-p)*z.1):ℂ) =
        Complex.exp ((-(a-p)*(x.1+z.1):ℝ) + ((x.2-z.2)*p:ℝ)*Complex.I) := by
    simp only [Complex.ofReal_exp, ← Complex.exp_add] 
    apply congrArg Complex.exp
    push_cast
    ring
  have he0 : ((Real.sqrt (2*Real.pi))⁻¹:ℂ) * ((Real.sqrt (2*Real.pi))⁻¹:ℂ) =
      (((2*Real.pi)⁻¹:ℝ):ℂ) := by exact_mod_cast hr
  have he1 : ((Real.sqrt (2*(a-p))):ℂ) * ((Real.sqrt (2*(a-p))):ℂ) = ((2*(a-p):ℝ):ℂ) := by
    exact_mod_cast hq
  simp only [Complex.ofReal_inv] at *
  linear_combination (norm := skip)
    (Complex.exp (((x.2*p:ℝ):ℂ)*Complex.I) * Complex.exp (((z.2*p:ℝ):ℂ)*(-Complex.I)) *
      (Real.exp (-(a-p)*x.1):ℂ) * (Real.exp (-(a-p)*z.1):ℂ) *
      (↑(Real.sqrt (2*(a-p))):ℂ)^2) * he0 +
    ((((2*Real.pi)⁻¹:ℝ):ℂ) * Complex.exp (((x.2*p:ℝ):ℂ)*Complex.I) *
      Complex.exp (((z.2*p:ℝ):ℂ)*(-Complex.I)) * (Real.exp (-(a-p)*x.1):ℂ) *
      (Real.exp (-(a-p)*z.1):ℂ)) * he1 +
    ((((2*Real.pi)⁻¹:ℝ):ℂ) * ((2*(a-p):ℝ):ℂ)) * he
  push_cast
  ring

theorem bulkWallPhaseFree_eq_feature_Gram (y a : ℝ) (ha : Real.sqrt 2 ≤ a) (x z : ℝ × ℝ) :
    bulkWallPhaseFree y a x z = ∫ p in bulkMomentumInterval y,
      bulkWallFeature a x p * conj (bulkWallFeature a z p) := by
  unfold bulkWallPhaseFree
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (bulkMomentumInterval y) from measurableSet_Ioo)] with p hp
  exact (bulkWallFeature_pair a x z p (bulkMomentumInterval_rate_pos y a p ha hp)).symm

theorem bulkWallEmbedding_eq_feature (y a : ℝ) (g : ℝ → ℂ) (x : ℝ × ℝ) :
    bulkWallEmbedding y a g x =
      ∫ p in bulkMomentumInterval y, bulkWallFeature a x p * g p := by
  unfold bulkWallEmbedding bulkNormalizedInverse bulkWallSection bulkWallFeature
  simp only [Complex.real_smul]
  rw [← integral_const_mul]
  simp_rw [mul_assoc]
  rw [← integral_indicator (s := bulkMomentumInterval y) measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : p ∈ bulkMomentumInterval y <;> simp [hp,Set.indicator, mul_assoc]

lemma bulkWallFeature_norm_sq (a u v p : ℝ) (hp : 0 < a-p) :
    ‖bulkWallFeature a (u,v) p‖^2 =
      (2*Real.pi)⁻¹ * (2*(a-p)) * Real.exp (-(2*(a-p))*u) := by
  have hpos : 0 < 2*Real.pi := by positivity
  have hnorm : ‖Complex.exp (((v*p:ℝ):ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hn : 0 ≤ bulkWallNormalAmplitude a u p := by unfold bulkWallNormalAmplitude; positivity
  unfold bulkWallFeature
  rw [norm_smul,norm_mul,hnorm,one_mul,Complex.norm_real]
  change (‖(Real.sqrt (2*Real.pi))⁻¹‖ * ‖bulkWallNormalAmplitude a u p‖)^2 = _
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg hn,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow,inv_pow,Real.sq_sqrt hpos.le,bulkWallNormalAmplitude_sq a p u hp]
  ring

theorem bulkWallFeature_local_square_integrable (y a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞) :
    (∫⁻ x, ∫⁻ p, ENNReal.ofReal (‖bulkWallFeature a x p‖^2)
      ∂(volume.restrict (bulkMomentumInterval y)) ∂(bulkHalfPlane.restrict S)) < ∞ := by
  let b := Real.sqrt (2-y^2)
  let M := (2*Real.pi)⁻¹ * (2*(a+b))
  have hm : MeasurableSet (bulkMomentumInterval y) := measurableSet_Ioo
  have hmfin : volume (bulkMomentumInterval y) < ∞ := by
    simp [bulkMomentumInterval,Real.volume_Ioo]
  have hpos : ∀ᵐ x ∂bulkHalfPlane.restrict S, 0 < x.1 := by
    apply (ae_mono Measure.restrict_le_self)
    unfold bulkHalfPlane
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hBound (x : ℝ × ℝ) (hx : 0 < x.1) :
      (∫⁻ p, ENNReal.ofReal (‖bulkWallFeature a x p‖^2)
        ∂(volume.restrict (bulkMomentumInterval y))) ≤
        ENNReal.ofReal M * volume (bulkMomentumInterval y) := by
    calc
      _ ≤ ∫⁻ _p, ENNReal.ofReal M ∂(volume.restrict (bulkMomentumInterval y)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hm] with p hp
        apply ENNReal.ofReal_le_ofReal
        rcases x with ⟨u,v⟩
        have h := bulkMomentumInterval_rate_pos y a p ha hp
        have hP : Real.exp (-(2*(a-p))*u) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
        rw [bulkWallFeature_norm_sq a u v p h]
        calc
          _ ≤ (2*Real.pi)⁻¹*(2*(a-p)) :=
            mul_le_of_le_one_right (by positivity) hP
          _ ≤ M := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hB : -b < p := hp.1
            linarith
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  apply lt_of_le_of_lt (lintegral_mono_ae (hpos.mono hBound))
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmfin) hfin

def bulkWallPhysicalFeature (y a : ℝ) (x : ℝ × ℝ) (p : ℝ) : ℂ :=
  Complex.exp (-((y*x.1:ℝ):ℂ)*Complex.I) * bulkWallFeature a x p

lemma bulkWallPhysicalFeature_norm (y a : ℝ) (x : ℝ × ℝ) (p : ℝ) :
    ‖bulkWallPhysicalFeature y a x p‖ = ‖bulkWallFeature a x p‖ := by
  unfold bulkWallPhysicalFeature
  rw [norm_mul,Complex.norm_exp]
  have h : (-((y*x.1:ℝ):ℂ)*Complex.I).re = 0 := by simp
  rw [h,Real.exp_zero,one_mul]

theorem bulkPrintedKernel_eq_physical_feature_Gram (y a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (x z : ℝ × ℝ) :
    bulkPrintedKernel y a x.1 x.2 z.1 z.2 = ∫ p in bulkMomentumInterval y,
      bulkWallPhysicalFeature y a x p * conj (bulkWallPhysicalFeature y a z p) := by
  have he : bulkPrintedKernel y a x.1 x.2 z.1 z.2 =
      Complex.exp (-(y*(x.1-z.1):ℝ)*Complex.I) * bulkWallPhaseFree y a x z := by
    unfold bulkPrintedKernel bulkWallPhaseFree bulkMomentumInterval
    ring
  rw [he,bulkWallPhaseFree_eq_feature_Gram y a ha,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with p
  unfold bulkWallPhysicalFeature
  simp only [map_mul,← Complex.exp_conj,Complex.conj_ofReal,map_neg,Complex.conj_I,neg_mul,
    mul_neg,neg_neg]
  have he' : Complex.exp (-(y*(x.1-z.1):ℝ)*Complex.I) =
    Complex.exp (-(y*x.1:ℝ)*Complex.I)*Complex.exp ((y*z.1:ℝ)*Complex.I) := by
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  simp only [neg_mul] at he'
  rw [he']
  ring

theorem bulkWallPhysicalFeature_isometry (y a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (HP : BulkWallClassicalPlancherel) (g : ℝ → ℂ) (hg : Measurable g)
    (hL : MemLp g 2 (volume.restrict (bulkMomentumInterval y))) :
    (∫⁻ x, ENNReal.ofReal (‖∫ p in bulkMomentumInterval y, bulkWallPhysicalFeature y a x p * g p‖^2)
      ∂bulkHalfPlane) =
      ∫⁻ p, ENNReal.ofReal (‖g p‖^2) ∂(volume.restrict (bulkMomentumInterval y)) := by
  have he (x : ℝ × ℝ) :
      ‖∫ p in bulkMomentumInterval y, bulkWallPhysicalFeature y a x p * g p‖ =
        ‖bulkWallEmbedding y a g x‖ := by
    unfold bulkWallPhysicalFeature
    simp_rw [mul_assoc]
    rw [integral_const_mul,← bulkWallEmbedding_eq_feature,norm_mul,Complex.norm_exp]
    have h : (-((y*x.1:ℝ):ℂ)*Complex.I).re = 0 := by simp
    rw [h,Real.exp_zero,one_mul]
  have hM : Measurable (bulkWallEmbedding y a g) := by
    have heq : bulkWallEmbedding y a g =
        fun x => ∫ p in bulkMomentumInterval y, bulkWallFeature a x p * g p :=
      funext (bulkWallEmbedding_eq_feature y a g)
    rw [heq]
    exact (show Measurable (fun z : (ℝ × ℝ) × ℝ => bulkWallFeature a z.1 z.2 * g z.2) from
      (show Continuous (fun z : (ℝ × ℝ) × ℝ => bulkWallFeature a z.1 z.2) from by
        unfold bulkWallFeature bulkWallNormalAmplitude; fun_prop).measurable.mul (hg.comp measurable_snd))
      |>.stronglyMeasurable.integral_prod_right' |>.measurable
  simp_rw [he]
  unfold bulkHalfPlane
  have hm : Measurable (fun x => ENNReal.ofReal (‖bulkWallEmbedding y a g x‖^2)) :=
    ENNReal.measurable_ofReal.comp (hM.norm.pow_const 2)
  rw [lintegral_prod _ hm.aemeasurable]
  exact bulkWallEmbedding_band_isometry_lintegral y a ha HP g hg hL

theorem bulkWallPhysicalFeature_local_trace (y a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞) :
    (∫⁻ x, ∫⁻ p, ENNReal.ofReal (‖bulkWallPhysicalFeature y a x p‖^2)
      ∂(volume.restrict (bulkMomentumInterval y)) ∂(bulkHalfPlane.restrict S)) < ∞ := by
  simp_rw [bulkWallPhysicalFeature_norm]
  exact bulkWallFeature_local_square_integrable y a ha S hS hfin

#print axioms bulkWallPhaseFree_eq_feature_Gram
end
end GinibreWall
