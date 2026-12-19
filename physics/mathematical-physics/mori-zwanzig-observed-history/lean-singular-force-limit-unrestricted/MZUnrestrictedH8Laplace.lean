import MZUnrestrictedDatumActual
import MZH8UniformOrbit

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => Lp E 2 (volume : Measure ℝ)
local notation "K" => FeedbackState

set_option maxHeartbeats 850000 in
theorem h8_weight_r_integrable (r : L2) : IntegrableOn (weightLaplace 1 (r:ℝ→E)) (Ioi 0) := by
  have hr₀ : Integrable (fun t : ℝ => ‖r t‖ ^ (2:ℝ≥0∞).toReal) volume :=
    (Lp.memLp r).integrable_norm_rpow (by norm_num) (by norm_num)
  have hr : IntegrableOn (fun t=>‖r t‖^2) (Ioi (0:ℝ)) := by
    convert hr₀.integrableOn (s:=Ioi (0:ℝ)) using 1
    funext t
    rw [← Real.rpow_natCast]
    norm_num
  have he := integrableOn_exp_mul_Ioi (a:=(-2:ℝ)) (by norm_num) (0:ℝ)
  apply (he.add hr |>.div_const 2).mono'
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable r).mono_measure Measure.restrict_le_self)
  · filter_upwards with t
    change ‖Complex.exp (-(1:ℂ)*(t:ℂ)) • r t‖≤(Real.exp (-2*t)+‖r t‖^2)/2
    rw [norm_smul,Complex.norm_exp]
    have heq : (-(1:ℂ)*(t:ℂ)).re = -t := by simp
    rw [heq,show (-2:ℝ)*t=(-t)+(-t) by ring,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp (-t)-‖r t‖)]

theorem h8_weight_q_integrable (q : ℝ→H) (hq : Continuous q) (M : ℝ)
    (hb : ∀ t≥0, ‖q t‖≤M) : IntegrableOn (weightLaplace 1 q) (Ioi 0) := by
  have he := (integrableOn_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) (0:ℝ)).const_mul M
  apply he.mono'
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.smul
      hq.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖Complex.exp (-(1:ℂ)*(t:ℂ)) • q t‖≤M*Real.exp (-1*t)
    rw [norm_smul,Complex.norm_exp]
    have h : (-(1:ℂ)*(t:ℂ)).re=-1*t := by simp
    rw [h,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb t ht.le) (Real.exp_nonneg _)

set_option maxHeartbeats 1200000 in
theorem h8_unrestricted_initialized_feedback_laplace_graph
    (U : ℝ→H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H)
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (ρ : ℝ) (g : H) (r : L2) (q : ℝ→H) (M : ℝ) (hM : ∀ t≥0, ‖q t‖≤M)
    (h : OriginalFeedbackHistory U J ρ g 0 r q) :
    let Q := vectorLaplace q 1
    let R := vectorLaplace (r:ℝ→E) 1
    InGeneratorGraph U (Q+J R) (Q-g+J ((ρ:ℂ) • R)) := by
  intro Q R
  let j := J.toContinuousLinearMap
  let X := fun t=>q t+j (r t)
  let F := fun t=>(ρ:ℂ) • MZRaw.prim (r:ℝ→E) t
  let Y := fun t=>q t-g+j (F t)
  have hq := h8_weight_q_integrable q h.1 M hM
  have hg := h8_weight_q_integrable (fun _=>g) continuous_const ‖g‖ (fun _ _=>le_rfl)
  have hr := h8_weight_r_integrable r
  have hJr := weightedLaplace_clm j 1 _ hr
  have hX : weightLaplace 1 X = weightLaplace 1 q+weightLaplace 1 (fun t=>j (r t)) := by
    ext t
    simp [X,weightLaplace,smul_add]
  have hiX : IntegrableOn (weightLaplace 1 X) (Ioi 0) := hX ▸ hq.add hJr.1
  have hLX : vectorLaplace X 1=Q+j R := by
    change (∫ t in Ioi (0:ℝ), weightLaplace 1 X t)=_
    rw [hX]
    simp only [Pi.add_apply]
    rw [integral_add hq hJr.1]
    exact congrArg (Q+·) hJr.2
  obtain ⟨hiPX,hLPX⟩ := primitive_laplace 1 (by norm_num) X hiX
  have hPX : vectorLaplace (MZRaw.prim X) 1=Q+j R := by
    simpa only [inv_one,one_smul,hLX] using hLPX
  obtain ⟨hrP,hrLP⟩ := primitive_laplace 1 (by norm_num) (r:ℝ→E) hr
  change vectorLaplace (MZRaw.prim (r:ℝ→E)) 1= (1:ℂ)⁻¹ • vectorLaplace (r:ℝ→E) 1 at hrLP
  have heF : weightLaplace 1 F=(ρ:ℂ) • weightLaplace 1 (MZRaw.prim r) := by
    funext t
    change Complex.exp (-(1:ℂ)*(t:ℂ)) • ((ρ:ℂ) • MZRaw.prim r t) =
      (ρ:ℂ) • (Complex.exp (-(1:ℂ)*(t:ℂ)) • MZRaw.prim r t)
    exact smul_comm _ _ _
  have hiF : IntegrableOn (weightLaplace 1 F) (Ioi 0) := heF ▸ hrP.smul (ρ:ℂ)
  have hLF : vectorLaplace F 1=(ρ:ℂ) • R := by
    change (∫ t in Ioi (0:ℝ), weightLaplace 1 F t)=_
    rw [heF]
    simp only [Pi.smul_apply,integral_smul]
    change (ρ:ℂ) • vectorLaplace (MZRaw.prim r) 1 = (ρ:ℂ) • R
    simp only [hrLP,inv_one,one_smul,R]
  have hLg : vectorLaplace (fun _=>g) 1=g := by
    unfold vectorLaplace
    rw [integral_smul_const,expLaplace_integral (1:ℂ) (by norm_num),inv_one,one_smul]
  have hY : weightLaplace 1 Y = weightLaplace 1 q-weightLaplace 1 (fun _=>g)+
      weightLaplace 1 (fun t=>j (F t)) := by
    ext t
    simp [Y,weightLaplace,smul_add,smul_sub]
  have hiJF := weightedLaplace_clm j 1 _ hiF
  have hiY : IntegrableOn (weightLaplace 1 Y) (Ioi 0) := hY ▸ (hq.sub hg).add hiJF.1
  have hLY : vectorLaplace Y 1=Q-g+j ((ρ:ℂ) • R) := by
    change (∫ t in Ioi (0:ℝ), weightLaplace 1 Y t)=_
    rw [hY]
    simp only [Pi.add_apply]
    rw [integral_add (hq.sub hg) hiJF.1]
    simp only [Pi.sub_apply]
    rw [integral_sub hq hg]
    exact congrArg₂ (· + ·) (congrArg (Q-·) hLg) (hiJF.2.trans (congrArg j hLF))
  have hG : InGeneratorGraph U (vectorLaplace (MZRaw.prim X) 1) (vectorLaplace Y 1) := by
    apply generatorGraph_integral U hU.1 hc hU.2.2 hU.2.1 _ _ hiPX hiY
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi 0) measurableSet_Ioi] with t ht
    have hGt := h.2.2.2.2.2 t ht.le
    have h0 : MZRaw.prim (0:ℝ→E) t=0 := intervalIntegral.integral_zero
    rw [h0,sub_zero] at hGt
    exact generatorGraph_scalar U hU.1 hc hU.2.2 hU.2.1 _ hGt
  rw [hPX,hLY] at hG
  exact hG

#print axioms h8_unrestricted_initialized_feedback_laplace_graph
end MZFeedbackUnrestricted
