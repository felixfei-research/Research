import BaurDirichletGraph
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1200000

def baurPlanePair (φ:ℂ→ℝ) (u:BaurPlaneL2) : ℂ :=
  ⟪baurPlaneToLp (fun z=>(φ z:ℂ)),u⟫_ℂ

theorem baur_plane_pair_cont (φ:ℂ→ℝ) : Continuous (baurPlanePair φ) := continuous_const.inner continuous_id

theorem baur_real_test_memLp {φ:ℂ→ℝ} (hφ:Continuous φ) (hc:HasCompactSupport φ) :
    MemLp (fun z=>(φ z:ℂ)) 2 volume := by
  apply (Complex.continuous_ofReal.comp hφ).memLp_of_hasCompactSupport
  exact hc.of_isClosed_subset isClosed_closure (closure_mono (fun z hz=>by
    by_contra H
    exact hz (by simp [Function.notMem_support.mp H])))

theorem baur_plane_pair_integral {φ:ℂ→ℝ} (hφ:Continuous φ) (hc:HasCompactSupport φ) (u:BaurPlaneL2) :
    baurPlanePair φ u=∫ z:ℂ,(φ z:ℂ)*u z := by
  unfold baurPlanePair
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [baur_plane_ToLp_ae (baur_real_test_memLp hφ hc)] with z hz
  simp only [hz,RCLike.inner_apply,Complex.conj_ofReal,mul_comm]

theorem baur_plane_pair_actual {φ:ℂ→ℝ} (hφ:Continuous φ) (hc:HasCompactSupport φ)
    {f:ℂ→ℂ} (hf:MemLp f 2 volume) :
    baurPlanePair φ (baurPlaneToLp f)=∫ z:ℂ,(φ z:ℂ)*f z := by
  rw [baur_plane_pair_integral hφ hc]
  exact integral_congr_ae ((baur_plane_ToLp_ae hf).mono fun z h=>by simp only [h])

def baurPlaneTestD (φ:ℂ→ℝ) (v:ℂ) (z:ℂ) := fderiv ℝ φ z v

theorem baur_plane_testD_cont {φ:ℂ→ℝ} (hφ:ContDiff ℝ 1 φ) (v:ℂ) :
    Continuous (baurPlaneTestD φ v) :=
  (hφ.continuous_fderiv le_rfl).clm_apply continuous_const

theorem baur_plane_IBP_complex {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hfc:HasCompactSupport f)
    (φ:ℂ→ℝ) (hφ:ContDiff ℝ 1 φ) (hφc:HasCompactSupport φ) (v:ℂ) :
    (∫ z:ℂ,(φ z:ℂ)*baurPlaneD f v z)= -(∫ z:ℂ,(baurPlaneTestD φ v z:ℂ)*f z) := by
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  have hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ f z:=ae_of_all _ (hf.differentiable (by norm_num))
  have hI1 : Integrable (fun z:ℂ=>(φ z:ℂ)*baurPlaneD f v z) volume := (baur_real_test_memLp hφ.continuous hφc).integrable_mul (baur_plane_D_memLp hf hfc v)
  have hI2 : Integrable (fun z:ℂ=>(baurPlaneTestD φ v z:ℂ)*f z) volume := (baur_real_test_memLp (baur_plane_testD_cont hφ v) (hφc.fderiv_apply ℝ v)).integrable_mul
    (show MemLp f 2 volume from hf.continuous.memLp_of_hasCompactSupport hfc)
  apply Complex.ext
  · rw [Complex.neg_re]
    change RCLike.re (∫ z:ℂ,(φ z:ℂ)*baurPlaneD f v z) = -RCLike.re (∫ z:ℂ,(baurPlaneTestD φ v z:ℂ)*f z)
    rw [←integral_re hI1,←integral_re hI2]
    change (∫ z:ℂ,((φ z:ℂ)*baurPlaneD f v z).re) = -(∫ z:ℂ,((baurPlaneTestD φ v z:ℂ)*f z).re)
    simp only [Pi.mul_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simpa [baurPlaneD,baurPlaneTestD,Complex.reCLM,mul_comm] using
      actual_lipschitz_compact_projection_weak_IBP f K hK hfc hd Complex.reCLM v φ hφ hφc
  · rw [Complex.neg_im]
    change RCLike.im (∫ z:ℂ,(φ z:ℂ)*baurPlaneD f v z) = -RCLike.im (∫ z:ℂ,(baurPlaneTestD φ v z:ℂ)*f z)
    rw [←integral_im hI1,←integral_im hI2]
    change (∫ z:ℂ,((φ z:ℂ)*baurPlaneD f v z).im) = -(∫ z:ℂ,((baurPlaneTestD φ v z:ℂ)*f z).im)
    simp only [Pi.mul_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    simpa [baurPlaneD,baurPlaneTestD,Complex.imCLM,mul_comm] using
      actual_lipschitz_compact_projection_weak_IBP f K hK hfc hd Complex.imCLM v φ hφ hφc

theorem baur_plane_weak_graph {Ω:Set ℂ} {z:BaurPlaneAmbient} (hz:z∈baurPlaneH10 Ω)
    (φ:ℂ→ℝ) (hφ:ContDiff ℝ 1 φ) (hφc:HasCompactSupport φ) :
    baurPlanePair φ z.2.1 = -baurPlanePair (baurPlaneTestD φ 1) z.1 ∧
    baurPlanePair φ z.2.2 = -baurPlanePair (baurPlaneTestD φ Complex.I) z.1 := by
  let S : Set BaurPlaneAmbient := {z|baurPlanePair φ z.2.1 = -baurPlanePair (baurPlaneTestD φ 1) z.1 ∧
    baurPlanePair φ z.2.2 = -baurPlanePair (baurPlaneTestD φ Complex.I) z.1}
  have hc : IsClosed S := IsClosed.inter
    (isClosed_eq ((baur_plane_pair_cont φ).comp (continuous_fst.comp continuous_snd))
      (((baur_plane_pair_cont _).comp continuous_fst).neg))
    (isClosed_eq ((baur_plane_pair_cont φ).comp (continuous_snd.comp continuous_snd))
      (((baur_plane_pair_cont _).comp continuous_fst).neg))
  apply (closure_minimal (s:=baurPlaneCore Ω) (t:=S) ?_ hc) hz
  rintro _ ⟨f,⟨hf,hfc,hfs⟩,rfl⟩
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  change baurPlanePair φ (baurPlaneToLp (baurPlaneD f 1)) = -baurPlanePair (baurPlaneTestD φ 1) (baurPlaneToLp f) ∧
    baurPlanePair φ (baurPlaneToLp (baurPlaneD f Complex.I)) = -baurPlanePair (baurPlaneTestD φ Complex.I) (baurPlaneToLp f)
  constructor
  all_goals
    rw [baur_plane_pair_actual hφ.continuous hφc (baur_plane_D_memLp hf2 hfc _),
      baur_plane_pair_actual (baur_plane_testD_cont hφ _) (hφc.fderiv_apply ℝ _) (hf.continuous.memLp_of_hasCompactSupport hfc)]
    exact baur_plane_IBP_complex hf2 hfc φ hφ hφc _

theorem baur_plane_pair_unique (u:BaurPlaneL2)
    (h:∀ φ:ℂ→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→baurPlanePair φ u=0) : u=0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp u).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have H := h φ hφ1 hφc
  rw [baur_plane_pair_integral hφ.continuous hφc] at H
  simpa only [Complex.real_smul] using H

theorem baur_plane_graph_injective {Ω:Set ℂ} {z:BaurPlaneAmbient} (hz:z∈baurPlaneH10 Ω)
    (h0:z.1=0):z=0 := by
  have hx : z.2.1=0 := baur_plane_pair_unique _ (fun φ hφ hc=>by
    have H := (baur_plane_weak_graph hz φ hφ hc).1
    rw [h0] at H
    simpa [baurPlanePair] using H)
  have hy : z.2.2=0 := baur_plane_pair_unique _ (fun φ hφ hc=>by
    have H := (baur_plane_weak_graph hz φ hφ hc).2
    rw [h0] at H
    simpa [baurPlanePair] using H)
  exact Prod.ext h0 (Prod.ext hx hy)

#print axioms baur_plane_pair_integral
#print axioms baur_plane_IBP_complex
#print axioms baur_plane_weak_graph
#print axioms baur_plane_pair_unique
#print axioms baur_plane_graph_injective
end BaurAnnulus
