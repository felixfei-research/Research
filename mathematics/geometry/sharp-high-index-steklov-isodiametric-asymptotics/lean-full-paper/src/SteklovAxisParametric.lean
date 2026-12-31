import SteklovOneDimensionalParseval
import Mathlib.Analysis.Calculus.ParametricIntegral
import EndoBoundaryGraphEstimate
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 2000000
def steklovRectCoeff (a : ℝ) (f : ℝ×ℝ→ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  steklovAxisCoeff a false (fun x=>f (x,y)) n
def steklovRectCoeffD (a : ℝ) (f : ℝ×ℝ→ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  steklovAxisCoeff a false (fun x=>fderiv ℝ f (x,y) (0,1)) n
theorem steklov_axis_parametric_cont (a : ℝ) (f : ℝ×ℝ→ℝ) (hf : Continuous f) (n : ℕ) :
    Continuous (steklovRectCoeff a f n) := by
  have H : Continuous (Function.uncurry (fun y x=>endoTrig a false n x*f (x,y))) :=
    ((endo_trig_cont a false n).comp continuous_snd).mul (hf.comp (continuous_snd.prodMk continuous_fst))
  exact continuous_parametric_integral_of_continuous (μ:=volume) H isCompact_Icc

theorem steklov_compact_axis_differentiation (a : ℝ) (F G : ℝ→ℝ→ℝ)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hD : ∀ y x,HasDerivAt (fun z=>F z x) (G y x) y) (y : ℝ) :
    HasDerivAt (fun z=>∫ x in Icc 0 a,F z x) (∫ x in Icc 0 a,G y x) y := by
  let μ:=(volume:Measure ℝ).restrict (Icc 0 a)
  have hF' (z : ℝ) : Continuous (F z) := hF.comp (show Continuous (fun x : ℝ=>(z,x)) from continuous_const.prodMk continuous_id)
  have hG' (z : ℝ) : Continuous (G z) := hG.comp (show Continuous (fun x : ℝ=>(z,x)) from continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩:=((isCompact_closedBall y 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=a))).image hG |>.isBounded.exists_norm_le
  have hInt : Integrable (F y) μ := (hF' y).continuousOn.integrableOn_compact isCompact_Icc
  have hB : ∀ᵐ x ∂μ,∀ z∈ball y 1,‖G z x‖≤M := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
    intro z hz
    exact hM (G z x) (mem_image_of_mem (Function.uncurry G) (show (z,x)∈closedBall y 1 ×ˢ Icc 0 a from ⟨ball_subset_closedBall hz,hx⟩))
  have hDer : ∀ᵐ x ∂μ,∀ z∈ball y 1,HasDerivAt (fun k=>F k x) (G z x) z :=
    ae_of_all _ fun x z _=>hD z x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F)
    (x₀:=y) (ε:=1) (bound:=fun _=>M) (by norm_num)
    (Eventually.of_forall (fun z=>(hF' z).aestronglyMeasurable)) hInt (F':=G)
    (hG' y).aestronglyMeasurable hB (integrable_const _) hDer).2

theorem steklov_axis_parametric_derivative (a : ℝ) (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 1 f) (n : ℕ) (y : ℝ) :
    HasDerivAt (steklovRectCoeff a f n) (steklovRectCoeffD a f n y) y := by
  let F (z x : ℝ):=endoTrig a false n x*f (x,z)
  let G (z x : ℝ):=endoTrig a false n x*fderiv ℝ f (x,z) (0,1)
  have hF : Continuous (Function.uncurry F) := ((endo_trig_cont a false n).comp continuous_snd).mul
    (hf.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hdy : Continuous (fun p : ℝ×ℝ=>fderiv ℝ f p (0,1)) := endo_rect_actual_partial_cont hf _
  have hG : Continuous (Function.uncurry G) := ((endo_trig_cont a false n).comp continuous_snd).mul
    (hdy.comp (continuous_snd.prodMk continuous_fst))
  exact steklov_compact_axis_differentiation a F G hF hG
    (fun z x=>(endo_rect_actual_dy hf x z).const_mul _) y
#print axioms steklov_axis_parametric_cont
#print axioms steklov_compact_axis_differentiation
#print axioms steklov_axis_parametric_derivative
end SharpSteklov
