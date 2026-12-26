import LondonActualNeutralPhysicalDipoleMain
import Mathlib.MeasureTheory.Function.L2Space

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

/-- Genuine scalar L² Cauchy–Schwarz directly on the actual integral. -/
theorem actual_london_integral_square_CS {α:Type*} [MeasurableSpace α]
    (μ:Measure α) (f g:α→ℝ) (hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    (∫x,f x*g x ∂μ)^2 ≤ (∫x,(f x)^2 ∂μ)*(∫x,(g x)^2 ∂μ) := by
  let F := hf.toLp f
  let G := hg.toLp g
  have hfg : ⟪F,G⟫_ℝ = ∫x,f x*g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    change inner ℝ (hf.toLp f x) (hg.toLp g x) = _
    rw [hx,hy]
    simp [mul_comm]
  have hff : ⟪F,F⟫_ℝ = ∫x,(f x)^2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change inner ℝ (hf.toLp f x) (hf.toLp f x) = _
    rw [hx]
    simp [pow_two]
  have hgg : ⟪G,G⟫_ℝ = ∫x,(g x)^2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change inner ℝ (hg.toLp g x) (hg.toLp g x) = _
    rw [hx]
    simp [pow_two]
  simpa [hfg,hff,hgg,pow_two] using real_inner_mul_inner_self_le F G

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonSmoothedComponent (ζ:E→ℝ)(T:ℝ)(F:E→ℝ)(u:E):ℝ:=
  ∫ x,londonBlob ζ u T x*F x ∂μ

theorem actual_london_smoothed_component_local (ζ:E→ℝ)
    {T ell:ℝ}(hT:0<T)(hζ:∀z,1≤‖z‖→ζ z=0)
    (F:E→ℝ)(y u:E)(hu:u∈ball y ell):
    londonSmoothedComponent μ ζ T F u =
      ∫x in ball y (T+ell),londonBlob ζ u T x*F x ∂μ := by
  unfold londonSmoothedComponent
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx:x∈ball y (T+ell)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have hxU:x∉ball u T:=by
      intro hp
      exact hx (mem_ball.mpr ((dist_triangle x u y).trans_lt (add_lt_add (mem_ball.mp hp) (mem_ball.mp hu))))
    rw [actual_london_blob_support ζ u hT hζ x hxU,zero_mul]

theorem actual_london_smoothed_component_CS (hDim:Module.finrank ℝ E=3)
    (ζ:E→ℝ)(hζcont:Continuous ζ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    {T ell:ℝ}(hT:0<T)(hζ:∀z,1≤‖z‖→ζ z=0)
    (F:E→ℝ)(hF:MemLp F 2 μ)(y u:E)(hu:u∈ball y ell):
    (londonSmoothedComponent μ ζ T F u)^2 ≤
      (T^3)⁻¹*(∫x,(ζ x)^2 ∂μ)*(∫ x in ball y (T+ell),(F x)^2 ∂μ) := by
  have hzcont:Continuous (londonBlob ζ u T):=by
    unfold londonBlob
    fun_prop
  have hz:MemLp (londonBlob ζ u T) 2 μ:=
    (memLp_two_iff_integrable_sq hzcont.aestronglyMeasurable).2
      (actual_london_blob_square_integrable μ ζ u hT hζsq)
  rw [actual_london_smoothed_component_local μ ζ hT hζ F y u hu]
  have H:=actual_london_integral_square_CS (μ.restrict (ball y (T+ell)))
    (londonBlob ζ u T) F (hz.restrict _) (hF.restrict _)
  have H1:(∫x in ball y (T+ell),(londonBlob ζ u T x)^2 ∂μ)≤
    ∫x,(londonBlob ζ u T x)^2 ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_mono ((actual_london_blob_square_integrable μ ζ u hT hζsq).indicator measurableSet_ball)
      (actual_london_blob_square_integrable μ ζ u hT hζsq)
    intro x
    by_cases hx:x∈ball y (T+ell)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      positivity
  have hN:0≤∫x in ball y (T+ell),(F x)^2 ∂μ:=integral_nonneg (fun x=>sq_nonneg _)
  exact H.trans ((mul_le_mul_of_nonneg_right H1 hN).trans_eq (by
    rw [actual_london_blob_square μ hDim ζ u hT]))

#print axioms actual_london_integral_square_CS
#print axioms actual_london_smoothed_component_local
#print axioms actual_london_smoothed_component_CS
end
end LondonLower
