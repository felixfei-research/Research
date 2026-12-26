import LondonActualNormalizedSmoothRadialNewton
import LondonActualNewtonSecondWeak
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- A genuine smooth compact Green test, with margins separating its
constant regions from the transition region. -/

theorem actual_london_compact_green_cutoff (μ:Measure E) [IsAddHaarMeasure μ]:
    ∃(χ:E→ℝ)(g:E→E)(G:ℝ),Continuous χ ∧ Continuous g ∧ (∀x,HasFDerivAt χ (innerSL ℝ (g x)) x) ∧
      (∀x,0≤χ x) ∧ (∀x,χ x≤1) ∧ (∀x,‖x‖≤1→χ x=1) ∧ (∀x,2≤‖x‖→χ x=0) ∧
      (∀x,‖x‖≤1→g x=0) ∧ (∀x,2≤‖x‖→g x=0) ∧ 0≤G ∧ (∀x,‖g x‖≤G):=by
  let h:=fun x:E=>3-‖x‖^2
  let χ:=fun x:E=>Real.smoothTransition (h x)
  have hh:ContDiff ℝ 1 h:=contDiff_const.sub (contDiff_norm_sq ℝ)
  have hχ:ContDiff ℝ 1 χ:=Real.smoothTransition.contDiff.comp hh
  let g:=londonAtomicGradient χ
  obtain ⟨hgc,hD⟩:=london_atomic_gradient_actual χ hχ
  have hOne(x:E)(hx:‖x‖≤1):χ x=1:=Real.smoothTransition.one_of_one_le (by
    change 1≤3-‖x‖^2
    nlinarith [norm_nonneg x])
  have hZero(x:E)(hx:2≤‖x‖):χ x=0:=Real.smoothTransition.zero_of_nonpos (by
    change 3-‖x‖^2≤0
    nlinarith [norm_nonneg x])
  have hConst(x:E)(c:ℝ)(H:χ=ᶠ[𝓝 x] fun _=>c):g x=0:=by
    have hF:HasFDerivAt χ (0:E→L[ℝ]ℝ) x:=(hasFDerivAt_const c x).congr_of_eventuallyEq H
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_zero]
    exact (hD x).unique hF
  have hGI(x:E)(hx:‖x‖≤1):g x=0:=by
    apply hConst x 1
    have H:{y:E|1<h y}∈𝓝 x:=(isOpen_lt continuous_const hh.continuous).mem_nhds (by
      change 1<3-‖x‖^2; nlinarith [norm_nonneg x])
    filter_upwards [H] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  have hGO(x:E)(hx:2≤‖x‖):g x=0:=by
    apply hConst x 0
    have H:{y:E|h y<0}∈𝓝 x:=(isOpen_lt hh.continuous continuous_const).mem_nhds (by
      change 3-‖x‖^2<0;nlinarith [norm_nonneg x])
    filter_upwards [H] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  obtain ⟨_,_,G,hG,hGB⟩:=actual_london_compact_test_gradient μ χ g hgc hD (by norm_num:0<(2:ℝ)) hZero
  exact ⟨χ,g,G,hχ.continuous,hgc,hD,fun x=>Real.smoothTransition.nonneg _,fun x=>Real.smoothTransition.le_one _,hOne,hZero,hGI,hGO,hG,hGB⟩
#print axioms actual_london_compact_green_cutoff
end
end LondonLower
