import LondonActualRadialNewtonUnnormalized
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Exterior Newton averaging for an actual compact radial
density F(|x|) with a possible cusp at the origin. The smooth
norm regularization and dominated convergence remove all
spatial C¹ hypotheses on the actual density. -/
theorem actual_london_cusp_radial_newton (hDim:Module.finrank ℝ E=3)
    (F F':ℝ→ℝ)(hF:Continuous F)(hF':Continuous F')
    (hD:∀t,HasDerivAt F (F' t) t)(hS:∀t≥(1:ℝ),F t=0)(hS':∀t≥(1:ℝ),F' t=0)
    (hPos:∀t≥(0:ℝ),0≤F t)
    (x:E)(hx:1<‖x‖):
    londonUnitBlobPotential μ (fun z:E=>F ‖z‖) x=(∫z:E,F ‖z‖ ∂μ)*‖x‖⁻¹:=by
  let a:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  let r:=fun n:ℕ=>fun z:E=>Real.sqrt (‖z‖^2+(a n)^2)
  let ζ:=fun n:ℕ=>fun z:E=>F (r n z)
  let g:=fun n:ℕ=>fun z:E=>(F' (r n z)/r n z) • z
  have ha:∀n,0<a n:=fun n=>inv_pos.mpr (by positivity)
  have hAt:Tendsto a atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hrL:∀z:E,Tendsto (fun n=>r n z) atTop (𝓝 ‖z‖):=by
    intro z
    have H:=(hAt.pow 2).const_add (‖z‖^2)
    have H2:=Real.continuous_sqrt.continuousAt.tendsto.comp H
    simpa [r,Real.sqrt_sq (norm_nonneg z)] using H2
  have hLim:∀z:E,Tendsto (fun n=>ζ n z) atTop (𝓝 (F ‖z‖)):=fun z=>(hF.tendsto ‖z‖).comp (hrL z)
  have hSoft:=fun n:ℕ=>london_radial_soft_profile (E:=E) F F' hF hF' hD hS hS' (a n) (ha n)
  have hC:∀n,Continuous (ζ n):=fun n=>(hSoft n).1
  have hSupp:∀n z,1≤‖z‖→ζ n z=0:=fun n=>(hSoft n).2.2.2.1
  have hEq:∀n,londonUnitBlobPotential μ (ζ n) x=(∫z:E,ζ n z ∂μ)*‖x‖⁻¹:=by
    intro n
    obtain ⟨hζc,hgc,hDeriv,hζs,hgs,hRad⟩:=hSoft n
    exact actual_london_unnormalized_smooth_radial_newton μ hDim (ζ n) (g n) hζc hgc hDeriv
      (fun z=>hPos _ (Real.sqrt_nonneg _)) hζs hgs hRad x hx.le
  obtain ⟨B0,hB0⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hF.continuousOn
  let B:=max 0 B0
  have hB:0≤B:=le_max_left _ _
  let T:=closedBall (0:E) 1
  have hZbound:∀n z,‖ζ n z‖≤B:=by
    intro n z
    by_cases hr:r n z≤1
    · exact (hB0 _ ⟨Real.sqrt_nonneg _,hr⟩).trans (le_max_right _ _)
    · simp [ζ,hS _ (le_of_lt (lt_of_not_ge hr)),hB]
  have hZdom:∀n z,‖ζ n z‖≤T.indicator (fun _=>B) z:=by
    intro n z
    by_cases hz:z∈T
    · rw [indicator_of_mem hz]; exact hZbound n z
    · have hh:1≤‖z‖:=le_of_lt (by simpa [T,mem_closedBall,dist_zero_right] using hz)
      rw [hSupp n z hh,norm_zero,indicator_of_notMem hz]
  have hBint:Integrable (T.indicator (fun _=>B)) μ:=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  have hMass:Tendsto (fun n=>∫z:E,ζ n z ∂μ) atTop (𝓝 (∫z:E,F ‖z‖ ∂μ)):=
    tendsto_integral_of_dominated_convergence _ (fun n=>(hC n).aestronglyMeasurable) hBint
      (fun n=>Eventually.of_forall (hZdom n)) (Eventually.of_forall hLim)
  let K:=londonCoulombKernel x
  let D:=B*(‖x‖-1)⁻¹
  have hDint:Integrable (T.indicator (fun _=>D)) μ:=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  have hKmeas:Measurable K:=actual_london_coulomb_kernel_measurable x
  have hKpos:∀z,0≤K z:=actual_london_coulomb_kernel_nonneg x
  have hKdom:∀n z,‖ζ n z*K z‖≤T.indicator (fun _=>D) z:=by
    intro n z
    by_cases hz:z∈T
    · have hzn:‖z‖≤1:=by simpa [T,mem_closedBall,dist_zero_right] using hz
      have hTri:‖x‖≤‖x-z‖+‖z‖:=by
        simpa [sub_add_cancel] using norm_add_le (x-z) z
      have hLo:0<‖x‖-1:=by linarith
      have hSep:‖x‖-1≤‖x-z‖:=by linarith
      have hKle:K z≤(‖x‖-1)⁻¹:= (inv_le_inv₀ (hLo.trans_le hSep) hLo).2 hSep
      rw [indicator_of_mem hz,norm_mul,Real.norm_of_nonneg (hKpos z)]
      exact mul_le_mul (hZbound n z) hKle (hKpos z) hB
    · have hh:1≤‖z‖:=le_of_lt (by simpa [T,mem_closedBall,dist_zero_right] using hz)
      rw [hSupp n z hh,zero_mul,norm_zero,indicator_of_notMem hz]
  have hPot:Tendsto (fun n=>londonUnitBlobPotential μ (ζ n) x) atTop (𝓝 (londonUnitBlobPotential μ (fun z:E=>F ‖z‖) x)):=by
    unfold londonUnitBlobPotential
    exact tendsto_integral_of_dominated_convergence _ (fun n=>((hC n).measurable.mul hKmeas).aestronglyMeasurable) hDint
      (fun n=>Eventually.of_forall (hKdom n)) (Eventually.of_forall (fun z=>(hLim z).mul_const (K z)))
  have hPot2:Tendsto (fun n=>londonUnitBlobPotential μ (ζ n) x) atTop (𝓝 ((∫z:E,F ‖z‖ ∂μ)*‖x‖⁻¹)):=
    (hMass.mul_const (‖x‖⁻¹)).congr (fun n=>(hEq n).symm)
  exact tendsto_nhds_unique hPot hPot2

#print axioms actual_london_cusp_radial_newton
end
end LondonLower
