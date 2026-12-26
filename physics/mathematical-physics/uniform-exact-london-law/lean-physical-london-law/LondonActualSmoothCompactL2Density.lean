import LondonActualEnergyDilationCoercivity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
variable (ν:Measure X) [IsAddHaarMeasure ν]

/-- Actual compact-support smooth approximation in L², with the
support bound preserved. Uses the pinned genuine convolution smooth
approximation and the fact it vanishes where the original function
is identically zero in a whole mollifier ball. -/
theorem actual_london_compact_smooth_l2_approx (g:X→ℝ)(hg:Continuous g)(hgS:HasCompactSupport g)
    {ε:ℝ}(hε:0<ε):
    ∃h:X→ℝ,ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      (∫x:X,(g x-h x)^2 ∂ν)≤ε:=by
  obtain ⟨R0,hR0⟩:=hgS.isCompact.isBounded.subset_closedBall (0:X)
  let R:=max 1 (R0+1)
  have hR:0<R:=zero_lt_one.trans_le (le_max_left _ _)
  have hR0lt:R0<R:=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hgSupp:∀x:X,R≤‖x‖→g x=0:=by
    intro x hx
    by_contra h
    have H:=hR0 (subset_tsupport g (Function.mem_support.mpr h))
    rw [mem_closedBall,dist_zero_right] at H
    linarith only [H,hx,hR0lt]
  let T:=closedBall (0:X) (R+1)
  let m:=ν.real T
  have hm:0≤m:=measureReal_nonneg
  let η:=Real.sqrt (ε/(m+1))
  have hη:0<η:=Real.sqrt_pos.2 (by positivity)
  have hη2:η^2=ε/(m+1):=Real.sq_sqrt (by positivity)
  have hUC:UniformContinuousOn g (closedBall (0:X) (R+2)):=(isCompact_closedBall _ _).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,hgδ⟩:=Metric.uniformContinuousOn_iff.mp hUC η hη
  let d:=min δ 1
  have hd:0<d:=lt_min hδ zero_lt_one
  obtain ⟨h,hh,hNear⟩:=hg.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hd
  have hSupport:∀x:X,R+1≤‖x‖→h x=0:=by
    intro x hx
    have hZero:g x=0:=hgSupp x (by linarith only [hx])
    have hH:dist (h x) (g x)≤0:=hNear x 0 (fun y hy=>by
      have hy':‖y-x‖<d:=by simpa [mem_ball,dist_eq_norm] using hy
      have h1:‖x‖≤‖y-x‖+‖y‖:=by simpa only [sub_sub_cancel,norm_sub_rev,add_comm] using norm_sub_le y (y-x)
      have h2:d≤1:=min_le_right _ _
      rw [hgSupp y (by linarith only [hy',h1,h2,hx]),hZero,dist_self])
    have H: h x=g x:=dist_le_zero.mp hH
    exact H.trans hZero
  have hHS:HasCompactSupport h:=HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (fun x hx=>by
    rw [mem_closedBall,dist_zero_right]
    by_contra hbad
    exact hx (hSupport _ (le_of_not_ge hbad)))
  have hUCnear:∀x∈T,|g x-h x|≤η:=by
    intro x hx
    have hx1:‖x‖≤R+1:=by simpa [T,mem_closedBall,dist_zero_right] using hx
    have hx2:x∈closedBall (0:X) (R+2):=by rw [mem_closedBall,dist_zero_right];linarith only [hx1]
    have H:=hNear x η (fun y hy=>by
      have hy':‖y-x‖<d:=by simpa [mem_ball,dist_eq_norm] using hy
      have h1:‖y‖≤‖y-x‖+‖x‖:=by simpa using norm_sub_le (y-x) (-x)
      have hy2:y∈closedBall (0:X) (R+2):=by rw [mem_closedBall,dist_zero_right];linarith only [h1,hy',min_le_right δ (1:ℝ),hx1]
      exact (hgδ y hy2 x hx2 ((show dist y x<d by exact hy).trans_le (min_le_left _ _))).le)
    rw [dist_comm,Real.dist_eq] at H
    exact H
  have hg2:MemLp g 2 ν:=hg.memLp_of_hasCompactSupport hgS
  have hh2:MemLp h 2 ν:=hh.continuous.memLp_of_hasCompactSupport hHS
  have hI:Integrable (fun x:X=>(g x-h x)^2) ν:=(hg2.sub hh2).integrable_sq
  let bd:=T.indicator (fun _ :X=>η^2)
  have hIbd:Integrable bd ν:=(integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
  have hPt:∀x:X,(g x-h x)^2≤bd x:=by
    intro x
    by_cases hx:x∈T
    · rw [show bd x=η^2 by unfold bd;rw [indicator_of_mem hx],←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hUCnear x hx) 2
    · have hN:R+1≤‖x‖:=le_of_not_ge (by simpa [T,mem_closedBall,dist_zero_right] using hx)
      rw [show bd x=0 by unfold bd;rw [indicator_of_notMem hx],hgSupp x (by linarith only [hN]),hSupport x hN]
      norm_num
  refine ⟨h,hh.of_le (by norm_num),hHS,?_⟩
  calc
    _≤∫x,bd x ∂ν:=integral_mono hI hIbd hPt
    _=m*η^2:=by unfold bd;rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
    _≤ε:=by
      rw [hη2,←mul_div_assoc,div_le_iff₀ (by linarith:0<m+1)]
      nlinarith only [hε.le]

lemma london_l2_sub_readout (F G:Lp ℝ 2 ν):
    ‖F-G‖^2=∫x:X,((F x)-(G x))^2 ∂ν:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F G] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs];rfl

lemma london_l2_sub_readout_toLp (f g:X→ℝ)(hf:MemLp f 2 ν)(hg:MemLp g 2 ν):
    ‖hf.toLp f-hg.toLp g‖^2=∫x:X,(f x-g x)^2 ∂ν:=by
  rw [london_l2_sub_readout]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- Genuine L2 density of compact C1 tests, used to identify the
physical distributional derivatives on the completed form space. -/
theorem actual_london_smooth_compact_L2_dense [ν.Regular]:
    ∀F:Lp ℝ 2 ν,∀ε:ℝ,0<ε→∃h:X→ℝ,ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      ∃hh:MemLp h 2 ν,‖F-hh.toLp h‖<ε:=by
  intro F ε hε
  let eps:= (ε/3)^2
  have hEps:0<eps:=sq_pos_of_pos (by positivity)
  have hF:MemLp (F:X→ℝ) (ENNReal.ofReal 2) ν:=by simpa using Lp.memLp F
  obtain ⟨g,hgS,hApprox,hg,hg2'⟩:=hF.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num:0<(2:ℝ)) hEps
  have hg2:MemLp g 2 ν:=by simpa using hg2'
  obtain ⟨h,hh,hhS,hApprox2⟩:=actual_london_compact_smooth_l2_approx ν g hg hgS hEps
  have hh2:MemLp h 2 ν:=hh.continuous.memLp_of_hasCompactSupport hhS
  have hRead:‖F-hg2.toLp g‖^2=∫x:X,(F x-g x)^2 ∂ν:=by
    rw [london_l2_sub_readout]
    apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx]
  have hA:‖F-hg2.toLp g‖^2≤eps:=by
    rw [hRead]
    simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs] using hApprox
  have hA2:‖hg2.toLp g-hh2.toLp h‖^2≤eps:=by rw [london_l2_sub_readout_toLp];exact hApprox2
  have h1:‖F-hg2.toLp g‖≤ε/3:=by
    have h0:0≤‖F-hg2.toLp g‖:=norm_nonneg _
    unfold eps at hA; nlinarith only [hA,hε,h0]
  have h2:‖hg2.toLp g-hh2.toLp h‖≤ε/3:=by
    have h0:0≤‖hg2.toLp g-hh2.toLp h‖:=norm_nonneg _
    unfold eps at hA2; nlinarith only [hA2,hε,h0]
  refine ⟨h,hh,hhS,hh2,?_⟩
  have H:=norm_sub_le F (hh2.toLp h) -- use triangle at g
  calc
    _=‖(F-hg2.toLp g)+(hg2.toLp g-hh2.toLp h)‖:=by congr 1;abel
    _≤‖F-hg2.toLp g‖+‖hg2.toLp g-hh2.toLp h‖:=norm_add_le _ _
    _<ε:=by linarith only [h1,h2,hε]

#print axioms actual_london_compact_smooth_l2_approx
#print axioms actual_london_smooth_compact_L2_dense
end
end LondonLower
