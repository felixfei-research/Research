import NativeFockR159
import Mathlib.Analysis.Distribution.FourierSchwartz
noncomputable section
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
variable (ν:Measure X) [Measure.IsAddHaarMeasure ν]
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _
/-- Actual compact-support smooth approximation in L², with the
support bound preserved. Uses the pinned genuine convolution smooth
approximation and the fact it vanishes where the original function
is identically zero in a whole mollifier ball. -/
theorem physical_compact_Cinf_L2_approx (g:X→ℂ)(hg:Continuous g)(hgS:HasCompactSupport g)
    {ε:ℝ}(hε:0<ε):
    ∃h:X→ℂ,ContDiff ℝ (↑(⊤:ENat):WithTop ENat) h ∧ HasCompactSupport h ∧
      (∫x:X,‖g x-h x‖^2 ∂ν)≤ε:=by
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
  have hUCnear:∀x∈T,‖g x-h x‖≤η:=by
    intro x hx
    have hx1:‖x‖≤R+1:=by simpa [T,mem_closedBall,dist_zero_right] using hx
    have hx2:x∈closedBall (0:X) (R+2):=by rw [mem_closedBall,dist_zero_right];linarith only [hx1]
    have H:=hNear x η (fun y hy=>by
      have hy':‖y-x‖<d:=by simpa [mem_ball,dist_eq_norm] using hy
      have h1:‖y‖≤‖y-x‖+‖x‖:=by simpa using norm_sub_le (y-x) (-x)
      have hy2:y∈closedBall (0:X) (R+2):=by rw [mem_closedBall,dist_zero_right];linarith only [h1,hy',min_le_right δ (1:ℝ),hx1]
      exact (hgδ y hy2 x hx2 ((show dist y x<d by exact hy).trans_le (min_le_left _ _))).le)
    rw [dist_comm,dist_eq_norm] at H
    exact H
  have hg2:MemLp g 2 ν:=hg.memLp_of_hasCompactSupport hgS
  have hh2:MemLp h 2 ν:=hh.continuous.memLp_of_hasCompactSupport hHS
  have hI:Integrable (fun x:X=>‖g x-h x‖^2) ν:=(hg2.sub hh2).integrable_norm_pow (by norm_num)
  let bd:=T.indicator (fun _ :X=>η^2)
  have hIbd:Integrable bd ν:=(integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
  have hPt:∀x:X,‖g x-h x‖^2≤bd x:=by
    intro x
    by_cases hx:x∈T
    · rw [show bd x=η^2 by unfold bd;rw [indicator_of_mem hx] ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hUCnear x hx) 2
    · have hN:R+1≤‖x‖:=le_of_not_ge (by simpa [T,mem_closedBall,dist_zero_right] using hx)
      rw [show bd x=0 by unfold bd;rw [indicator_of_notMem hx],hgSupp x (by linarith only [hN]),hSupport x hN]
      norm_num
  refine ⟨h,hh,hHS,?_⟩
  calc
    _≤∫x,bd x ∂ν:=integral_mono hI hIbd hPt
    _=m*η^2:=by unfold bd;rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
    _≤ε:=by
      rw [hη2,←mul_div_assoc,div_le_iff₀ (by linarith:0<m+1)]
      nlinarith only [hε.le]


theorem physical_complex_L2_norm_sub (a b:Lp ℂ 2 ν):
    ‖a-b‖^2=∫ x,‖a x-b x‖^2 ∂ν:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  rfl

theorem physical_complex_schwartz_dense [ν.Regular]:
    DenseRange (fun f:𝓢(X,ℂ)=>f.toLp 2 ν):=by
  intro F
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let δ:=(ε/3)^2
  have hd:0<δ:=sq_pos_of_pos (by positivity)
  have hF:MemLp (F:X→ℂ) (ENNReal.ofReal 2) ν:=by simpa using Lp.memLp F
  obtain ⟨g,hgS,hA,hg,hg2'⟩:=hF.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num:0<(2:ℝ)) hd
  have hg2:MemLp g 2 ν:=by simpa using hg2'
  obtain ⟨h,hh,hhS,hB⟩:=physical_compact_Cinf_L2_approx ν g hg hgS hd
  let G:=hg2.toLp g
  let S:𝓢(X,ℂ):=hhS.toSchwartzMap hh
  have h1:‖F-G‖^2≤δ:=by
    rw [physical_complex_L2_norm_sub]
    have hEq:(∫x,‖F x-G x‖^2 ∂ν)=∫x,‖F x-g x‖^2 ∂ν:=by
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp] with x hx
      change G x=g x at hx
      rw [hx]
    rw [hEq]
    simpa only [Real.rpow_two] using hA
  have h2:‖G-S.toLp 2 ν‖^2≤δ:=by
    rw [physical_complex_L2_norm_sub]
    have hEq:(∫x,‖G x-S.toLp 2 ν x‖^2 ∂ν)=∫x,‖g x-h x‖^2 ∂ν:=by
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp,S.coeFn_toLp 2 ν] with x hx hy
      change G x=g x at hx
      change S.toLp 2 ν x=h x at hy
      rw [hx,hy]
    rw [hEq]
    exact hB
  have H1:‖F-G‖≤ε/3:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
  have H2:‖G-S.toLp 2 ν‖≤ε/3:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2
  refine ⟨S.toLp 2 ν,⟨S,rfl⟩,?_⟩
  rw [dist_eq_norm]
  calc
    ‖F-S.toLp 2 ν‖=‖(F-G)+(G-S.toLp 2 ν)‖:=by congr 1;abel
    _≤‖F-G‖+‖G-S.toLp 2 ν‖:=norm_add_le _ _
    _<ε:=by linarith
end NeutralFrohlichFock
