import LiebActualHilbertPhysicalFibreStrong

/-! Actual differentiation of the L² fibre of a smooth compact wavefield.
Pointwise derivative and a bounded finite-measure support give a literal
L² slope by the scalar mean-value estimate and dominated convergence. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [MeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν]

theorem actual_Hilbert_fibre_L2_slope_error_square
    (f d : ℝ×Y→V) (t h : ℝ)
    (hf : ∀ s,MemLp (fun y=>f (s,y)) 2 ν) (hd : ∀ s,MemLp (fun y=>d (s,y)) 2 ν) :
    ‖h⁻¹ • (actualHilbertFibreL2 ν f (t+h)-actualHilbertFibreL2 ν f t)-actualHilbertFibreL2 ν d t‖^2=
      ∫ y,‖h⁻¹ • (f (t+h,y)-f (t,y))-d (t,y)‖^2 ∂ν := by
  simp only [actualHilbertFibreL2,dif_pos (hf _),dif_pos (hd _)]
  let F := (hf (t+h)).toLp (fun y=>f (t+h,y))
  let G := (hf t).toLp (fun y=>f (t,y))
  let D := (hd t).toLp (fun y=>d (t,y))
  let Q := h⁻¹ • (F-G)-D
  change ‖Q‖^2=_
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (h⁻¹ • (F-G)) D,Lp.coeFn_smul h⁻¹ (F-G),
    Lp.coeFn_sub F G,(hf (t+h)).coeFn_toLp,(hf t).coeFn_toLp,(hd t).coeFn_toLp] with y h1 h2 h3 h4 h5 h6
  change Q y=(h⁻¹ • (F-G)) y-D y at h1
  change (h⁻¹ • (F-G)) y=h⁻¹ • ((F-G) y) at h2
  change (F-G) y=F y-G y at h3
  change F y=f (t+h,y) at h4
  change G y=f (t,y) at h5
  change D y=d (t,y) at h6
  rw [h1,h2,h3,h4,h5,h6,real_inner_self_eq_norm_sq]

theorem actual_Hilbert_fibre_L2_hasDerivAt
    (f d : ℝ×Y→V) (K : Set Y) (hK : MeasurableSet K) (hKν : ν K≠⊤)
    (C : ℝ) (hC : 0≤C)
    (hf : ∀ t,MemLp (fun y=>f (t,y)) 2 ν) (hd : ∀ t,MemLp (fun y=>d (t,y)) 2 ν)
    (hDer : ∀ t y,HasDerivAt (fun s=>f (s,y)) (d (t,y)) t)
    (hBound : ∀ t y,‖d (t,y)‖≤C)
    (hSupport : ∀ t y,y∉K→f (t,y)=0 ∧ d (t,y)=0) (t : ℝ) :
    HasDerivAt (actualHilbertFibreL2 ν f) (actualHilbertFibreL2 ν d t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  let P (h : ℝ) (y : Y) := ‖h⁻¹ • (f (t+h,y)-f (t,y))-d (t,y)‖^2
  have hMeas (h : ℝ) : AEStronglyMeasurable (P h) ν := by
    have hM := (((hf (t+h)).aestronglyMeasurable.sub (hf t).aestronglyMeasurable).const_smul h⁻¹).sub
      (hd t).aestronglyMeasurable
    exact hM.norm.pow 2
  let dom : Y→ℝ := K.indicator (fun _=>(2*C)^2)
  have hI : Integrable dom ν := (integrable_indicator_iff hK).mpr (integrableOn_const hKν)
  have hDom (h : ℝ) (y : Y) : ‖P h y‖≤dom y := by
    by_cases hy : y∈K
    · have hM := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f:=fun s=>f (s,y)) (f':=fun s=>d (s,y)) (C:=C)
        (fun s _=>(hDer s y).hasDerivWithinAt)
        (fun s _=>hBound s y) (mem_univ t) (mem_univ (t+h))
      rw [Real.norm_eq_abs,add_sub_cancel_left] at hM
      have hS : ‖h⁻¹ • (f (t+h,y)-f (t,y))‖≤C := by
        by_cases hh : h=0
        · simp [hh,hC]
        · rw [norm_smul,Real.norm_eq_abs,abs_inv]
          have ha : 0 < |h| := abs_pos.mpr hh
          apply (mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr ha.le)).trans_eq
          field_simp [ha.ne']
      have hTri := norm_sub_le (h⁻¹ • (f (t+h,y)-f (t,y))) (d (t,y))
      have hDiff := hTri.trans (add_le_add hS (hBound t y))
      rw [show ‖P h y‖=P h y by exact Real.norm_of_nonneg (sq_nonneg _),show dom y=(2*C)^2 by simp [dom,hy]]
      change ‖h⁻¹ • (f (t+h,y)-f (t,y))-d (t,y)‖^2≤(2*C)^2
      have hDiff' : ‖h⁻¹ • (f (t+h,y)-f (t,y))-d (t,y)‖≤2*C := by linarith only [hDiff]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤2*C)).mpr hDiff'

    · simp [P,dom,hy,(hSupport (t+h) y hy).1,(hSupport t y hy).1,(hSupport t y hy).2]
  have hLim (y : Y) : Tendsto (fun h=>P h y) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have h := (hDer t y).tendsto_slope_zero
    change Tendsto (fun h : ℝ=>h⁻¹ • (f (t+h,y)-f (t,y))) (𝓝[≠] (0:ℝ)) (𝓝 (d (t,y))) at h
    simpa [P] using ((h.sub_const (d (t,y))).norm.pow 2)
  have h := tendsto_integral_filter_of_dominated_convergence (l:=𝓝[≠] (0:ℝ)) dom
    (Eventually.of_forall hMeas) (Eventually.of_forall (fun h=>ae_of_all _ (hDom h))) hI (ae_of_all _ hLim)
  simp only [integral_zero] at h
  have hSq : Tendsto (fun h : ℝ=>‖h⁻¹ • (actualHilbertFibreL2 ν f (t+h)-actualHilbertFibreL2 ν f t)-actualHilbertFibreL2 ν d t‖^2)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simp_rw [actual_Hilbert_fibre_L2_slope_error_square ν f d t _ hf hd]
    exact h
  have hs := (Real.continuous_sqrt.tendsto 0).comp hSq
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hs

#print axioms actual_Hilbert_fibre_L2_slope_error_square
#print axioms actual_Hilbert_fibre_L2_hasDerivAt
end LiebFiniteSpinSewing

