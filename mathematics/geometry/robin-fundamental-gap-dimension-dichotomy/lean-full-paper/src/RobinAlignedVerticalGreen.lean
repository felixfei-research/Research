import RobinAlignedNormalSign
import RobinPlaneFubini
import RobinSurfaceIntrinsic
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem aligned_planar_mem {K : DiameterAlignedBody} {x y : ℝ} :
    planeCart x y∈(alignedRobinRegion K).carrier ↔ x∈Ioo (0:ℝ) 1 ∧ y∈Ioo (K.floor x) (K.roof x) := by
  constructor
  · intro H
    have hx : x∈Icc (0:ℝ) 1 := K.x_mem_unit (interior_subset H)
    have hne : x≠0 ∧ x≠1 := by
      constructor <;> intro he
      · subst x
        have hy:=K.section_ends_zero (x:=0) (Or.inl rfl) (show planeCart 0 y∈K.carrier from interior_subset H)
        subst y
        exact (K.roof_mem_actual_frontier (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).2 (by
          have hr:=K.section_ends_zero (x:=0) (Or.inl rfl) (K.roof_mem (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
          rwa [hr])
      · subst x
        have hy:=K.section_ends_zero (x:=1) (Or.inr rfl) (show planeCart 1 y∈K.carrier from interior_subset H)
        subst y
        exact (K.roof_mem_actual_frontier (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).2 (by
          have hr:=K.section_ends_zero (x:=1) (Or.inr rfl) (K.roof_mem (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
          rwa [hr])
    have hx' : x∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 hne.1.symm,lt_of_le_of_ne hx.2 hne.2⟩
    exact ⟨hx',(K.planeCart_interior_vertical_iff hx').1 H⟩
  · rintro ⟨hx,hy⟩
    exact (K.planeCart_interior_vertical_iff hx).2 hy
theorem planar_vertical_lineDeriv {φ : Point 2→ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t=>φ (planeCart x t)) (lineDeriv ℝ φ (planeCart x y) (planeCart 0 1)) y := by
  have H : ∀ t : ℝ,planeCart x t=x•planeCart 1 0+t•planeCart 0 1 := by
    intro t
    ext i
    fin_cases i <;> simp [planeCart,euclideanCoordinates,PiLp.smul_apply]
  have hD : HasDerivAt (fun t=>planeCart x t) (planeCart 0 1) y := by
    simp_rw [H]
    simpa using ((hasDerivAt_id y).smul_const (planeCart 0 1)).const_add (x•planeCart 1 0)
  rw [(hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv]
  exact (hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt y hD
theorem aligned_vertical_green (K : DiameterAlignedBody) {φ : Point 2→ℝ} (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    (∫ z in (alignedRobinRegion K).carrier,lineDeriv ℝ φ z (planeCart 0 1))=
      ∫ x in Ioo (0:ℝ) 1,φ (alignedRoofMap K x)-φ (alignedFloorMap K x) := by
  let J:=alignedRobinRegion K
  let F:=fun z=>lineDeriv ℝ φ z (planeCart 0 1)
  have hF : Integrable F volume:=smooth_test_lineDeriv_integrable hφ hC (planeCart 0 1)
  have H := planar_zero_func_integrable J (hF.integrableOn : Integrable F (BulkMeasure J.carrier))
  rw [←planar_zero_func_integral J F]
  change (∫ z,planarZeroFunc J F z ∂((volume:Measure ℝ).prod volume))=_
  rw [integral_prod _ H,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x∈Ioo (0:ℝ) 1
  · rw [indicator_of_mem hx]
    have He : (fun y=>planarZeroFunc J F (x,y))=(Ioo (K.floor x) (K.roof x)).indicator (fun y=>F (planeCart x y)) := by
      funext y
      unfold planarZeroFunc
      change J.carrier.indicator F (planeCart x y)=_
      by_cases hy : y∈Ioo (K.floor x) (K.roof x)
      · rw [indicator_of_mem (aligned_planar_mem.2 ⟨hx,hy⟩),indicator_of_mem hy]
      · rw [indicator_of_notMem (fun h=>hy (aligned_planar_mem.1 h).2),indicator_of_notMem hy]
    rw [He,integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (aligned_width_positive K hx).le]
    have hD (y : ℝ) : HasDerivAt (fun t=>φ (planeCart x t)) (F (planeCart x y)) y :=
      planar_vertical_lineDeriv (hφ.of_le (by norm_num)) x y
    have hFc : Continuous F := by
      have H := hφ.continuous_fderiv (by simp)
      have he : F=fun z=>fderiv ℝ φ z (planeCart 0 1) :=funext fun z=>(hφ.differentiable (by simp) z).lineDeriv_eq_fderiv
      rw [he]
      exact H.clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>hD y) ((hFc.comp (continuous_planeCart_y x)).intervalIntegrable _ _)]
    simp [alignedRoofMap,alignedFloorMap,alignedRoofExt,alignedFloorExt,Set.piecewise,hx]
  · rw [indicator_of_notMem hx]
    have he : (fun y=>planarZeroFunc J F (x,y))=0 := by
      funext y
      unfold planarZeroFunc
      change J.carrier.indicator F (planeCart x y)=0
      exact indicator_of_notMem (fun H=>hx (aligned_planar_mem.1 H).1) _
    rw [he]
    exact integral_zero _ _
#print axioms aligned_planar_mem
#print axioms planar_vertical_lineDeriv
#print axioms aligned_vertical_green
end RobinFull
