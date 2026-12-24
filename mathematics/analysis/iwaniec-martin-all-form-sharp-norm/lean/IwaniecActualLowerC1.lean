import IwaniecActualLowerLimit

/-! The true planar scalar primitives and their two-coordinate jets
are continuous and compactly supported, including the origin where
the radial profile is identically zero in a neighborhood. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

theorem actual_lower_global_radial_continuity (ε p : ℝ) (hε : 0<ε) :
    Continuous (actualLowerG ε p) ∧ Continuous (actualLowerDG ε p) := by
  obtain ⟨hG,hDG⟩ := actual_lower_radial_continuity ε p
  have helper (f : ℝ→ℝ) (h : ContinuousOn f (Ioi 0)) (hz : ∀ r≤ε,f r=0) :
      Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : 0<r
    · exact (h r hr).continuousAt (Ioi_mem_nhds hr)
    · have hlt : r<ε := by linarith [le_of_not_gt hr]
      have he : f =ᶠ[𝓝 r] (fun _=>0) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact hz s hs.le
      exact continuousAt_const.congr he.symm
  exact ⟨helper _ hG (fun r hr=>(actual_lower_radial_zero ε p r hε (Or.inl hr)).1),
    helper _ hDG (fun r hr=>(actual_lower_radial_zero ε p r hε (Or.inl hr)).2)⟩

theorem actual_lower_planar_zeros (ε p : ℝ) (hε : 0<ε) (x : ℝ×ℝ)
    (hr : actualPlanarRadius x≤ε∨2≤actualPlanarRadius x) :
    actualPlanarU (actualLowerG ε p) x=0 ∧ actualPlanarV (actualLowerG ε p) x=0 ∧
    actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x=0 ∧
    actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x=0 := by
  obtain ⟨hG,hDG⟩ := actual_lower_radial_zero ε p (actualPlanarRadius x) hε hr
  simp [actualPlanarU,actualPlanarV,actualPlanarX,actualPlanarY,hG,hDG]

theorem actual_lower_planar_continuity (ε p : ℝ) (hε : 0<ε) :
    Continuous (actualPlanarU (actualLowerG ε p)) ∧ Continuous (actualPlanarV (actualLowerG ε p)) ∧
    Continuous (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p)) ∧
    Continuous (actualPlanarY (actualLowerG ε p) (actualLowerDG ε p)) := by
  obtain ⟨hg,hdg⟩ := actual_lower_global_radial_continuity ε p hε
  have hG := hg.comp actual_planar_radius_continuous
  have hDG := hdg.comp actual_planar_radius_continuous
  have hU : Continuous (actualPlanarU (actualLowerG ε p)) := hG.mul continuous_fst
  have hV : Continuous (actualPlanarV (actualLowerG ε p)) := hG.mul continuous_snd
  refine ⟨hU,hV,continuous_iff_continuousAt.mpr (fun x=>?_),
    continuous_iff_continuousAt.mpr (fun x=>?_)⟩
  · by_cases hr : 0<actualPlanarRadius x
    · exact ((hG.continuousAt.add ((hDG.continuousAt.mul (continuous_fst.continuousAt.pow 2)).div
        actual_planar_radius_continuous.continuousAt hr.ne')).prodMk
        (((hDG.continuousAt.mul continuous_fst.continuousAt).mul continuous_snd.continuousAt).div
          actual_planar_radius_continuous.continuousAt hr.ne'))
    · have hlt : actualPlanarRadius x<ε := by linarith [le_of_not_gt hr]
      have he : actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) =ᶠ[𝓝 x] (fun _=>0) := by
        filter_upwards [actual_planar_radius_continuous.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
        exact (actual_lower_planar_zeros ε p hε y (Or.inl hy.le)).2.2.1
      exact continuousAt_const.congr he.symm
  · by_cases hr : 0<actualPlanarRadius x
    · exact ((hG.continuousAt.neg.sub ((hDG.continuousAt.mul (continuous_snd.continuousAt.pow 2)).div
        actual_planar_radius_continuous.continuousAt hr.ne')).prodMk
        (((hDG.continuousAt.mul continuous_fst.continuousAt).mul continuous_snd.continuousAt).div
          actual_planar_radius_continuous.continuousAt hr.ne'))
    · have hlt : actualPlanarRadius x<ε := by linarith [le_of_not_gt hr]
      have he : actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) =ᶠ[𝓝 x] (fun _=>0) := by
        filter_upwards [actual_planar_radius_continuous.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
        exact (actual_lower_planar_zeros ε p hε y (Or.inl hy.le)).2.2.2
      exact continuousAt_const.congr he.symm

theorem actual_lower_planar_directional_all (ε p : ℝ) (hε : 0<ε) (x h : ℝ×ℝ) :
    HasDerivAt (fun t : ℝ=>actualPlanarU (actualLowerG ε p) (x+t • h))
      ((actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x).1*h.1+
        (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x).2*h.2) 0 ∧
    HasDerivAt (fun t : ℝ=>actualPlanarV (actualLowerG ε p) (x+t • h))
      ((actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x).2*h.1-
        (actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x).1*h.2) 0 := by
  by_cases hr : 0<actualPlanarRadius x
  · exact ⟨actual_planar_U_directional _ _ x h hr (actual_lower_radial_derivative ε p _ hr),
      actual_planar_V_directional _ _ x h hr (actual_lower_radial_derivative ε p _ hr)⟩
  · have hlt : actualPlanarRadius x<ε := by linarith [le_of_not_gt hr]
    have hC : Continuous (fun t : ℝ=>actualPlanarRadius (x+t • h)) :=
      actual_planar_radius_continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have he : ∀ᶠ t : ℝ in 𝓝 0,actualPlanarRadius (x+t • h)≤ε := by
      have hh : actualPlanarRadius (x+(0:ℝ) • h)<ε := by simpa using hlt
      filter_upwards [hC.continuousAt.eventually (Iio_mem_nhds hh)] with t ht
      exact ht.le
    obtain ⟨_,_,hX,hY⟩ := actual_lower_planar_zeros ε p hε x (Or.inl hlt.le)
    rw [hX,hY]
    simp only [Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,sub_self]
    constructor
    · apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [he] with t ht
      exact (actual_lower_planar_zeros ε p hε _ (Or.inl ht)).1
    · apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [he] with t ht
      exact (actual_lower_planar_zeros ε p hε _ (Or.inl ht)).2.1

#print axioms IwaniecMartin.actual_lower_global_radial_continuity
#print axioms IwaniecMartin.actual_lower_planar_zeros
#print axioms IwaniecMartin.actual_lower_planar_continuity
#print axioms IwaniecMartin.actual_lower_planar_directional_all
end IwaniecMartin
