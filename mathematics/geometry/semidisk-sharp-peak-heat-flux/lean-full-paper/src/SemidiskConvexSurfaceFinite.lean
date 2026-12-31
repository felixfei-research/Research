import SemidiskEuclideanBoundary
import SteklovSquareDirectionLip
noncomputable section
open Set Metric MeasureTheory SharpSteklov
open scoped ENNReal NNReal Topology
namespace SemidiskPhysical

theorem generic_convex_frontier_cover {K:Set Plane} (hK:Convex ℝ K) (hC:IsCompact K)
    {c:Plane} (hc:c∈interior K) :
    frontier K=⋃ i:Fin 4,steklovChart K c (steklovSquareDir i) '' Icc (-1:ℝ) 1 := by
  ext z
  constructor
  · intro hz
    have hg := (steklov_gauge_frontier hK hc (z:=z-c)).2 (by simpa [add_comm] using hz)
    have hn : z-c≠0 := by
      intro H
      rw [H,steklovGauge,gauge_zero] at hg
      norm_num at hg
    obtain ⟨i,t,r,ht,hr,he⟩ := steklov_square_dir_cover hn
    have hp := steklov_gauge_pos hC hc (steklov_squareDir_nonzero i t)
    rw [he,steklovGauge,gauge_smul_of_nonneg hr.le,smul_eq_mul] at hg
    have hr' : r=steklovRadius K c (steklovSquareDir i) t := by
      unfold steklovRadius steklovGauge
      simpa only [one_div] using (eq_div_iff hp.ne').2 hg
    exact mem_iUnion.mpr ⟨i,⟨t,ht,by rw [steklovChart,←hr',←he]; abel⟩⟩
  · intro h
    obtain ⟨i,t,ht,rfl⟩:=mem_iUnion.mp h
    exact steklov_gauge_radial_mem hK hC hc (steklov_squareDir_nonzero i t)

theorem generic_convex_frontier_finite {K:Set Plane} (hK:Convex ℝ K) (hC:IsCompact K)
    {c:Plane} (hc:c∈interior K) :
    Measure.hausdorffMeasure 1 (frontier K)<⊤ := by
  rw [generic_convex_frontier_cover hK hC hc]
  apply (measure_iUnion_le _).trans_lt
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i hi
  obtain ⟨C,hLip⟩:=steklov_chart_lipschitz hK hC hc (steklovSquareDir i) (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))
    ⟨0,by norm_num⟩ (steklov_square_direction_lip i).lipschitzOnWith
    (fun t _=>steklov_squareDir_nonzero i t)
  exact (hLip.hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one).trans_lt (by
    rw [ENNReal.rpow_one,hausdorffMeasure_real,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

theorem physicalCoord_affine (a b:ℝ) (x y:Plane) :
    physicalCoord (a•x+b•y)=a•physicalCoord x+b•physicalCoord y := by
  apply Prod.ext
  · change euclideanX (a•x+b•y)=a*euclideanX x+b*euclideanX y
    simp [euclideanX,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  · change euclideanY (a•x+b•y)=a*euclideanY x+b*euclideanY y
    simp [euclideanY,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem actual_boundary_measure_finite {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hn:Ω.Nonempty) (hconv:Convex ℝ Ω) :
    IsFiniteMeasure (euclideanBoundaryMeasure Ω) := by
  let O:=physicalCoord ⁻¹' Ω
  have hO:IsOpen O:=ho.preimage physicalCoord.continuous
  have hcO:Convex ℝ O:=by
    intro x hx y hy a b ha hb hab
    change physicalCoord (a•x+b•y)∈Ω
    rw [physicalCoord_affine]
    exact hconv hx hy ha hb hab
  have hCO:IsCompact (closure O) := by
    have H:IsCompact (closure Ω):=Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
    have h:=H.image physicalCoord.symm.continuous
    rw [Homeomorph.image_symm] at h
    exact (physicalCoord.preimage_closure Ω) ▸ h
  obtain ⟨p,hp⟩:=hn
  let c:=physicalCoord.symm p
  have hc:c∈O:=by simp [O,c,hp]
  have hc':c∈interior (closure O):=interior_mono subset_closure (by rwa [hO.interior_eq])
  have hi:interior (closure O)=O:=by
    rw [hcO.interior_closure_eq_interior_of_nonempty_interior (by rw [hO.interior_eq]; exact ⟨c,hc⟩),hO.interior_eq]
  have hFront:frontier (closure O)=frontier O:=by
    rw [←closure_diff_interior,hi,closure_closure]
    exact (by rw [←closure_diff_interior,hO.interior_eq])
  have H:=generic_convex_frontier_finite hcO.closure hCO hc'
  rw [hFront] at H
  constructor
  rw [euclideanBoundaryMeasure,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Measure.map_apply euclideanCoordinates.measurable isClosed_frontier.measurableSet]
  change Measure.hausdorffMeasure 1 (physicalCoord ⁻¹' frontier Ω)<⊤
  exact (physicalCoord.preimage_frontier Ω) ▸ H

#print axioms generic_convex_frontier_cover
#print axioms generic_convex_frontier_finite
#print axioms actual_boundary_measure_finite
end SemidiskPhysical
