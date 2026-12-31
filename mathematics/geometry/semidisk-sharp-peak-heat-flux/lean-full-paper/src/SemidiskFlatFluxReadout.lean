import SemidiskFlatSegmentMeasure
import SemidiskRigidGroundActual
import SemidiskMidpoint
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem model_flat_ratio_limit {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0)
    (hFirst:∀ r∈Ioo 0 j,0<j1 r) {x:ℝ} (hx:|x|<j/k):
    Tendsto (fun t:ℝ=>semidiskExtended k j (x,t)/t) (𝓝[>] 0)
      (𝓝 (diameterFlux k j x)) := by
  obtain ⟨g,hg,_⟩:=(actual_boundary_normal_peak hk hj hz hFirst).2.1 x
  have h0:normalizedMode k j (x,0)=0:=by unfold normalizedMode;rw [mode_boundary_flat,zero_div]
  have H:=hg.tendsto_slope_zero_right
  have H':Tendsto (fun t:ℝ=>normalizedMode k j (x,t)/t) (𝓝[>] 0) (𝓝 g):=by
    simpa only [h0,sub_zero,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using H
  unfold diameterFlux
  rw [hg.deriv]
  refine H'.congr' ?_
  filter_upwards [semidisk_flat_approach hx] with t ht
  unfold semidiskExtended normalizedMode
  rw [indicator_of_mem ht]

theorem actual_flat_flux_lower {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn:n∈UnitNormals)
    {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0) (hFirst:∀ r∈Ioo 0 j,0<j1 r)
    (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)) {x:ℝ} (hx:|x|<j/k)
    (hDatum:ActualTangentDatum Ω (greenBoundaryMeasure ho hb hN hconv u hu)
      (actualNormalFlux ho hb hN hconv u hu) (localToSpatial o n (x,0))):
    diameterFlux k j x≤actualNormalFlux ho hb hN hconv u hu (localToSpatial o n (x,0)) := by
  let p:=localToSpatial o n (x,0)
  let U:=interiorRep u
  let g:=actualNormalFlux ho hb hN hconv u hu p
  obtain ⟨m,hm,hs,hlim⟩:=hDatum
  let Q:=chartFunction U p m
  obtain ⟨⟨C,hQ⟩,hZ⟩:=physical_rotated_halfplane ho hb hN hconv u hu p m hm hs
  have hGreen:=actual_tangent_green_limit ho hb hN hconv u hu p m hm hs hlim
  let v:=spatialToLocal 0 m n
  have H:=actual_flat_point_limit hQ hZ g hGreen v
  have hId(t:ℝ):physicalBlowup Q t v=semidiskExtended k j (x,t)/t:=by
    unfold physicalBlowup Q chartFunction v
    rw [Function.comp_apply,inverse_chart_blowup_axis p m n hm]
    change U (localToSpatial o n (x,0)+t•n)/t=_
    rw [←localToSpatial_normal_axis o n x t]
    unfold U
    rw [actual_rigid_ground_rep ho hb hN hconv u hu o n hn hk hj hz hFirst hΩ]
    simp only [rigidMode,to_from_spatial_inverse o n (x,t) hn]
  change Tendsto (fun t=>physicalBlowup Q t v) (𝓝[>] 0) (𝓝 (g*max v.2 0)) at H
  simp_rw [hId] at H
  have hEq:=tendsto_nhds_unique (model_flat_ratio_limit hk hj hz hFirst hx) H
  rw [hEq]
  have hg:0≤g:=(actualNormalFlux_spec ho hb hN hconv u hu).2.1 p
  have hDot:v.2≤1:=actual_dot_unit_upper m n hm hn
  exact (mul_le_mul_of_nonneg_left (max_le hDot zero_le_one) hg).trans_eq (mul_one _)

#print axioms model_flat_ratio_limit
#print axioms actual_flat_flux_lower
end SemidiskPhysical
