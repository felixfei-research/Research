import SemidiskFlatPointLimit
import SemidiskRigidSmoothCore
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem flat_radius (x:ℝ):radius (x,0)=|x|:=by simp [radius,Real.sqrt_sq_eq_abs]

theorem semidisk_flat_approach {R x:ℝ} (hx:|x|<R):
    ∀ᶠ t:ℝ in 𝓝[>] 0,(x,t)∈domain R := by
  have hC:Continuous (fun t:ℝ=>radius (x,t)):=by unfold radius;fun_prop
  have h:radius (x,0)<R:=by rw [flat_radius];exact hx
  have H:∀ᶠ t:ℝ in 𝓝 0,radius (x,t)<R:=(isOpen_lt hC continuous_const).mem_nhds h
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht htp
  exact ⟨htp,ht⟩

theorem rigid_flat_frontier {Ω:Set Point} (ho:IsOpen Ω) (o n:Point) (hn:n∈UnitNormals)
    {R x:ℝ} (hΩ:Ω=spatialToLocal o n ⁻¹' domain R) (hx:|x|<R):
    localToSpatial o n (x,0)∈frontier Ω := by
  have hC:Continuous (fun t:ℝ=>localToSpatial o n (x,t)):=by unfold localToSpatial;fun_prop
  have hlim:Tendsto (fun t:ℝ=>localToSpatial o n (x,t)) (𝓝[>] 0) (𝓝 (localToSpatial o n (x,0))):=
    hC.continuousAt.continuousWithinAt
  have H:localToSpatial o n (x,0)∈closure Ω:=isClosed_closure.mem_of_tendsto hlim
    ((semidisk_flat_approach hx).mono (fun t ht=>subset_closure (by
      rw [hΩ];change spatialToLocal o n (localToSpatial o n (x,t))∈domain R
      rw [to_from_spatial_inverse o n (x,t) hn];exact ht)))
  rw [frontier,ho.interior_eq]
  refine ⟨H,?_⟩
  rw [hΩ]
  change spatialToLocal o n (localToSpatial o n (x,0))∉domain R
  rw [to_from_spatial_inverse o n (x,0) hn]
  exact fun h=>lt_irrefl 0 h.1

theorem localToSpatial_shift (o n p v:Point) (t:ℝ):
    localToSpatial o n (p+t•v)=localToSpatial o n p+t•localToSpatial 0 n v:=by
  ext <;> simp [localToSpatial,smul_eq_mul] <;> ring

theorem localToSpatial_normal_axis (o n:Point) (x t:ℝ):
    localToSpatial o n (x,t)=localToSpatial o n (x,0)+t•n:=by
  ext <;> simp [localToSpatial,smul_eq_mul] <;> ring

theorem actual_dot_unit_upper (n m:Point) (hn:n∈UnitNormals) (hm:m∈UnitNormals):
    (spatialToLocal 0 n m).2≤1 := by
  change n.1^2+n.2^2=1 at hn
  change m.1^2+m.2^2=1 at hm
  simp only [spatialToLocal,Prod.fst_zero,Prod.snd_zero,sub_zero]
  nlinarith [sq_nonneg (n.1-m.1),sq_nonneg (n.2-m.2)]

theorem inverse_chart_blowup_axis (p n m:Point) (hn:n∈UnitNormals) (t:ℝ):
    localToSpatial p n (t•spatialToLocal 0 n m)=p+t•m:=by
  have H:=localToSpatial_shift p n (0:Point) (spatialToLocal 0 n m) t
  rw [zero_add,from_to_spatial_inverse 0 n m hn] at H
  simpa [localToSpatial] using H

#print axioms semidisk_flat_approach
#print axioms rigid_flat_frontier
#print axioms localToSpatial_normal_axis
#print axioms actual_dot_unit_upper
#print axioms inverse_chart_blowup_axis
end SemidiskPhysical
