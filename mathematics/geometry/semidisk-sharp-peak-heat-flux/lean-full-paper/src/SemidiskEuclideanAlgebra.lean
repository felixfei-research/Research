import SemidiskActualRoofChart
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal Topology InnerProductSpace
namespace SemidiskPhysical

def coordLinear : Plane→L[ℝ] Point :=
  ({toFun:=fun z=>euclideanCoordinates z
    map_add':=by intro x y;ext <;> rfl
    map_smul':=by intro r z;ext <;> rfl}:Plane→ₗ[ℝ]Point).mkContinuous 1 (by
      intro z
      have H:=euclideanCoordinates_lipschitz.dist_le_mul z 0
      simpa [dist_zero_right,show euclideanCoordinates (0:Plane)=0 by rfl] using H)

theorem coordLinear_apply (z:Plane) : coordLinear z=euclideanCoordinates z:=rfl

theorem norm_planeCart_sq (x y:ℝ) : ‖planeCart x y‖^2=x^2+y^2 := by
  have H:=planeCart_dist_sq x y 0 0
  rwa [show planeCart 0 0=(0:Plane) by ext i;fin_cases i <;> rfl,dist_zero_right,sub_zero,sub_zero] at H

theorem norm_sq_coords (z:Plane) : ‖z‖^2=(euclideanCoordinates z).1^2+(euclideanCoordinates z).2^2 := by
  rw [←planeCart_reconstruct z,norm_planeCart_sq]
  rfl

theorem euclidean_inner_coords (z w:Plane) :
    ⟪z,w⟫_ℝ=(euclideanCoordinates z).1*(euclideanCoordinates w).1+
      (euclideanCoordinates z).2*(euclideanCoordinates w).2 := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ←sq,←sq,←sq,norm_sq_coords,norm_sq_coords,norm_sq_coords]
  have H:euclideanCoordinates (z-w)=euclideanCoordinates z-euclideanCoordinates w := by
    change coordLinear (z-w)=coordLinear z-coordLinear w
    rw [map_sub]
  rw [H]
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

theorem euclideanGraph_deriv {f:ℝ→ℝ} {t m:ℝ} (h:HasDerivAt f m t) :
    HasDerivAt (euclideanGraph f) (planeCart 1 m) t := by
  let e:Point→L[ℝ]Plane:=
    ({toFun:=fun p=>planeCart p.1 p.2
      map_add':=by intro x y;ext i;fin_cases i <;> rfl
      map_smul':=by intro r z;ext i;fin_cases i <;> rfl}:Point→ₗ[ℝ]Plane).mkContinuous 2 (by
      intro p
      have hp:0≤‖p‖:=norm_nonneg _
      have h1:|p.1|≤‖p‖:=le_max_left _ _
      have h2:|p.2|≤‖p‖:=le_max_right _ _
      have H:=norm_planeCart_sq p.1 p.2
      have H1:=sq_le_sq.mpr (show |p.1|≤|‖p‖| by rwa [abs_of_nonneg hp])
      have H2:=sq_le_sq.mpr (show |p.2|≤|‖p‖| by rwa [abs_of_nonneg hp])
      change ‖planeCart p.1 p.2‖≤2*‖p‖; apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp; nlinarith)
  have H:HasDerivAt (fun x:ℝ=>(x,f x)) (1,m) t:=(hasDerivAt_id t).prodMk h
  exact e.hasFDerivAt.comp_hasDerivAt t H

theorem physicalRoofCurve_deriv {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e t m:ℝ}
    (ht:t∈Ioo e (1-e)) (hd:HasDerivAt P.body.roof m t) :
    HasDerivAt (actualRoofCurve P e) (P.D•P.A (planeCart 1 m)) t := by
  have he:actualRoofCurve P e =ᶠ[𝓝 t] fun y=>P.D•P.A (euclideanGraph P.body.roof y)+P.b := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [roofCurve_apply P (Ioo_subset_Icc_self hy),P.inverseAffine]
  have H:HasDerivAt (fun y=>P.A (euclideanGraph P.body.roof y)) (P.A (planeCart 1 m)) t :=
    P.A.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (euclideanGraph_deriv hd)
  exact ((H.const_smul P.D).add_const P.b).congr_of_eventuallyEq he

#print axioms coordLinear_apply
#print axioms norm_sq_coords
#print axioms euclidean_inner_coords
#print axioms euclideanGraph_deriv
#print axioms physicalRoofCurve_deriv
end SemidiskPhysical
