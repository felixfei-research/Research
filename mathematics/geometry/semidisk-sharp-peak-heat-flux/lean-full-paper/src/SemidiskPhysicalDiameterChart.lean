import SemidiskCurveSourceIntegral
import Mathlib.Analysis.Normed.Affine.MazurUlam
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

theorem homeomorph_similarity_linear {F:Plane≃ₜ Plane} {d:ℝ} (hd:0<d)
    (hF:∀ x y,dist (F x) (F y)=d*dist x y) :
    ∃ A:Plane≃ₗᵢ[ℝ]Plane,∀ x,F x=d•A x+F 0 := by
  let H:Plane≃ᵢ Plane:={
    toEquiv:={
      toFun:=fun x=>d⁻¹•(F x-F 0)
      invFun:=fun y=>F.symm (d•y+F 0)
      left_inv:=by intro x;change F.symm (d•(d⁻¹•(F x-F 0))+F 0)=x;rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,sub_add_cancel,F.symm_apply_apply]
      right_inv:=by intro y;change d⁻¹•(F (F.symm (d•y+F 0))-F 0)=y;rw [F.apply_symm_apply,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]}
    isometry_toFun:=Isometry.of_dist_eq (fun x y=>by
      change dist (d⁻¹•(F x-F 0)) (d⁻¹•(F y-F 0))=dist x y
      rw [dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),hF,←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul])}
  have h0:H 0=0:=by change d⁻¹•(F 0-F 0)=0;simp
  let A:=H.toRealLinearIsometryEquivOfMapZero h0
  refine ⟨A,fun x=>?_⟩
  change F x=d•(d⁻¹•(F x-F 0))+F 0
  rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,sub_add_cancel]

structure PhysicalDiameterChart (Ω:Set Point) where
  body : DiameterAlignedBody
  D : ℝ
  positive : 0<D
  A : Plane≃ₗᵢ[ℝ]Plane
  b : Plane
  F : Plane≃ₜ Plane
  inverseAffine : ∀ z,F.symm z=D•A z+b
  mappedInterior : physicalCoord ⁻¹' Ω=F.symm '' interior body.carrier
  mappedClosure : closure (physicalCoord ⁻¹' Ω)=F.symm '' body.carrier

theorem actual_physical_diameter_chart {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hn:Ω.Nonempty) (hconv:Convex ℝ Ω) :
    Nonempty (PhysicalDiameterChart Ω) := by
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
  let K:ActualPlanarConvexBody:={carrier:=closure O,compact:=hCO,convex:=hcO.closure,solid:=⟨c,hc'⟩}
  obtain ⟨B,F,p,q,hp,hq,hd,hP,hQ,hB,hScale⟩:=K.actual_diameter_normalization
  let D:=Metric.diam K.carrier
  have hD:0<D:=K.actual_diameter_positive
  have hInv (x y:Plane):dist (F.symm x) (F.symm y)=D*dist x y := by
    have H:=hScale (F.symm x) (F.symm y)
    rw [F.apply_symm_apply,F.apply_symm_apply] at H
    have HH:dist x y*D=dist (F.symm x) (F.symm y):=(eq_div_iff hD.ne').mp H
    linarith
  obtain ⟨A,hA⟩:=homeomorph_similarity_linear hD hInv
  have hC:closure O=F.symm '' B.carrier:=by rw [hB,image_image];simp [Function.comp_def,K]
  refine ⟨⟨B,D,hD,A,F.symm 0,F,hA,?_,hC⟩⟩
  rw [F.symm.image_interior,←hC,hi]

#print axioms homeomorph_similarity_linear
#print axioms actual_physical_diameter_chart
end SemidiskPhysical
