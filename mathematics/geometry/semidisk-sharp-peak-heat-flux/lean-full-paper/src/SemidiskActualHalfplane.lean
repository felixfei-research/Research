import SemidiskRotationLaplacian
import SemidiskRigidMeasure
import SemidiskUniversal
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem support_open_strict {Ω:Set Point} (ho:IsOpen Ω) (o n:Point) (hn:n∈UnitNormals)
    (hs:∀ z∈Ω,0≤(spatialToLocal o n z).2) (z:Point) (hz:z∈Ω):
    0<(spatialToLocal o n z).2 := by
  apply lt_of_le_of_ne (hs z hz)
  intro h
  obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp ho z hz
  let t:=δ/(2*(‖n‖+1))
  have ht:0<t:=by dsimp [t];positivity
  have hmem:z-t•n∈ball z δ:=by
    rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0<2*(‖n‖+1))).2
    nlinarith [norm_nonneg n]
  have H:=hs _ (hball hmem)
  have hN:n.1^2+n.2^2=1:=hn
  change 0≤n.1*(z.1-t*n.1-o.1)+n.2*(z.2-t*n.2-o.2) at H
  change 0=n.1*(z.1-o.1)+n.2*(z.2-o.2) at h
  nlinarith only [H,h,ht,(show t*(n.1^2+n.2^2)=t by rw [hN,mul_one])]

theorem localToSpatial_lip (o n:Point):∃ C:NNReal,LipschitzWith C (localToSpatial o n):=by
  let L:=localRotation (-n.1,n.2)
  have H:LipschitzWith ‖L‖₊ (fun p:Point=>o+L p):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,add_sub_add_left_eq_sub]
    exact L.lipschitz.dist_le_mul x y
  refine ⟨‖L‖₊,?_⟩
  convert H using 1
  funext p
  ext <;> simp [L,localRotation_apply,localToSpatial,spatialToLocal] <;> ring

theorem physical_rotated_halfplane {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn':n∈UnitNormals)
    (hs:∀ z∈Ω,0≤(spatialToLocal o n z).2):
    (∃ C:NNReal,LipschitzWith C (chartFunction (interiorRep u) o n)) ∧
    ∀ p:Point,p.2≤0→chartFunction (interiorRep u) o n p=0 := by
  obtain ⟨C,hC⟩:=interiorRep_lipschitz ho hb hn hconv u hu
  obtain ⟨D,hD⟩:=localToSpatial_lip o n
  refine ⟨⟨C*D,hC.comp hD⟩,?_⟩
  intro p hp
  apply interiorRep_zero
  intro hz
  have H:=support_open_strict ho o n hn' hs _ hz
  rw [to_from_spatial_inverse o n p hn'] at H
  exact (not_lt_of_ge hp H)

#print axioms support_open_strict
#print axioms localToSpatial_lip
#print axioms physical_rotated_halfplane
end SemidiskPhysical
