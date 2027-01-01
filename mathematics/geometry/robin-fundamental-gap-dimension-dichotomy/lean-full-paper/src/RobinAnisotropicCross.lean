import RobinAnisotropicIntegral
import RobinAnisotropicInner
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1300000
theorem anisotropic_normalized_partial_inner (K:Region 2) (c r e:ℝ) (hr:0<r) (he:0<e)
    (u v:H1 K) (i:Fin 2) :
    let D:=anisotropicRegion K c r e hr he
    ⟪partialMap D.carrier i (anisotropicNormalizedH1 K c r e hr he u).val,
      partialMap D.carrier i (anisotropicNormalizedH1 K c r e hr he v).val⟫_ℝ=
      (anisotropicFactor r e i)^2*⟪partialMap K.carrier i u.val,partialMap K.carrier i v.val⟫_ℝ := by
  dsimp only
  have H:=anisotropic_normalized_partial_sq K c r e hr he (u+v) i
  rw [anisotropic_normalized_add,Submodule.coe_add,map_add,Submodule.coe_add,map_add,
    norm_add_sq_real,norm_add_sq_real,anisotropic_normalized_partial_sq,anisotropic_normalized_partial_sq] at H
  nlinarith only [H]
theorem anisotropic_normalized_weight_cross (K:Region 2) (c r e:ℝ) (hr:0<r) (he:0<e)
    (u v:H1 K) {q:Point 2→ℝ} (hq:Measurable q) :
    let D:=anisotropicRegion K c r e hr he
    let U:=anisotropicNormalizedH1 K c r e hr he u
    let V:=anisotropicNormalizedH1 K c r e hr he v
    (∫ z,q (anisotropicPull c r e z)*H1Mass D U z*H1Mass D V z ∂BulkMeasure D.carrier)=
      ∫ z,q z*H1Mass K u z*H1Mass K v z ∂BulkMeasure K.carrier := by
  dsimp only
  let D:=anisotropicRegion K c r e hr he
  let U:=anisotropicNormalizedH1 K c r e hr he u
  let V:=anisotropicNormalizedH1 K c r e hr he v
  let F (z:Point 2):=q z*H1Mass K u z*H1Mass K v z
  have hF:Measurable F:=(hq.mul (Lp.stronglyMeasurable (H1Mass K u)).measurable).mul (Lp.stronglyMeasurable (H1Mass K v)).measurable
  have hEq:(∫ z,q (anisotropicPull c r e z)*H1Mass D U z*H1Mass D V z ∂BulkMeasure D.carrier)=
    ∫ z,r*e*F (anisotropicPull c r e z) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [anisotropic_normalized_mass_ae K c r e hr he u,anisotropic_normalized_mass_ae K c r e hr he v] with z hu hv
    change H1Mass D U z=Real.sqrt (r*e)*H1Mass K u (anisotropicPull c r e z) at hu
    change H1Mass D V z=Real.sqrt (r*e)*H1Mass K v (anisotropicPull c r e z) at hv
    rw [hu,hv]
    unfold F
    calc
      _=Real.sqrt (r*e)^2*(q (anisotropicPull c r e z)*H1Mass K u (anisotropicPull c r e z)*H1Mass K v (anisotropicPull c r e z)):=by ring
      _=_:=by rw [Real.sq_sqrt (mul_nonneg hr.le he.le)]
  rw [hEq,integral_const_mul,anisotropic_integral_pull K c r e hr he hF,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero hr.ne' he.ne'),one_mul]
#print axioms anisotropic_normalized_partial_inner
#print axioms anisotropic_normalized_weight_cross
end RobinFull
