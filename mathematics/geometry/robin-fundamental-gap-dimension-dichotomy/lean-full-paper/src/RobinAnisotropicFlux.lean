import RobinLocalizedLiftEnergy
import RobinBoundedThinFluxScale
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1400000
theorem anisotropic_flux_test_scale (K:Region 2) (c r e:ℝ) (hr:0<r) (he:0<e)
    (u v:H1 K) {g:ℝ→ℝ} (hg:Measurable g) :
    let D:=anisotropicRegion K c r e hr he
    (∫ z,g (euclideanX z)*planarFluxField D (anisotropicNormalizedH1 K c r e hr he u)
      (anisotropicNormalizedH1 K c r e hr he v) z ∂BulkMeasure D.carrier)=
      r*(∫ z,g ((euclideanX z-c)/r)*planarFluxField K u v z ∂BulkMeasure K.carrier) := by
  dsimp only
  let D:=anisotropicRegion K c r e hr he
  let U:=anisotropicNormalizedH1 K c r e hr he u
  let V:=anisotropicNormalizedH1 K c r e hr he v
  let F:=fun z=>g ((euclideanX z-c)/r)*planarFluxField K u v z
  have hEq : (∫ z,g (euclideanX z)*planarFluxField D U V z ∂BulkMeasure D.carrier)=
      ∫ z,(r*e*r)*F (anisotropicPull c r e z) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [anisotropic_normalized_mass_ae K c r e hr he u,anisotropic_normalized_mass_ae K c r e hr he v,
      anisotropic_normalized_partial_ae K c r e hr he u 0,anisotropic_normalized_partial_ae K c r e hr he v 0] with z hu hv hdu hdv
    change H1Mass D U z=Real.sqrt (r*e)*H1Mass K u (anisotropicPull c r e z) at hu
    change H1Mass D V z=Real.sqrt (r*e)*H1Mass K v (anisotropicPull c r e z) at hv
    change partialMap D.carrier 0 U.val z=Real.sqrt (r*e)*anisotropicFactor r e 0*partialMap K.carrier 0 u.val (anisotropicPull c r e z) at hdu
    change partialMap D.carrier 0 V.val z=Real.sqrt (r*e)*anisotropicFactor r e 0*partialMap K.carrier 0 v.val (anisotropicPull c r e z) at hdv
    have hx: (euclideanX (anisotropicPull c r e z)-c)/r=euclideanX z:=by
      simp [anisotropicPull,planeCart_x];field_simp [hr.ne']
    simp only [F,planarFluxField,hu,hv,hdu,hdv,hx,anisotropicFactor,if_true]
    calc
      _ = Real.sqrt (r*e)^2*r*(g (euclideanX z)*planarFluxField K u v (anisotropicPull c r e z)) := by unfold planarFluxField; ring
      _ = _ := by rw [Real.sq_sqrt (mul_nonneg hr.le he.le)];unfold planarFluxField;ring
  have hm:Measurable F := (hg.comp ((euclideanX_lipschitz.continuous.sub continuous_const).div_const _).measurable).mul
    (((Lp.stronglyMeasurable (H1Mass K u)).measurable.mul (Lp.stronglyMeasurable (partialMap K.carrier 0 v.val)).measurable).sub
      ((Lp.stronglyMeasurable (H1Mass K v)).measurable.mul (Lp.stronglyMeasurable (partialMap K.carrier 0 u.val)).measurable))
  change (∫ z,g (euclideanX z)*planarFluxField D U V z ∂BulkMeasure D.carrier)=r*(∫ z,F z ∂BulkMeasure K.carrier)
  rw [hEq,integral_const_mul,anisotropic_integral_pull K c r e hr he hm]
  field_simp [hr.ne',he.ne']
  <;> ring
#print axioms anisotropic_flux_test_scale
end RobinFull
