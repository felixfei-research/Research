import ASEP1DLineFiniteSwapWord
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineCylinderPerm_inner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F G:LineCylinderSpace) (e:Equiv.Perm ℤ):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 (lineCylinderPerm F e)) (lineCylinderToLp ρ hρ hρ1 (lineCylinderPerm G e))=
    inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G):=by
  let A:=lineCylinderToLp ρ hρ hρ1
  have hI (P Q:LineCylinderSpace):inner ℝ (A P) (A Q)=∫η,P.1 η*Q.1 η∂palmMeasure ρ hρ hρ1:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 P),MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 Q)] with η hP hQ
    change (A P) η=P.1 η at hP
    change (A Q) η=Q.1 η at hQ
    rw [hP,hQ]; exact mul_comm _ _
  rw [hI,hI]
  change (∫η,F.1 (η∘e)*G.1 (η∘e)∂palmMeasure ρ hρ hρ1)=_
  rw [←integral_map (linePermutation_measurable e).aemeasurable (F.2.1.mul G.2.1).aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e]
theorem lineCylinderPerm_one (F:LineCylinderSpace):lineCylinderPerm F (1:Equiv.Perm ℤ)=F:=by apply Subtype.ext;rfl
theorem linePermDistance_inv (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (e:Equiv.Perm ℤ):
    linePermDistance ρ hρ hρ1 F e⁻¹=linePermDistance ρ hρ hρ1 F e:=by
  unfold linePermDistance
  rw [←lineCylinderPerm_norm ρ hρ hρ1 (lineCylinderPerm F e⁻¹-F) e,lineCylinderPerm_sub,lineCylinderPerm_mul,mul_inv_cancel,lineCylinderPerm_one]
  rw [map_sub,map_sub,norm_sub_rev]
theorem lineCylinderPerm_dual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F G:LineCylinderSpace) (e:Equiv.Perm ℤ):
    |inner ℝ (lineCylinderToLp ρ hρ hρ1 (F-lineCylinderPerm F e)) (lineCylinderToLp ρ hρ hρ1 G)|
      ≤‖lineCylinderToLp ρ hρ hρ1 F‖*linePermDistance ρ hρ hρ1 G e:=by
  let A:=lineCylinderToLp ρ hρ hρ1
  have H:=lineCylinderPerm_inner ρ hρ hρ1 F (lineCylinderPerm G e⁻¹) e
  rw [lineCylinderPerm_mul,mul_inv_cancel,lineCylinderPerm_one] at H
  change inner ℝ (A (lineCylinderPerm F e)) (A G)=inner ℝ (A F) (A (lineCylinderPerm G e⁻¹)) at H
  change |inner ℝ (A (F-lineCylinderPerm F e)) (A G)|≤_
  rw [map_sub,inner_sub_left,H,←inner_sub_right,←map_sub]
  apply (abs_real_inner_le_norm _ _).trans
  rw [map_sub,norm_sub_rev,←map_sub,←linePermDistance]
  rw [linePermDistance_inv]
#print axioms lineCylinderPerm_inner
#print axioms lineCylinderPerm_one
#print axioms linePermDistance_inv
#print axioms lineCylinderPerm_dual
end
end ASEP1D
