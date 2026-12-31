import SemidiskPhysicalDiameterChart
import SemidiskRoofSupport
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical
local instance (p:Prop):Decidable p := Classical.propDecidable p

def roofTrim (e:ℝ):Set ℝ:=Icc e (1-e)

def actualRoofCurve {Ω:Set Point} (P:PhysicalDiameterChart Ω) (e:ℝ) : ℝ→Plane :=
  (roofTrim e).piecewise (P.F.symm ∘ euclideanGraph P.body.roof) (fun _=>0)

def actualRoofAbscissa {Ω:Set Point} (P:PhysicalDiameterChart Ω):Plane→ℝ:=euclideanX ∘ P.F

theorem roofCurve_apply {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e t:ℝ} (ht:t∈roofTrim e) :
    actualRoofCurve P e t=P.F.symm (euclideanGraph P.body.roof t) :=
  piecewise_eq_of_mem (roofTrim e) _ _ ht

theorem roofCurve_inv {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e t:ℝ} (ht:t∈roofTrim e) :
    actualRoofAbscissa P (actualRoofCurve P e t)=t := by
  rw [roofCurve_apply P ht,actualRoofAbscissa,Function.comp_apply,P.F.apply_symm_apply]
  rfl

theorem physicalChart_inv_dist {Ω:Set Point} (P:PhysicalDiameterChart Ω) (x y:Plane) :
    dist (P.F.symm x) (P.F.symm y)=P.D*dist x y := by
  rw [P.inverseAffine,P.inverseAffine,dist_add_right,dist_smul₀,P.A.isometry.dist_eq,Real.norm_eq_abs,abs_of_pos P.positive]

theorem roofCurve_lip {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    LipschitzOnWith (P.D.toNNReal*(1+(2/e).toNNReal)) (actualRoofCurve P e) (roofTrim e) := by
  have hL:=lipschitzOn_euclideanGraph (steklov_roof_trim_lip P.body he)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [roofCurve_apply P hx,roofCurve_apply P hy,physicalChart_inv_dist,NNReal.coe_mul,
    Real.coe_toNNReal _ P.positive.le]
  have H:=hL.dist_le_mul x hx y hy
  exact (mul_le_mul_of_nonneg_left H P.positive.le).trans_eq (by ring)

theorem roofCurve_measurable {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    Measurable (actualRoofCurve P e) := by
  unfold actualRoofCurve
  apply ContinuousOn.measurable_piecewise _ continuous_const.continuousOn (show MeasurableSet (roofTrim e) from measurableSet_Icc)
  have hL:=lipschitzOn_euclideanGraph (steklov_roof_trim_lip P.body he)
  exact P.F.symm.continuous.comp_continuousOn hL.continuousOn

theorem roofAbscissa_measurable {Ω:Set Point} (P:PhysicalDiameterChart Ω):
    Measurable (actualRoofAbscissa P):=(euclideanX_lipschitz.continuous.comp P.F.continuous).measurable

theorem physicalChart_frontier {Ω:Set Point} (P:PhysicalDiameterChart Ω) :
    physicalCoord ⁻¹' frontier Ω=P.F.symm '' frontier P.body.carrier := by
  calc
    _=frontier (physicalCoord ⁻¹' Ω):=physicalCoord.preimage_frontier Ω
    _=P.F.symm '' frontier P.body.carrier:=?_
  rw [←closure_diff_interior]
  have hO:interior (physicalCoord ⁻¹' Ω)=P.F.symm '' interior P.body.carrier := by
    rw [P.mappedInterior,P.F.symm.image_interior,interior_interior]
  rw [P.mappedClosure,hO,←image_diff P.F.symm.injective]
  rw [←closure_diff_interior,P.body.compact.isClosed.closure_eq]

theorem roofCurve_frontier {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    actualRoofCurve P e '' roofTrim e⊆physicalCoord ⁻¹' frontier Ω := by
  rintro _ ⟨t,ht,rfl⟩
  rw [roofCurve_apply P ht,physicalChart_frontier]
  exact ⟨_,P.body.roof_mem_actual_frontier ⟨he.le.trans ht.1,ht.2.trans (by linarith)⟩,rfl⟩

theorem roofCurve_density {Ω:Set Point} (P:PhysicalDiameterChart Ω) {e:ℝ} (he:0<e) :
    let γ:=actualRoofCurve P e
    let χ:=actualRoofAbscissa P
    let ρ:=curveSurfacePullback γ χ (roofTrim e)
    ∀ᵐ t ∂(volume:Measure ℝ),t∈Ioo e (1-e)→∀ m:ℝ,HasDerivAt P.body.roof m t →
      (ρ.rnDeriv volume t).toReal=P.D*graphSpeed m := by
  let γ:=actualRoofCurve P e
  let χ:=actualRoofAbscissa P
  let ρ:=curveSurfacePullback γ χ (roofTrim e)
  filter_upwards [actual_curve_density_speed (a:=e) (b:=1-e)
    (roofCurve_lip P he) (roofAbscissa_measurable P) (fun x hx=>roofCurve_inv P hx)] with t ht hti m hm
  apply ht hti (P.D*graphSpeed m) (mul_pos P.positive (graphSpeed_pos m))
  intro η hη
  obtain ⟨δ,hδ,hsub,hB⟩:=graph_metric_asymptotic P.body.roof_concave
    ⟨he.trans hti.1,hti.2.trans (by linarith)⟩ hm (div_pos hη P.positive)
  let r:=min δ (min (t-e) (1-e-t))/2
  have hr:0<r:=div_pos (lt_min hδ (lt_min (sub_pos.mpr hti.1) (sub_pos.mpr hti.2))) (by norm_num)
  have hrd:r≤δ:=by dsimp [r];linarith [min_le_left δ (min (t-e) (1-e-t))]
  have hrI:Icc (t-r) (t+r)⊆Icc e (1-e):=by
    intro x hx
    dsimp [r] at hx
    exact ⟨by linarith [hti.1,hx.1,(min_le_right δ (min (t-e) (1-e-t))).trans (min_le_left (t-e) (1-e-t))],
      by linarith [hti.2,hx.2,(min_le_right δ (min (t-e) (1-e-t))).trans (min_le_right (t-e) (1-e-t))]⟩
  refine ⟨r,hr,hrI,fun x hx y hy=>?_⟩
  have hxD:x∈Icc (t-δ) (t+δ):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyD:y∈Icc (t-δ) (t+δ):=⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H:=hB x hxD y hyD
  change _≤dist (actualRoofCurve P e x) (actualRoofCurve P e y) ∧ _ at *
  rw [roofCurve_apply P (hrI hx),roofCurve_apply P (hrI hy),physicalChart_inv_dist]
  have hE:P.D*(η/P.D)=η:=mul_div_cancel₀ _ P.positive.ne'
  constructor
  · have h:=mul_le_mul_of_nonneg_left H.1 P.positive.le
    calc _=P.D*((graphSpeed m-η/P.D)*dist x y):=by rw [←mul_assoc,mul_sub,hE]
         _≤_:=h
  · have h:=mul_le_mul_of_nonneg_left H.2 P.positive.le
    calc _≤_:=h
         _=(P.D*graphSpeed m+η)*dist x y:=by rw [←mul_assoc,mul_add,hE]

#print axioms roofCurve_inv
#print axioms physicalChart_inv_dist
#print axioms roofCurve_lip
#print axioms roofCurve_measurable
#print axioms physicalChart_frontier
#print axioms roofCurve_frontier
#print axioms roofCurve_density
end SemidiskPhysical
