import OseenActualExteriorRadial
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

theorem radiusSq (y:Vec3) : radius y^2=vdot y y := by unfold radius; exact Real.sq_sqrt (by unfold vdot; nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)])

theorem radiusOneNull : volume {y:Vec3|radius y=1}=0 := by
  let P:Set Vec3:={y|y 1=0}
  let Q:Set Vec3:={x|x 0=0}
  have hQ:volume Q=0 := by
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null (fun _ : Fin 3=>(volume:Measure ℝ)) (i:=0) (s:={0}) (by simp)
  have hImg:volume (chartMap '' Q)=0:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (chart_contDiff.differentiable le_rfl).differentiableOn hQ
  apply measure_mono_null (t:=P∪chartMap '' Q) _ (measure_union_null planeNull hImg)
  intro y hy
  have hr:radius y=1:=hy
  by_cases hp:y∈P
  · exact Or.inl hp
  right
  let z:Vec3:=(1/2:ℝ) • y
  have hz:radius z=1/2:=by rw [show z=(1/2:ℝ) • y by rfl,radiusScale _ _ (by norm_num),hr,mul_one]
  have hzb:z∈euclideanUnitBall:=by
    change vdot z z<1
    rw [←radiusSq,hz]
    norm_num
  have hz1:z 1≠0:=by
    change (1/2:ℝ)*y 1≠0
    exact mul_ne_zero (by norm_num) hp
  obtain ⟨x,hx,he⟩:=chartImage_contains_off_plane z hzb hz1
  have ht:Real.exp (-(x 0))=1/2:=by rw [←radiusChart,he,hz]
  let w:Vec3:=![0,x 1,x 2]
  refine ⟨w,by simp [Q,w],?_⟩
  funext i
  have hz':chartMap x i=z i:=congrFun he i
  change Real.exp (-(x 0))*eR (x 1) (x 2) i=(1/2:ℝ)*y i at hz'
  rw [ht] at hz'
  have hh:eR (x 1) (x 2) i=y i:=by linarith
  change Real.exp (-(w 0))*eR (w 1) (w 2) i=y i
  simp [w,hh]

theorem aeRadiusNotOne : ∀ᵐ y:Vec3,radius y≠1 := by
  rw [ae_iff]
  simpa using radiusOneNull

#print axioms radiusOneNull
end OseenRecovery
