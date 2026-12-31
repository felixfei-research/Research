import SemidiskInteriorGradientBound
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

theorem interiorRep_grad_uniform {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    ∃ B:ℝ,0≤B ∧ ∀ x∈Ω,‖fderiv ℝ (interiorRep u) x‖≤B := by
  obtain ⟨C,hC,hLoc⟩:=interior_local_linear_bound ho hb hn hconv u hu
  let A1:ℝ:=2*C/radialMass 1*(∫ z,|fderiv ℝ (radialKernel 1) z (1,0)|)
  let A2:ℝ:=2*C/radialMass 1*(∫ z,|fderiv ℝ (radialKernel 1) z (0,1)|)
  have hM:0<radialMass 1:=radialMass_pos (by norm_num)
  have hA1:0≤A1:=by
    dsimp [A1]
    exact mul_nonneg (div_nonneg (by positivity) hM.le) (integral_nonneg (fun z=>abs_nonneg _))
  have hA2:0≤A2:=by
    dsimp [A2]
    exact mul_nonneg (div_nonneg (by positivity) hM.le) (integral_nonneg (fun z=>abs_nonneg _))
  refine ⟨A1+A2,add_nonneg hA1 hA2,fun x hx=>?_⟩
  obtain ⟨R,hR,hsmall,hB,hlocal⟩:=hLoc x hx
  have h1:=gradient_readout_bound ho hb hn u hu hR hC hsmall hB hlocal (1,0)
  have h2:=gradient_readout_bound ho hb hn u hu hR hC hsmall hB hlocal (0,1)
  let L:=fderiv ℝ (interiorRep u) x
  have h1':|L (1,0)|≤A1:=h1
  have h2':|L (0,1)|≤A2:=h2
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hA1 hA2)
  intro z
  have hE:z=z.1 • ((1,0):Point)+z.2 • ((0,1):Point):=by ext <;> simp
  have he:L z=z.1*L (1,0)+z.2*L (0,1):=by
    calc L z=L (z.1 • ((1,0):Point)+z.2 • ((0,1):Point)):=congrArg L hE
      _=_:=by rw [map_add,map_smul,map_smul];rfl
  change |L z|≤_
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h3:|z.1|≤‖z‖:=by rw [Prod.norm_def];exact le_max_left _ _
  have h4:|z.2|≤‖z‖:=by rw [Prod.norm_def];exact le_max_right _ _
  calc |z.1| * |L (1,0)|+|z.2| * |L (0,1)|≤‖z‖*A1+‖z‖*A2:=
    add_le_add (mul_le_mul h3 h1' (abs_nonneg _) (norm_nonneg _)) (mul_le_mul h4 h2' (abs_nonneg _) (norm_nonneg _))
    _=(A1+A2)*‖z‖:=by ring

theorem interiorRep_lipschitz {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    ∃ C:NNReal,LipschitzWith C (interiorRep u) := by
  obtain ⟨A,hA,hgrad⟩:=interiorRep_grad_uniform ho hb hn hconv u hu
  obtain ⟨B,hB,hDist⟩:=interiorRep_distance_bound ho hb hn hconv u hu
  let C:NNReal:=⟨max A B,hA.trans (le_max_left _ _)⟩
  refine ⟨C,LipschitzWith.of_dist_le_mul (fun x y=>?_ )⟩
  have hCont:∀ z∈Ω,DifferentiableAt ℝ (interiorRep u) z:=fun z hz=>
    ((interiorRep_smooth ho hb hn u hu).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  by_cases hx:x∈Ω
  · by_cases hy:y∈Ω
    · rw [dist_comm,dist_eq_norm,dist_comm,dist_eq_norm]
      exact (hconv.norm_image_sub_le_of_norm_fderiv_le hCont hgrad hx hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [Real.dist_eq,interiorRep_zero u y hy,sub_zero,abs_of_nonneg (interiorRep_uniform ho hb hn u hu x).1]
      exact (hDist x y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · by_cases hy:y∈Ω
    · rw [Real.dist_eq,interiorRep_zero u x hx,zero_sub,abs_neg,abs_of_nonneg (interiorRep_uniform ho hb hn u hu y).1,dist_comm x y]
      exact (hDist y x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    · rw [interiorRep_zero u x hx,interiorRep_zero u y hy,dist_self]
      positivity

#print axioms interiorRep_grad_uniform
#print axioms interiorRep_lipschitz
end SemidiskPhysical
