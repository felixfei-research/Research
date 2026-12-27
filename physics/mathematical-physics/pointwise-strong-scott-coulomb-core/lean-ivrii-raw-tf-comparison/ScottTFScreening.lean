import ScottTFNearKernel

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 1200000

def tfKineticNorm (tf:X→ℝ):ℝ:=(∫ y,tf y^((5:ℝ)/3))^((3:ℝ)/5)

def tfNearConst:ℝ:=(6*unitVolume)^((2:ℝ)/5)

/-- Actual Hölder inequality for the literal Coulomb convolution
with the near/far split at radius R. -/
theorem tf_screen_near_far (tf:X→ℝ)(hn:∀ y,0≤tf y)
    (hm:Measurable tf)(hI:Integrable tf)
    (hLp:MemLp tf (ENNReal.ofReal (5/3:ℝ)) volume)
    {R:ℝ}(hR:0<R)(x:X):
    Integrable (fun y=>tf y/dist x y) ∧
    0≤tfScreen tf x ∧
    tfScreen tf x≤tfKineticNorm tf*tfNearConst*R^((1:ℝ)/5)+(∫ y,tf y)/R:=by
  have H:=tf_near_kernel_Lp hR x
  have hh:(5/3:ℝ).HolderConjugate (5/2:ℝ):=Real.holderConjugate_iff.mpr (by norm_num)
  letI:ENNReal.HolderConjugate (ENNReal.ofReal (5/3:ℝ)) (ENNReal.ofReal (5/2:ℝ)):=hh.ennrealOfReal
  have hNear:Integrable (fun y=>tf y*tfNearKernel R x y):=hLp.integrable_mul H.1
  have hH:=integral_mul_le_Lp_mul_Lq_of_nonneg hh
    (ae_of_all _ hn) (ae_of_all _ (tf_near_kernel_nonneg R x)) hLp H.1
  rw [H.2] at hH
  have hP:(6*unitVolume*Real.sqrt R)^(1/(5/2:ℝ))=tfNearConst*R^((1:ℝ)/5):=by
    unfold tfNearConst
    rw [show (1/(5/2:ℝ))=2/5 by norm_num,Real.mul_rpow (mul_nonneg (by norm_num) unitVolume_pos.le) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow,←Real.rpow_mul hR.le]
    congr 1
    congr 1
    ring
  rw [hP,show (1/(5/3:ℝ))=3/5 by norm_num] at hH
  change (∫ y,tf y*tfNearKernel R x y)≤tfKineticNorm tf*(tfNearConst*R^((1:ℝ)/5)) at hH
  let f:=fun y:X=>if dist x y<R then 0 else tf y/dist x y
  have hF:Measurable f:=Measurable.ite
    (measurableSet_lt (measurable_const.dist measurable_id) measurable_const) measurable_const
    (hm.div (measurable_const.dist measurable_id))
  have hfBound:∀ y,0≤f y ∧ f y≤tf y/R:=by
    intro y
    dsimp [f]
    split
    · exact ⟨le_rfl,div_nonneg (hn _) hR.le⟩
    · rename_i H
      have hd:R≤dist x y:=le_of_not_gt H
      exact ⟨div_nonneg (hn _) dist_nonneg,div_le_div_of_nonneg_left (hn _) hR hd⟩
  have hFar:Integrable f:=(hI.div_const R).mono' hF.aestronglyMeasurable
    (ae_of_all _ (fun y=>by rw [Real.norm_of_nonneg (hfBound y).1];exact (hfBound y).2))
  have hFarBound:(∫ y,f y)≤(∫ y,tf y)/R:=by
    rw [←integral_div]
    exact integral_mono hFar (hI.div_const R) (fun y=>(hfBound y).2)
  have hSplit:(fun y=>tf y/dist x y)=(fun y=>tf y*tfNearKernel R x y+f y):=by
    funext y
    dsimp [f,tfNearKernel]
    split <;> simp [*,div_eq_mul_inv]
  refine ⟨?_,?_,?_⟩
  · rw [hSplit];exact hNear.add hFar
  · unfold tfScreen;exact integral_nonneg (fun y=>div_nonneg (hn _) dist_nonneg)
  · unfold tfScreen
    rw [hSplit,integral_add hNear hFar]
    exact (add_le_add hH hFarBound).trans (by ring_nf;exact le_rfl)

/-- Inserting the physical TF mass bound and L5/3 kinetic norm
gives the actual uniform screened Coulomb estimate at every point. -/
theorem tf_screen_from_kinetic_mass (tf:X→ℝ)(hn:∀ y,0≤tf y)
    (hm:Measurable tf)(hI:Integrable tf)
    (hLp:MemLp tf (ENNReal.ofReal (5/3:ℝ)) volume)
    {Z K:ℝ}(hZ:0<Z)(hK:0≤K)
    (hMass:(∫ y,tf y)≤Z)
    (hKin:tfKineticNorm tf≤K*Z^((7:ℝ)/5)):
    ∀ x,|tfScreen tf x|≤(K*tfNearConst+1)*Z^((4:ℝ)/3):=by
  intro x
  let R:=Z^(-(1:ℝ)/3)
  have hR:0<R:=Real.rpow_pos_of_pos hZ _
  have h:=tf_screen_near_far tf hn hm hI hLp hR x
  rw [abs_of_nonneg h.2.1]
  calc
    _≤tfKineticNorm tf*tfNearConst*R^((1:ℝ)/5)+(∫ y,tf y)/R:=h.2.2
    _≤K*Z^((7:ℝ)/5)*tfNearConst*R^((1:ℝ)/5)+Z/R:=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKin (by unfold tfNearConst;exact Real.rpow_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le) _)) (Real.rpow_nonneg hR.le _))
        (div_le_div_of_nonneg_right hMass hR.le)
    _=_:=by
      dsimp [R]
      rw [←Real.rpow_mul hZ.le,show (-(1:ℝ)/3)*(1/5)=-(1:ℝ)/15 by ring]
      rw [show K*Z^((7:ℝ)/5)*tfNearConst*Z^(-(1:ℝ)/15)=K*tfNearConst*(Z^((7:ℝ)/5)*Z^(-(1:ℝ)/15)) by ring,
        ←Real.rpow_add hZ,show (7:ℝ)/5+(-(1:ℝ)/15)=4/3 by ring]
      rw [show Z/Z^(-(1:ℝ)/3)=Z^((4:ℝ)/3) by
        calc
          _=Z^(1:ℝ)/Z^(-(1:ℝ)/3):=by rw [Real.rpow_one]
          _=_:=by rw [←Real.rpow_sub hZ];congr 1;ring]
      ring

end
end ScottKinetic
#print axioms ScottKinetic.tf_screen_near_far
#print axioms ScottKinetic.tf_screen_from_kinetic_mass
