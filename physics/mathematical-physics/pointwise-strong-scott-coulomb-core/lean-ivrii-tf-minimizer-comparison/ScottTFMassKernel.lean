import ScottTFScreenFromEnergy

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 1300000

def tfMassRadialPow (R r:ℝ):ℝ:=if r<R then r^(-(3:ℝ)/2) else 0

/-- Exact one-dimensional weighted radial integral of the
3D Coulomb kernel to exponent 3/2 on a near ball. -/
theorem tf_mass_radial_integral {R:ℝ}(hR:0<R):
    IntegrableOn (fun r:ℝ=>r^2*tfMassRadialPow R r) (Ioi 0) ∧
    (∫ r in Ioi 0,r^2*tfMassRadialPow R r)= (2/3)*R^((3:ℝ)/2):=by
  have hI:= (intervalIntegral.integrableOn_Ioo_rpow_iff (s:=(1:ℝ)/2) hR).mpr (by norm_num)
  have he:EqOn (fun r:ℝ=>r^2*tfMassRadialPow R r)
    ((Iio R).indicator (fun r:ℝ=>r^((1:ℝ)/2))) (Ioi 0):=by
    intro r hr
    have hr0:0<r:=hr
    change r^2*(if r<R then r^(-(3:ℝ)/2) else 0)=(Iio R).indicator (fun r:ℝ=>r^((1:ℝ)/2)) r
    by_cases h:r<R
    · rw [if_pos h,indicator_of_mem (mem_Iio.2 h)]
      change r^2*r^(-(3:ℝ)/2)=r^((1:ℝ)/2)
      rw [←Real.rpow_natCast,←Real.rpow_add hr0]
      congr 1
      norm_num
    · rw [if_neg h,indicator_of_notMem (fun H=>h (mem_Iio.1 H)),mul_zero]
  have hh:IntegrableOn ((Iio R).indicator (fun r:ℝ=>r^((1:ℝ)/2))) (Ioi 0):=by
    have hset:Iio R∩Ioi (0:ℝ)=Ioo 0 R:=by ext r;simp [and_comm]
    change Integrable ((Iio R).indicator (fun r:ℝ=>r^((1:ℝ)/2))) (volume.restrict (Ioi 0))
    apply (integrable_indicator_iff measurableSet_Iio).2
    change Integrable (fun r:ℝ=>r^((1:ℝ)/2)) ((volume.restrict (Ioi 0)).restrict (Iio R))
    rw [Measure.restrict_restrict measurableSet_Iio,hset]
    exact hI
  constructor
  · exact hh.congr_fun he.symm measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi he,
      integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    change (∫ r in Iio R∩Ioi 0,r^((1:ℝ)/2))=_
    rw [show Iio R∩Ioi 0=Ioo 0 R by ext r;simp [and_comm],
      ←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by norm_num : -1< (1:ℝ)/2))]
    rw [Real.zero_rpow (by norm_num:(1:ℝ)/2+1≠0)]
    rw [show (1:ℝ)/2+1=3/2 by norm_num]
    ring

/-- Actual Euclidean near kernel L^{3/2} integral at the origin. -/
theorem tf_mass_radial_pow_integral {R:ℝ}(hR:0<R):
    Integrable (fun x:X=>tfMassRadialPow R ‖x‖) ∧
    (∫ x:X,tfMassRadialPow R ‖x‖)=2*unitVolume*R^((3:ℝ)/2):=by
  have H:=tf_mass_radial_integral hR
  constructor
  · rw [integrable_fun_norm_addHaar volume]
    simpa [finrank_euclideanSpace_fin,smul_eq_mul] using H.1
  · rw [integral_fun_norm_addHaar volume (tfMassRadialPow R)]
    simp only [finrank_euclideanSpace_fin,Nat.reduceSubDiff,nsmul_eq_mul,smul_eq_mul]
    change 3*(unitVolume*(∫ r in Ioi 0,r^2*tfMassRadialPow R r))=_
    rw [H.2]
    ring

theorem tf_mass_kernel_pow_eq (R:ℝ)(x y:X):
    (tfNearKernel R x y)^((3:ℝ)/2)=tfMassRadialPow R ‖y-x‖:=by
  unfold tfNearKernel tfMassRadialPow
  rw [dist_comm x y,dist_eq_norm]
  split
  · rename_i h
    rw [←Real.rpow_neg_one,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  · rename_i h
    rw [Real.zero_rpow (by norm_num:((3:ℝ)/2)≠0)]

/-- The exact translated near-kernel mass moment of exponent 3/2, including
integrability with respect to the physical Lebesgue measure. -/
theorem tf_mass_kernel_integral {R:ℝ}(hR:0<R)(x:X):
    Integrable (fun y:X=>(tfNearKernel R x y)^((3:ℝ)/2)) ∧
    (∫ y:X,(tfNearKernel R x y)^((3:ℝ)/2))=2*unitVolume*R^((3:ℝ)/2):=by
  let f:X→ℝ:=fun y=>tfMassRadialPow R ‖y‖
  have H:=tf_mass_radial_pow_integral hR
  have hm:Measurable (affineCoordinate 1 x):=affine_coordinate_measurable 1 x
  have hMP:Measure.map (affineCoordinate 1 x) (volume:Measure X)=volume:=by
    rw [affine_coordinate_measure (by norm_num:0<(1:ℝ)) x]
    simp
  have hEq:(fun y:X=>(tfNearKernel R x y)^((3:ℝ)/2))=f ∘ affineCoordinate 1 x:=by
    funext y
    rw [tf_mass_kernel_pow_eq]
    simp [f,affineCoordinate]
  have hInt:Integrable f (Measure.map (affineCoordinate 1 x) (volume:Measure X)):=by rw [hMP];exact H.1
  have hComp:Integrable (f ∘ affineCoordinate 1 x) (volume:Measure X):=
    (integrable_map_measure hInt.aestronglyMeasurable hm.aemeasurable).mp hInt
  constructor
  · rw [hEq];exact hComp
  · rw [hEq]
    change (∫ y:X,f (affineCoordinate 1 x y))=_
    have hF:Measurable f:=by
      dsimp [f,tfMassRadialPow]
      apply Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      · fun_prop
      · exact measurable_const
    rw [←integral_map_of_stronglyMeasurable hm hF.stronglyMeasurable]
    rw [hMP]
    exact H.2

end
end ScottKinetic
#print axioms ScottKinetic.tf_mass_radial_integral
#print axioms ScottKinetic.tf_mass_radial_pow_integral
#print axioms ScottKinetic.tf_mass_kernel_pow_eq
#print axioms ScottKinetic.tf_mass_kernel_integral
