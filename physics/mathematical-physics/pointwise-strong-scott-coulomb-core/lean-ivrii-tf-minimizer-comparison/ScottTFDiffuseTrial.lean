import ScottTFScreenChemicalEnergy

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 900000

def tfDiffuseTrial (N r:ℝ)(x:X):ℝ:=
  (ball (0:X) r).indicator (fun _=>N/(unitVolume*r^3)) x

theorem tf_diffuse_trial_nonneg {N r:ℝ}(hN:0≤N)(hr:0<r):
    ∀ x,0≤tfDiffuseTrial N r x:=by
  intro x
  unfold tfDiffuseTrial
  by_cases h:x∈ball (0:X) r
  · rw [indicator_of_mem h];exact div_nonneg hN (mul_nonneg unitVolume_pos.le (by positivity))
  · rw [indicator_of_notMem h]

theorem tf_diffuse_trial_measurable (N r:ℝ):Measurable (tfDiffuseTrial N r):=
  measurable_const.indicator measurableSet_ball

theorem tf_diffuse_trial_integrable (N r:ℝ):Integrable (tfDiffuseTrial N r):=by
  unfold tfDiffuseTrial
  apply (integrable_indicator_iff measurableSet_ball).mpr
  exact integrableOn_const measure_ball_lt_top.ne

/-- Exact power integral of normalized uniform ball trial density. -/
theorem tf_diffuse_trial_power {N r p:ℝ}(hN:0≤N)(hr:0<r)(hp:0<p):
    Integrable (fun x:X=>(tfDiffuseTrial N r x)^p) ∧
    (∫ x:X,(tfDiffuseTrial N r x)^p)=(N/(unitVolume*r^3))^p*(unitVolume*r^3):=by
  let c:=N/(unitVolume*r^3)
  have he:(fun x:X=>(tfDiffuseTrial N r x)^p)=(ball (0:X) r).indicator (fun _=>c^p):=by
    funext x
    unfold tfDiffuseTrial
    by_cases h:x∈ball (0:X) r
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h,Real.zero_rpow hp.ne']
  constructor
  · rw [he]
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact integrableOn_const measure_ball_lt_top.ne
  · rw [he,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,real_ball_volume 0 hr]
    ring

theorem tf_diffuse_trial_mass {N r:ℝ}(hN:0≤N)(hr:0<r):
    (∫ x:X,tfDiffuseTrial N r x)=N:=by
  have H:=(tf_diffuse_trial_power hN hr (show 0<(1:ℝ) by norm_num)).2
  simp only [Real.rpow_one] at H
  rw [H,div_mul_cancel₀ _ (mul_pos unitVolume_pos (by positivity:0<r^3)).ne']

theorem tf_diffuse_trial_Lp {N r:ℝ}(hN:0≤N)(hr:0<r):
    MemLp (tfDiffuseTrial N r) (ENNReal.ofReal (5/3:ℝ)) volume:=by
  apply (integrable_norm_rpow_iff (tf_diffuse_trial_measurable N r).aestronglyMeasurable
    (by norm_num) ENNReal.ofReal_ne_top).mp
  have E:(fun x:X=>‖tfDiffuseTrial N r x‖^((ENNReal.ofReal (5/3:ℝ)).toReal))=
      fun x:X=>(tfDiffuseTrial N r x)^((5:ℝ)/3):=by
    funext x
    rw [ENNReal.toReal_ofReal (by norm_num),Real.norm_of_nonneg (tf_diffuse_trial_nonneg hN hr x)]
  rw [E]
  exact (tf_diffuse_trial_power hN hr (by norm_num:0<(5:ℝ)/3)).1

theorem tf_diffuse_trial_kinetic {N r:ℝ}(hN:0≤N)(hr:0<r):
    (∫ x:X,(tfDiffuseTrial N r x)^((5:ℝ)/3))=
      N^((5:ℝ)/3)*unitVolume^(-(2:ℝ)/3)/r^2:=by
  rw [(tf_diffuse_trial_power hN hr (by norm_num:0<(5:ℝ)/3)).2]
  have hV:0<unitVolume:=unitVolume_pos
  have hB:0<unitVolume*r^3:=mul_pos hV (by positivity)
  rw [Real.div_rpow hN hB.le,div_eq_mul_inv,←Real.rpow_neg hB.le]
  calc
    _=N^((5:ℝ)/3)*((unitVolume*r^3)^(-(5:ℝ)/3)*(unitVolume*r^3)^(1:ℝ)):=by rw [Real.rpow_one];ring
    _=N^((5:ℝ)/3)*(unitVolume*r^3)^(-(2:ℝ)/3):=by rw [←Real.rpow_add hB];congr 2;ring
    _=_:=by
      rw [Real.mul_rpow hV.le (by positivity:r^3≥0),←Real.rpow_natCast_mul hr.le,
        show (3:ℕ)*(-(2:ℝ)/3)=-(2:ℝ) by norm_num,Real.rpow_neg hr.le,Real.rpow_ofNat]
      rw [div_eq_mul_inv]
      ring

theorem tf_diffuse_trial_kinetic_norm {N r:ℝ}(hN:0≤N)(hr:0<r):
    tfKineticNorm (tfDiffuseTrial N r)=N*unitVolume^(-(2:ℝ)/5)*r^(-(6:ℝ)/5):=by
  unfold tfKineticNorm
  rw [tf_diffuse_trial_kinetic hN hr,Real.div_rpow (mul_nonneg (Real.rpow_nonneg hN _) (Real.rpow_nonneg unitVolume_pos.le _)) (sq_nonneg r),
    Real.mul_rpow (Real.rpow_nonneg hN _) (Real.rpow_nonneg unitVolume_pos.le _),
    ←Real.rpow_mul hN,←Real.rpow_mul unitVolume_pos.le,←Real.rpow_natCast_mul hr.le]
  rw [show (5:ℝ)/3*(3/5)=1 by norm_num,show (-(2:ℝ)/3)*(3/5)=-(2:ℝ)/5 by ring,
    show (2:ℕ)*((3:ℝ)/5)=6/5 by norm_num,Real.rpow_one,
    div_eq_mul_inv,←Real.rpow_neg hr.le]
  rw [show -((6:ℝ)/5)=-(6:ℝ)/5 by ring]

end
end ScottKinetic
#print axioms ScottKinetic.tf_diffuse_trial_nonneg
#print axioms ScottKinetic.tf_diffuse_trial_measurable
#print axioms ScottKinetic.tf_diffuse_trial_integrable
#print axioms ScottKinetic.tf_diffuse_trial_power
#print axioms ScottKinetic.tf_diffuse_trial_mass
#print axioms ScottKinetic.tf_diffuse_trial_Lp
#print axioms ScottKinetic.tf_diffuse_trial_kinetic
#print axioms ScottKinetic.tf_diffuse_trial_kinetic_norm
