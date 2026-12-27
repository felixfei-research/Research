import ScottTFDiffuseTrial
import Mathlib.MeasureTheory.Integral.Prod

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

theorem tf_screen_measurable (tf:X→ℝ)(hm:Measurable tf):Measurable (tfScreen tf):=by
  have H:Measurable (fun p:X×X=>tf p.2/dist p.1 p.2):=(hm.comp measurable_snd).div (measurable_fst.dist measurable_snd)
  exact H.stronglyMeasurable.integral_prod_right'.measurable

def tfDiffuseScreenCoeff (N:ℝ):ℝ:=N*(unitVolume^(-(2:ℝ)/5)*tfNearConst+1)

theorem tf_diffuse_screen {N r:ℝ}(hN:0≤N)(hr:0<r):
    ∀ x,0≤tfScreen (tfDiffuseTrial N r) x ∧
      tfScreen (tfDiffuseTrial N r) x≤tfDiffuseScreenCoeff N/r:=by
  intro x
  have H:=tf_screen_near_far (tfDiffuseTrial N r) (tf_diffuse_trial_nonneg hN hr) (tf_diffuse_trial_measurable N r)
    (tf_diffuse_trial_integrable N r) (tf_diffuse_trial_Lp hN hr) hr x
  refine ⟨H.2.1,H.2.2.trans ?_⟩
  rw [tf_diffuse_trial_kinetic_norm hN hr,tf_diffuse_trial_mass hN hr]
  unfold tfDiffuseScreenCoeff
  apply le_of_eq
  calc
    _=N*unitVolume^(-(2:ℝ)/5)*tfNearConst*(r^(-(6:ℝ)/5)*r^((1:ℝ)/5))+N/r:=by ring
    _=_:=by rw [←Real.rpow_add hr,show -(6:ℝ)/5+1/5=-1 by ring,Real.rpow_neg_one];ring

theorem tf_diffuse_hartree {N r:ℝ}(hN:0≤N)(hr:0<r):
    tfHartreeEnergy (tfDiffuseTrial N r)≤tfDiffuseScreenCoeff N*N/(2*r):=by
  let f:=tfDiffuseTrial N r
  let C:=tfDiffuseScreenCoeff N/r
  have hF:Integrable f:=tf_diffuse_trial_integrable N r
  have hS:=tf_diffuse_screen hN hr
  have hp:∀ x,0≤f x*tfScreen f x ∧ f x*tfScreen f x≤C*f x:=by
    intro x
    have h:=hS x
    exact ⟨mul_nonneg (tf_diffuse_trial_nonneg hN hr x) h.1,
      (mul_le_mul_of_nonneg_left h.2 (tf_diffuse_trial_nonneg hN hr x)).trans (by rw [mul_comm])⟩
  have hm:Measurable (fun x=>f x*tfScreen f x):=(tf_diffuse_trial_measurable N r).mul (tf_screen_measurable f (tf_diffuse_trial_measurable N r))
  have hI:Integrable (fun x=>f x*tfScreen f x):=(hF.const_mul C).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (hp x).1];exact (hp x).2))
  have hInt:=integral_mono hI (hF.const_mul C) (fun x=>(hp x).2)
  rw [integral_const_mul] at hInt
  change (∫ x,f x*tfScreen f x)≤C*(∫ x,tfDiffuseTrial N r x) at hInt
  rw [tf_diffuse_trial_mass hN hr] at hInt
  unfold tfHartreeEnergy
  change (∫ x,f x*tfScreen f x)/2≤_
  calc
    _≤(C*N)/2:=div_le_div_of_nonneg_right hInt (by norm_num)
    _=_:=by dsimp [C];ring

def tfPhysicalEnergy {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ)(f:X→ℝ):ℝ:=
  k*(∫ y,f y^((5:ℝ)/3))+tfHartreeEnergy f-(∑ j,α j*Z*tfScreen f (R j))

theorem tf_diffuse_energy_upper {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    {N r Z k:ℝ}(hN:0≤N)(hr:0<r)(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j):
    tfPhysicalEnergy R α Z k (tfDiffuseTrial N r)≤
      (k*N^((5:ℝ)/3)*unitVolume^(-(2:ℝ)/3))/r^2+
        (tfDiffuseScreenCoeff N*N/2)/r:=by
  have hAt:0≤∑ j,α j*Z*tfScreen (tfDiffuseTrial N r) (R j):=
    Finset.sum_nonneg (fun j _=>mul_nonneg (mul_nonneg (ha j) hZ.le) ((tf_diffuse_screen hN hr (R j)).1))
  unfold tfPhysicalEnergy
  rw [tf_diffuse_trial_kinetic hN hr]
  have hH:=tf_diffuse_hartree hN hr
  calc
    _≤k*(N^((5:ℝ)/3)*unitVolume^(-(2:ℝ)/3)/r^2)+tfDiffuseScreenCoeff N*N/(2*r):=by linarith only [hAt,hH]
    _=_:=by ring

/-- Direct variational diffuse trial: when the TF functional
minimizes over nonnegative integrable L^{5/3} densities at the
same mass, its actual energy is nonpositive. -/
theorem tf_energy_nonpositive_from_min {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    (tf:X→ℝ){N Z k:ℝ}(hN:0≤N)(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)
    (hMin:∀ f:X→ℝ,Measurable f→(∀ x,0≤f x)→Integrable f→
      MemLp f (ENNReal.ofReal (5/3:ℝ)) volume→(∫ x,f x)=N→
      tfPhysicalEnergy R α Z k tf≤tfPhysicalEnergy R α Z k f):
    tfPhysicalEnergy R α Z k tf≤0:=by
  let E:=tfPhysicalEnergy R α Z k tf
  let A:=k*N^((5:ℝ)/3)*unitVolume^(-(2:ℝ)/3)
  let B:=tfDiffuseScreenCoeff N*N/2
  have hA:0≤A:=mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg hN _)) (Real.rpow_nonneg unitVolume_pos.le _)
  have hB:0≤B:=by
    unfold B tfDiffuseScreenCoeff tfNearConst
    have hV:0<unitVolume:=unitVolume_pos
    positivity
  by_contra! H
  let r:=1+(A+B)/E
  have hE:0<E:=H
  have hr1:1≤r:=by dsimp [r];linarith [div_nonneg (add_nonneg hA hB) hE.le]
  have hr:0<r:=zero_lt_one.trans_le hr1
  have hL:=hMin (tfDiffuseTrial N r) (tf_diffuse_trial_measurable N r)
    (tf_diffuse_trial_nonneg hN hr) (tf_diffuse_trial_integrable N r)
    (tf_diffuse_trial_Lp hN hr) (tf_diffuse_trial_mass hN hr)
  have hU:=tf_diffuse_energy_upper R α hN hr hZ hk ha
  have hBnd:E≤A/r^2+B/r:=hL.trans hU
  have hrr:r≤r^2:=by nlinarith only [hr1,sq_nonneg (r-1)]
  have hR:A/r^2≤A/r:=div_le_div_of_nonneg_left hA hr hrr
  have hE2:E≤(A+B)/r:=by
    calc
      _≤A/r+B/r:=hBnd.trans (add_le_add_right hR _)
      _=_:=by ring
  have hLast:E*r≤A+B:=(le_div_iff₀ hr).mp hE2
  have hExact:E*r=E+A+B:=by dsimp [r];field_simp [hE.ne'] <;> ring
  linarith only [hLast,hExact,hE]

end
end ScottKinetic
#print axioms ScottKinetic.tf_screen_measurable
#print axioms ScottKinetic.tf_diffuse_screen
#print axioms ScottKinetic.tf_diffuse_hartree
#print axioms ScottKinetic.tf_diffuse_energy_upper
#print axioms ScottKinetic.tf_energy_nonpositive_from_min
