import ScottTFEulerComplementarity
import ScottPhysicalScottFromIvriiTFMinimizer

namespace ScottKinetic
noncomputable section
open ScottActual ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1300000

/-- The kinetic coefficient consistent with the literal Weyl coefficient
in the Strong Scott manuscript. -/
def tfPhysicalKineticCoeff : ℝ := (3/5:ℝ)*(tfWeylCoeff)^(-(2:ℝ)/3)

theorem tf_physical_kinetic_coeff_pos : 0<tfPhysicalKineticCoeff :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos tf_weyl_coeff_pos _)

theorem tf_physical_kinetic_coeff_normalization : tfPhysicalKineticCoeff*(5/3:ℝ)*tfWeylCoeff^((2:ℝ)/3)=1:=by
  unfold tfPhysicalKineticCoeff
  rw [show -(2:ℝ)/3=-(2/3:ℝ) by ring,Real.rpow_neg tf_weyl_coeff_pos.le]
  have h:0<tfWeylCoeff^((2:ℝ)/3):=Real.rpow_pos_of_pos tf_weyl_coeff_pos _
  field_simp [h.ne']
  <;> ring

theorem tf_screen_ae_eq {f g:X→ℝ}(hfg:f=ᶠ[ae volume]g):∀ x,tfScreen f x=tfScreen g x:=by
  intro x
  unfold tfScreen
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]

theorem tf_energy_ae_eq {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f g:X→ℝ}(hfg:f=ᶠ[ae volume]g):
    tfPhysicalEnergy R α Z k f=tfPhysicalEnergy R α Z k g:=by
  have hS:=tf_screen_ae_eq hfg
  have hK:(∫ x,f x^((5:ℝ)/3))=∫ x,g x^((5:ℝ)/3):=integral_congr_ae (by filter_upwards [hfg] with x hx; rw [hx])
  have hH:tfHartreeEnergy f=tfHartreeEnergy g:=by
    unfold tfHartreeEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx,hS x]
  unfold tfPhysicalEnergy
  rw [hK,hH]
  simp only [hS]

theorem tf_euler_weyl_ae {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f:X→ℝ}(hf:TFDensity f)(hk:0<k)
    (hkn:k*(5/3:ℝ)*tfWeylCoeff^((2:ℝ)/3)=1)(hN:0<∫ x,f x)
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)=(∫ x,f x)→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    ∃ ν:ℝ, f=ᶠ[ae volume] (fun x=>tfWeylDensity (tfEffectivePotential R α Z f ν x)):=by
  obtain ⟨ν,hlo,heq⟩:=tf_actual_euler_complementarity R α Z k hf hN hMin
  refine ⟨ν,?_⟩
  filter_upwards [hlo,heq] with x hL hE
  let u:=tfEffectivePotential R α Z f ν x
  have hC:0<tfWeylCoeff:=tf_weyl_coeff_pos
  have hA:0<k*(5/3:ℝ):=mul_pos hk (by norm_num)
  by_cases hp:0<f x
  · have hh:=hE hp
    have hU:u=k*(5/3:ℝ)*f x^((2:ℝ)/3):=by
      dsimp [u,tfEffectivePotential]
      unfold tfEulerField at hh
      linarith
    have hu:0<u:=hU.symm ▸ mul_pos hA (Real.rpow_pos_of_pos hp _)
    change f x=tfWeylDensity u
    unfold tfWeylDensity
    rw [max_eq_right hu.le]
    apply (Real.rpow_left_inj hp.le (mul_nonneg hC.le (Real.rpow_nonneg hu.le _)) (show (2:ℝ)/3≠0 by norm_num)).mp
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hu.le _),←Real.rpow_mul hu.le]
    rw [show (3:ℝ)/2*(2/3)=1 by ring,Real.rpow_one,hU]
    have hkn':tfWeylCoeff^((2:ℝ)/3)*(k*(5/3:ℝ))=1:=by linarith only [hkn,show tfWeylCoeff^((2:ℝ)/3)*(k*(5/3:ℝ))=k*(5/3:ℝ)*tfWeylCoeff^((2:ℝ)/3) by ring]
    rw [←mul_assoc,hkn',one_mul]
  · have hz:f x=0:=le_antisymm (le_of_not_gt hp) (hf.nonneg _)
    have hu:u≤0:=by
      unfold tfEulerField at hL
      rw [hz,Real.zero_rpow (show (2:ℝ)/3≠0 by norm_num),mul_zero,zero_add] at hL
      dsimp [u,tfEffectivePotential]
      linarith
    change f x=tfWeylDensity u
    rw [hz,tfWeylDensity,max_eq_left hu,Real.zero_rpow (show (3:ℝ)/2≠0 by norm_num),mul_zero]

/-- A pointwise canonical representative satisfies the literal Euler-Weyl
formula everywhere; it is the same minimizer modulo a.e. equality. This
handles the original Scott interface without imposing pointwise regularity
on a prechosen TF representative. -/
theorem tf_minimizer_canonical_euler {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f:X→ℝ}
    (hf:TFDensity f)(hk:0<k)(hkn:k*(5/3:ℝ)*tfWeylCoeff^((2:ℝ)/3)=1)(hN:0<∫ x,f x)
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)=(∫ x,f x)→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    ∃ g:X→ℝ,∃ ν:ℝ, f=ᶠ[ae volume]g ∧ TFDensity g ∧ (∫ x,g x)=(∫ x,f x) ∧
      (∀ x,g x=tfWeylDensity (tfEffectivePotential R α Z g ν x)) ∧
      (∀ h:X→ℝ,TFDensity h→(∫ x,h x)=(∫ x,g x)→tfPhysicalEnergy R α Z k g≤tfPhysicalEnergy R α Z k h):=by
  obtain ⟨ν,hfg⟩:=tf_euler_weyl_ae R α Z k hf hk hkn hN hMin
  let g:=fun x=>tfWeylDensity (tfEffectivePotential R α Z f ν x)
  change f=ᶠ[ae volume]g at hfg
  have hGm:Measurable g:=by
    unfold g tfWeylDensity tfEffectivePotential
    exact measurable_const.mul (((measurable_const.max (((tf_bare_measurable R α Z).sub (tf_screen_measurable f hf.meas)).add measurable_const))).pow_const _)
  have hg:TFDensity g:=⟨fun x=>mul_nonneg tf_weyl_coeff_pos.le (Real.rpow_nonneg (le_max_left _ _) _), hGm,hf.int.congr hfg,(memLp_congr_ae hfg).mp hf.lp⟩
  have hm:(∫ x,g x)=(∫ x,f x):=(integral_congr_ae hfg).symm
  refine ⟨g,ν,hfg,hg,hm,?_,?_⟩
  · intro x
    change tfWeylDensity (tfEffectivePotential R α Z f ν x)=tfWeylDensity (tfEffectivePotential R α Z g ν x)
    unfold tfEffectivePotential
    rw [tf_screen_ae_eq hfg x]
  · intro h hh hmass
    rw [←tf_energy_ae_eq R α Z k hfg]
    exact hMin h hh (hmass.trans hm)

/-- The cited physical outer L¹ comparison is representative-independent. -/
theorem tf_ivrii_outer_ae {ι:Type*}(rho f g:X→ℝ)(R:ι→X)(Z δ A:ℝ)
    (hfg:f=ᶠ[ae volume]g)(h:IvriiOuterFirstBranchInput rho f R Z δ A):
    IvriiOuterFirstBranchInput rho g R Z δ A:=by
  constructor
  intro m p r
  dsimp only
  intro hnear hlow hhigh hrad hradhi
  obtain ⟨hi,hb⟩:=h.comparison m p r hnear hlow hhigh hrad hradhi
  have H:(fun x=>|rho x-f x|)=ᶠ[ae ((volume:Measure X).restrict (ball p r))] (fun x=>|rho x-g x|):=
    ae_restrict_of_ae (by filter_upwards [hfg] with x hx;rw [hx])
  refine ⟨hi.congr_fun_ae H,?_⟩
  rw [←integral_congr_ae H]
  exact hb

end
end ScottKinetic
#print axioms ScottKinetic.tf_physical_kinetic_coeff_pos
#print axioms ScottKinetic.tf_physical_kinetic_coeff_normalization
#print axioms ScottKinetic.tf_screen_ae_eq
#print axioms ScottKinetic.tf_energy_ae_eq
#print axioms ScottKinetic.tf_euler_weyl_ae
#print axioms ScottKinetic.tf_minimizer_canonical_euler
#print axioms ScottKinetic.tf_ivrii_outer_ae
