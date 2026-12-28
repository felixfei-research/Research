import ScottTFProbeAsymptotics

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

theorem tf_probe_kinetic_limit {f:X→ℝ}(hf:TFDensity f):
    Tendsto (fun r:ℝ=>r*(∫ x,f x^((2:ℝ)/3)*tfDilatedProbe r x)) atTop (𝓝 0):=by
  let p:=fun x:X=>f x^((2:ℝ)/3)
  have hp0:∀ x:X,0≤p x:=fun x=>Real.rpow_nonneg (hf.nonneg x) _
  have hpPow:∀ x:X,p x^((5:ℝ)/2)=f x^((5:ℝ)/3):=by
    intro x
    unfold p
    rw [←Real.rpow_mul (hf.nonneg x)];congr 1;ring
  have hI0:Integrable (fun x:X=>f x^((5:ℝ)/3)):=by
    simpa [Real.norm_of_nonneg (hf.nonneg _),ENNReal.toReal_ofReal (by norm_num:(0:ℝ)≤5/3)] using (hf.lp.integrable_norm_rpow (by simp) (by simp))
  have hpLp:MemLp p (ENNReal.ofReal (5/2:ℝ)) volume:=by
    apply (integrable_norm_rpow_iff (hf.meas.pow_const _).aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).mp
    have E:(fun x:X=>‖p x‖^((ENNReal.ofReal (5/2:ℝ)).toReal))=fun x=>f x^((5:ℝ)/3):=by
      funext x
      rw [Real.norm_of_nonneg (hp0 x),ENNReal.toReal_ofReal (by norm_num)]
      exact hpPow x
    rw [E];exact hI0
  let K:=(∫ x,f x^((5:ℝ)/3))^((2:ℝ)/5)*unitVolume*unitVolume^(-(2:ℝ)/5)
  have hbound:∀ᶠ r:ℝ in atTop, r*(∫ x,p x*tfDilatedProbe r x)≤K*r^(-(1:ℝ)/5):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    let g:=tfDiffuseTrial 1 r
    have hg:TFDensity g:=⟨tf_diffuse_trial_nonneg (by norm_num) hr,tf_diffuse_trial_measurable 1 r,
      tf_diffuse_trial_integrable 1 r,tf_diffuse_trial_Lp (by norm_num) hr⟩
    have hH:=integral_mul_le_Lp_mul_Lq_of_nonneg ((Real.holderConjugate_iff.mpr (by norm_num)):(5/2:ℝ).HolderConjugate (5/3:ℝ))
      (ae_of_all _ hp0) (ae_of_all _ hg.nonneg) hpLp hg.lp
    simp only [hpPow,show (1/(5/2:ℝ))=2/5 by norm_num,show (1/(5/3:ℝ))=3/5 by norm_num] at hH
    change (∫ x,p x*g x)≤(∫ x,f x^((5:ℝ)/3))^((2:ℝ)/5)*tfKineticNorm g at hH
    have hI:Integrable (fun x=>p x*g x):=tf_power_cross_integrable hf hg
    have hI':Integrable (fun x=>p x*tfDilatedProbe r x):=tf_power_cross_integrable hf (tf_dilated_probe_admissible hr)
    have hm: (∫ x,p x*tfDilatedProbe r x)≤unitVolume*(∫ x,p x*g x):=by
      rw [←integral_const_mul]
      apply integral_mono hI' (hI.const_mul unitVolume)
      intro x
      calc
        _≤p x*(unitVolume*g x):=mul_le_mul_of_nonneg_left (tf_dilated_probe_bound hr x).2 (hp0 x)
        _=_:=by ring
    have hR:tfKineticNorm g=1*unitVolume^(-(2:ℝ)/5)*r^(-(6:ℝ)/5):=tf_diffuse_trial_kinetic_norm (by norm_num) hr
    rw [hR,one_mul] at hH
    calc
      _≤r*(unitVolume*(∫ x,p x*g x)):=mul_le_mul_of_nonneg_left hm hr.le
      _≤r*(unitVolume*((∫ x,f x^((5:ℝ)/3))^((2:ℝ)/5)*(unitVolume^(-(2:ℝ)/5)*r^(-(6:ℝ)/5)))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH unitVolume_pos.le) hr.le
      _=K*(r^(1:ℝ)*r^(-(6:ℝ)/5)):=by rw [Real.rpow_one];dsimp [K];ring
      _=_:=by rw [←Real.rpow_add hr,show (1:ℝ)+(-(6:ℝ)/5)=-(1:ℝ)/5 by ring]
  have hT:Tendsto (fun r:ℝ=>r^(-(1:ℝ)/5)) atTop (𝓝 0):=by
    have H:= (Real.continuous_rpow_const (q:=1/5) (by norm_num)).continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜:=ℝ))
    rw [Real.zero_rpow (by norm_num)] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change r⁻¹ ^ (1/5:ℝ)=r^(-(1:ℝ)/5)
    rw [Real.inv_rpow hr.le,show -(1:ℝ)/5=-(1/5) by ring,Real.rpow_neg hr.le]
  have hK:Tendsto (fun r:ℝ=>K*r^(-(1:ℝ)/5)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=K)).mul hT
  apply squeeze_zero' (g:=fun r=>K*r^(-(1:ℝ)/5)) ?_ hbound hK
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact mul_nonneg hr.le (integral_nonneg (fun x=>mul_nonneg (hp0 x) (tf_dilated_probe_bound hr x).1))

/-- Any actual minimizer of the physical mass-capped TF energy at or
below total positive nuclear charge must saturate the cap. This proof
uses a global diffuse screening probe, not a pre-assumed Euler mass law.
It reduces fixed-mass existence to relaxed-mass existence. -/
theorem tf_relaxed_minimizer_mass_saturation {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k N:ℝ)
    {f:X→ℝ}(hf:TFDensity f)(hcap:(∫ x,f x)≤N)(hcharge:N≤∑ j,α j*Z)
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)≤N→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    (∫ x,f x)=N:=by
  by_contra hne
  have hslack:(∫ x,f x)<N:=lt_of_le_of_ne hcap hne
  have hAE:∀ᵐ x:X ∂volume,0≤tfEulerField R α Z k f x:=
    (tf_relaxed_actual_euler_complementarity R α Z k N hf hslack hMin).1
  let C:=tfScreen tfScreenProbe 0
  have hC:0<C:=tf_probe_screen_center_pos
  have hneg:C*((∫ x,f x)-(∑ j,α j*Z))<0:=mul_neg_of_pos_of_neg hC (sub_neg.mpr (hslack.trans_le hcharge))
  have hK:= (tendsto_const_nhds (x:=k*(5/3:ℝ))).mul (tf_probe_kinetic_limit hf)
  have hA:=tf_probe_cross_limit hf
  have hB:=tf_probe_nuclear_limit R α Z
  have H: Tendsto (fun r:ℝ=>r*(∫ x,tfEulerField R α Z k f x*tfDilatedProbe r x)) atTop
      (𝓝 (C*((∫ x,f x)-(∑ j,α j*Z)))):=by
    have HT:= (hK.add hA).sub hB
    simp only [mul_zero,zero_add] at HT
    rw [←mul_sub] at HT
    apply HT.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [tf_euler_test_integral R α Z k hf (tf_dilated_probe_admissible hr)]
    rw [show (fun x=> (5/3:ℝ)*f x^((2:ℝ)/3)*tfDilatedProbe r x)=fun x=>(5/3:ℝ)*(f x^((2:ℝ)/3)*tfDilatedProbe r x) by funext x;ring,integral_const_mul]
    ring
  have hNon:∀ᶠ r:ℝ in atTop,0≤r*(∫ x,tfEulerField R α Z k f x*tfDilatedProbe r x):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    apply mul_nonneg hr.le
    exact integral_nonneg_of_ae (hAE.mono (fun x hx=>mul_nonneg hx (tf_dilated_probe_bound hr x).1))
  exact (not_le_of_gt hneg) (ge_of_tendsto H hNon)

end
end ScottKinetic
#print axioms ScottKinetic.tf_probe_kinetic_limit
#print axioms ScottKinetic.tf_relaxed_minimizer_mass_saturation
