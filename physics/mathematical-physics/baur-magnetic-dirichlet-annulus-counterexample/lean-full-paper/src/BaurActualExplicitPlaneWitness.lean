import BaurActualPlaneIntegral

/-! The literal three trial states of the explicit annulus in the
manuscript. The logarithmic seam is handled by the genuine radial
interval split and null-set integral congruence, rather than assuming
global differentiability. The resulting planar norm and covariant
energy are the previously proved physical radial integrals. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualExplicitEta (m:ℕ) : ℝ→ℝ := if m=0 then eta0 else etaTail
def actualExplicitEtaD (m:ℕ) (x:ℝ):ℝ :=
  if m=0 then if x<1 then logD x else 0 else tailD x
def actualExplicitU (B:ℝ) (m:ℕ):ℝ→ℝ:=
  actualRadialTrial B m (actualProfile (actualExplicitEta m))
def actualExplicitD (B:ℝ) (m:ℕ):ℝ→ℝ:=
  actualRadialTrialDerivative B m (actualProfile (actualExplicitEta m))
    (actualProfileD (actualExplicitEta m) (actualExplicitEtaD m))

theorem actual_X_strictMonoOn (B:ℝ) (hB:0<B):StrictMonoOn (actualX B) (Ici 0):=by
  intro r hr s hs hrs
  have hp:0<(s-r)*(s+r):=mul_pos (sub_pos.mpr hrs) (by linarith [show 0≤r from hr])
  have hsq:r^2<s^2:=by nlinarith
  unfold actualX
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq hB) (by norm_num)

theorem actual_X_open_interval (B l u:ℝ) (hB:0<B) (hl:0<l) (hlu:l≤u)
    (r:ℝ) (hr:r∈Ioo (actualRadius B l) (actualRadius B u)):
    actualX B r∈Ioo l u:=by
  have hm:=actual_X_strictMonoOn B hB
  have hrl:0<actualRadius B l:=actual_radius_positive B l hB hl
  have hru:0<actualRadius B u:=actual_radius_positive B u hB (hl.trans_le hlu)
  constructor
  · have h:=hm (show actualRadius B l∈Ici 0 from hrl.le)
      (show r∈Ici 0 from hrl.le.trans hr.1.le) hr.1
    rwa [actual_X_radius B l hB hl.le] at h
  · have h:=hm (show r∈Ici 0 from hrl.le.trans hr.1.le)
      (show actualRadius B u∈Ici 0 from hru.le) hr.2
    rwa [actual_X_radius B u hB (hl.le.trans hlu)] at h

theorem actual_radius_strict (B l u:ℝ) (hB:0<B) (hl:0≤l) (hlu:l<u):
    actualRadius B l<actualRadius B u:=by
  unfold actualRadius
  exact Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlu (by norm_num)) hB)

theorem actual_eta_explicit_derivative (m:ℕ) (x:ℝ) (hx:x∈Ioo a b) (hs:x≠1):
    HasDerivAt (actualExplicitEta m) (actualExplicitEtaD m x) x:=by
  by_cases hm:m=0
  · subst m
    by_cases hl:x<1
    · simp only [actualExplicitEta,actualExplicitEtaD,if_true,if_pos hl]
      apply (physical_log_cutoff_derivative x (a_pos.trans hx.1)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hx.1 hl] with t ht
      exact physical_log_eta_eq_left t ⟨ht.1.le,ht.2.le⟩
    · have hr:1<x:=lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hs)
      simp only [actualExplicitEta,actualExplicitEtaD,if_true,if_neg hl]
      apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hr hx.2] with t ht
      exact physical_log_eta_eq_right t ⟨ht.1.le,ht.2.le⟩
  · simp only [actualExplicitEta,actualExplicitEtaD,if_neg hm]
    exact physical_tail_derivative x (a_pos.trans hx.1)

theorem actual_explicit_radial_derivative (B:ℝ) (hB:0<B) (m:ℕ) (r:ℝ)
    (hr:r∈Ioo (actualRadius B a) (actualRadius B b)) (hs:r≠actualRadius B 1):
    HasDerivAt (actualExplicitU B m) (actualExplicitD B m r) r:=by
  have hab:a≤b:=by linarith [a_lt_one,b_bounds.1]
  have hrp:0<r:=(actual_radius_positive B a hB a_pos).trans hr.1
  have hx:=actual_X_open_interval B a b hB a_pos hab r hr
  have hn:actualX B r≠1:=by
    intro he
    have h:=actual_X_radius B 1 hB zero_le_one
    have hinj:InjOn (actualX B) (Ici 0):=(actual_X_strictMonoOn B hB).injOn
    exact hs (hinj hrp.le (actual_radius_positive B 1 hB one_pos).le (he.trans h.symm))
  exact actual_radial_trial_derivative B m _ _ r hrp
    (physical_trial_product_derivative _ _ _ (actual_eta_explicit_derivative m (actualX B r) hx hn))

theorem actual_interval_integrable_interior (l u:ℝ) (hlu:l≤u) (f g:ℝ→ℝ)
    (he:EqOn f g (Ioo l u)) (hf:IntervalIntegrable f volume l u):
    IntervalIntegrable g volume l u:=by
  apply hf.congr_ae
  rw [uIoc_of_le hlu,←restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono he

theorem actual_interval_integral_interior (l u:ℝ) (hlu:l≤u) (f g:ℝ→ℝ)
    (he:EqOn f g (Ioo l u)):
    (∫ r in l..u,f r)=∫ r in l..u,g r:=by
  rw [intervalIntegral.integral_of_le hlu,intervalIntegral.integral_of_le hlu,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo he

theorem actual_branch_radial_integrable (B:ℝ) (m:ℕ) (hB:0<B) (v dv:ℝ→ℝ)
    (l u:ℝ) (hl:0<l) (hlu:l≤u)
    (hvc:ContinuousOn v (Icc l u)) (hdc:ContinuousOn dv (Icc l u)):
    IntervalIntegrable (fun r=>(actualRadialTrial B m v r)^2*r) volume
      (actualRadius B l) (actualRadius B u) ∧
    IntervalIntegrable (fun r=>actualRadialEnergy B m v dv r*r) volume
      (actualRadius B l) (actualRadius B u):=by
  have hru:=actual_radius_monotone B hB hlu
  have hi:=actual_X_radial_image B l u hB hl hlu
  rw [uIcc_of_le hru] at hi
  have hmap:MapsTo (actualX B) (Icc (actualRadius B l) (actualRadius B u)) (Icc l u):=
    fun r hr => hi ⟨r,hr,rfl⟩
  have hX:Continuous (actualX B):=by unfold actualX; fun_prop
  have hN:ContinuousOn (fun x=>w m x*(v x)^2) (Icc l u):=(w_continuous m).continuousOn.mul (hvc.pow 2)
  have hE:=actual_X_energy_continuousOn B m v dv l u hl hvc hdc
  have hN':ContinuousOn (fun r=>(actualRadialTrial B m v r)^2*r)
      (Icc (actualRadius B l) (actualRadius B u)):=by
    apply ((continuousOn_const.mul (hN.comp hX.continuousOn hmap)).mul
      (continuousOn_const.mul continuousOn_id)).congr
    intro r hr
    exact actual_radial_norm_density_identity B m hB v r
  have hE':ContinuousOn (fun r=>actualRadialEnergy B m v dv r*r)
      (Icc (actualRadius B l) (actualRadius B u)):=by
    apply ((continuousOn_const.mul (hE.comp hX.continuousOn hmap)).mul
      (continuousOn_const.mul continuousOn_id)).congr
    intro r hr
    exact actual_radial_energy_density_identity B m hB v dv r
      ((actual_radius_positive B l hB hl).trans_le hr.1)
  rw [←uIcc_of_le hru] at hN' hE'
  exact ⟨hN'.intervalIntegrable,hE'.intervalIntegrable⟩

theorem actual_log_left_radial_values (B:ℝ) (hB:0<B) (r:ℝ)
    (hr:r∈Ioo (actualRadius B a) (actualRadius B 1)):
    actualExplicitU B 0 r=actualRadialTrial B 0 (actualProfile logEta) r ∧
    actualExplicitD B 0 r=actualRadialTrialDerivative B 0 (actualProfile logEta)
      (actualProfileD logEta logD) r:=by
  have hx:=actual_X_open_interval B a 1 hB a_pos a_lt_one.le r hr
  have he:=physical_log_eta_eq_left (actualX B r) ⟨hx.1.le,hx.2.le⟩
  simp [actualExplicitU,actualExplicitD,actualExplicitEta,actualExplicitEtaD,
    actualRadialTrial,actualRadialTrialDerivative,actualProfile,actualProfileD,he,hx.2]

theorem actual_log_right_radial_values (B:ℝ) (hB:0<B) (r:ℝ)
    (hr:r∈Ioo (actualRadius B 1) (actualRadius B b)):
    actualExplicitU B 0 r=actualRadialTrial B 0 (actualProfile (fun _=>1)) r ∧
    actualExplicitD B 0 r=actualRadialTrialDerivative B 0 (actualProfile (fun _=>1))
      (actualProfileD (fun _=>1) (fun _=>0)) r:=by
  have h1b:1≤b:=by linarith [b_bounds.1]
  have hx:=actual_X_open_interval B 1 b hB one_pos h1b r hr
  have he:=physical_log_eta_eq_right (actualX B r) ⟨hx.1.le,hx.2.le⟩
  simp [actualExplicitU,actualExplicitD,actualExplicitEta,actualExplicitEtaD,
    actualRadialTrial,actualRadialTrialDerivative,actualProfile,actualProfileD,he,not_lt_of_ge hx.1.le]

theorem actual_explicit_radial_integral_match (B:ℝ) (hB:0<B) (m:ℕ):
    (∫ r in actualRadius B a..actualRadius B b,(actualExplicitU B m r)^2*r)=actualExplicitRadialNorm B m ∧
    (∫ r in actualRadius B a..actualRadius B b,
      ((actualExplicitD B m r)^2+(actualSlope B m r)^2*(actualExplicitU B m r)^2)*r)=actualExplicitRadialEnergy B m:=by
  by_cases hm:m=0
  · subst m
    let ra:=actualRadius B a
    let rs:=actualRadius B 1
    let rb:=actualRadius B b
    have hal:ra≤rs:=actual_radius_monotone B hB a_lt_one.le
    have hbr:rs≤rb:=actual_radius_monotone B hB (by linarith [b_bounds.1])
    let fN:=fun r:ℝ=>(actualExplicitU B 0 r)^2*r
    let fE:=fun r:ℝ=>((actualExplicitD B 0 r)^2+(actualSlope B 0 r)^2*(actualExplicitU B 0 r)^2)*r
    let L_N:=fun r:ℝ=>(actualRadialTrial B 0 (actualProfile logEta) r)^2*r
    let R_N:=fun r:ℝ=>(actualRadialTrial B 0 (actualProfile (fun _=>1)) r)^2*r
    let L_E:=fun r:ℝ=>actualRadialEnergy B 0 (actualProfile logEta) (actualProfileD logEta logD) r*r
    let R_E:=fun r:ℝ=>actualRadialEnergy B 0 (actualProfile (fun _=>1)) (actualProfileD (fun _=>1) (fun _=>0)) r*r
    have hlN:EqOn L_N fN (Ioo ra rs):=by
      intro r hr
      have h:=actual_log_left_radial_values B hB r hr
      simp [L_N,fN,h.1]
    have hlE:EqOn L_E fE (Ioo ra rs):=by
      intro r hr
      have h:=actual_log_left_radial_values B hB r hr
      simp [L_E,fE,actualRadialEnergy,h.1,h.2]
    have hrN:EqOn R_N fN (Ioo rs rb):=by
      intro r hr
      have h:=actual_log_right_radial_values B hB r hr
      simp [R_N,fN,h.1]
    have hrE:EqOn R_E fE (Ioo rs rb):=by
      intro r hr
      have h:=actual_log_right_radial_values B hB r hr
      simp [R_E,fE,actualRadialEnergy,h.1,h.2]
    have hec:ContinuousOn logEta (Icc a 1):=((continuous_id.continuousOn.div_const a).log
        (fun x hx=>(div_pos (a_pos.trans_le hx.1) a_pos).ne')).div_const L
    have hdc:ContinuousOn logD (Icc a 1):=continuousOn_const.div
        (continuousOn_id.mul continuousOn_const) (fun x hx=>(mul_pos (a_pos.trans_le hx.1) L_pos).ne')
    have hli:=actual_branch_radial_integrable B 0 hB (actualProfile logEta)
      (actualProfileD logEta logD) a 1 a_pos a_lt_one.le
      (h_continuous.continuousOn.mul hec)
      ((continuousOn_const.mul hec).add (h_continuous.continuousOn.mul hdc))
    have hri:=actual_branch_radial_integrable B 0 hB (actualProfile (fun _=>1))
      (actualProfileD (fun _=>1) (fun _=>0)) 1 b one_pos (by linarith [b_bounds.1])
      (h_continuous.continuousOn.mul continuousOn_const)
      ((continuousOn_const.mul continuousOn_const).add (h_continuous.continuousOn.mul continuousOn_const))
    have hliN:=actual_interval_integrable_interior ra rs hal L_N fN hlN hli.1
    have hliE:=actual_interval_integrable_interior ra rs hal L_E fE hlE hli.2
    have hriN:=actual_interval_integrable_interior rs rb hbr R_N fN hrN hri.1
    have hriE:=actual_interval_integrable_interior rs rb hbr R_E fE hrE hri.2
    change (∫ r in ra..rb,fN r)=actualExplicitRadialNorm B 0 ∧
      (∫ r in ra..rb,fE r)=actualExplicitRadialEnergy B 0
    constructor
    · rw [←intervalIntegral.integral_add_adjacent_intervals hliN hriN,
          ←actual_interval_integral_interior ra rs hal L_N fN hlN,
          ←actual_interval_integral_interior rs rb hbr R_N fN hrN]
      rfl
    · rw [←intervalIntegral.integral_add_adjacent_intervals hliE hriE,
          ←actual_interval_integral_interior ra rs hal L_E fE hlE,
          ←actual_interval_integral_interior rs rb hbr R_E fE hrE]
      rfl
  · have hd : actualExplicitEtaD m = tailD := by
      funext x
      simp [actualExplicitEtaD,hm]
    simp [actualExplicitU,actualExplicitD,actualExplicitEta,hd,
      actualExplicitRadialNorm,actualExplicitRadialEnergy,hm,actualBranchNorm,actualBranchEnergy,
      actualRadialEnergy]

def actualExplicitPlaneMode (B:ℝ) (m:ℕ):ℂ→ℂ:=
  actualPlaneMode (m:ℤ) (fun r=>(actualExplicitU B m r:ℂ))

theorem actual_explicit_plane_mass_energy (B:ℝ) (hB:0<B) (m:ℕ):
    (∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),
      ‖actualExplicitPlaneMode B m z‖^2)=2*Real.pi*actualExplicitRadialNorm B m ∧
    (∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),
      actualMagneticEnergyDensity B (actualExplicitPlaneMode B m) z)=
        2*Real.pi*actualExplicitRadialEnergy B m:=by
  have hhl:0≤actualRadius B a:=(actual_radius_positive B a hB a_pos).le
  have hab:actualRadius B a≤actualRadius B b:=actual_radius_monotone B hB (by linarith [a_lt_one,b_bounds.1])
  have hN:=actual_plane_norm_real (actualRadius B a) (actualRadius B b) hhl m (actualExplicitU B m)
  have hE:=actual_plane_energy_real B (actualRadius B a) (actualRadius B b) (actualRadius B 1) hhl m
    (actualExplicitU B m) (actualExplicitD B m) (actual_explicit_radial_derivative B hB m)
  have hmatch:=actual_explicit_radial_integral_match B hB m
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab,hmatch.1] at hN
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab,hmatch.2] at hE
  exact ⟨hN,hE⟩

theorem actual_explicit_plane_strict (B:ℝ) (hB:0<B):
    ∀ m:Fin 3,
      0<(∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),‖actualExplicitPlaneMode B m z‖^2) ∧
      (∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),
        actualMagneticEnergyDensity B (actualExplicitPlaneMode B m) z) <
      3*B*(∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),‖actualExplicitPlaneMode B m z‖^2):=by
  intro m
  have he:=actual_explicit_plane_mass_energy B hB (m:ℕ)
  have hr:=actual_explicit_physical_radial_strict B hB m
  rw [he.1,he.2]
  refine ⟨mul_pos (by positivity) hr.1,?_⟩
  have h:=mul_lt_mul_of_pos_left hr.2 (show 0<2*Real.pi by positivity)
  convert h using 1 <;> ring

theorem actual_explicit_plane_magnetic_orthogonality (B:ℝ) (hB:0<B) (m n:ℕ) (hmn:m≠n):
    (∫ z in actualAnnulus (actualRadius B a) (actualRadius B b),
      actualMagneticCross B (actualExplicitPlaneMode B m) (actualExplicitPlaneMode B n) z)=0:=by
  exact actual_plane_magnetic_orthogonal B (actualRadius B a) (actualRadius B b)
    (actualRadius B 1) (actual_radius_positive B a hB a_pos).le m n hmn
    (fun r=>(actualExplicitU B m r:ℂ)) (fun r=>(actualExplicitU B n r:ℂ))
    (fun r=>(actualExplicitD B m r:ℂ)) (fun r=>(actualExplicitD B n r:ℂ))
    (fun r hr hs=>(actual_explicit_radial_derivative B hB m r hr hs).ofReal_comp)
    (fun r hr hs=>(actual_explicit_radial_derivative B hB n r hr hs).ofReal_comp)

#print axioms BaurAnnulus.actual_X_strictMonoOn
#print axioms BaurAnnulus.actual_X_open_interval
#print axioms BaurAnnulus.actual_radius_strict
#print axioms BaurAnnulus.actual_eta_explicit_derivative
#print axioms BaurAnnulus.actual_explicit_radial_derivative
#print axioms BaurAnnulus.actual_interval_integrable_interior
#print axioms BaurAnnulus.actual_interval_integral_interior
#print axioms BaurAnnulus.actual_branch_radial_integrable
#print axioms BaurAnnulus.actual_log_left_radial_values
#print axioms BaurAnnulus.actual_log_right_radial_values
#print axioms BaurAnnulus.actual_explicit_radial_integral_match
#print axioms BaurAnnulus.actual_explicit_plane_mass_energy
#print axioms BaurAnnulus.actual_explicit_plane_strict
#print axioms BaurAnnulus.actual_explicit_plane_magnetic_orthogonality
end BaurAnnulus

