import IntrinsicCriticalLength

open Set Filter Topology Function MeasureTheory AddCircle
open scoped ContDiff ENNReal

noncomputable section
namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg CentralLeg SmoothLift turn)

def liftedLog (g : SmoothLift) : CircleProfile :=
  (periodic_real_profiles
    (f := fun q : ℝ×ℝ => g.ell (g.inv q.2))
    (g.ell_smooth.comp (g.smoothInv.comp contDiff_snd))
    (fun _ x => by
      change g.ell (g.inv (x+turn))=g.ell (g.inv x)
      rw [SmoothLift.inv_turn g]
      exact g.ell_periodic _)).choose 0

theorem liftedLog_eval (g : SmoothLift) (x : ℝ) :
    liftedLog g x= (g.ell (g.inv x):ℂ) := by
  unfold liftedLog
  exact (periodic_real_profiles
    (f := fun q : ℝ×ℝ => g.ell (g.inv q.2))
    (g.ell_smooth.comp (g.smoothInv.comp contDiff_snd))
    (fun _ x => by
      change g.ell (g.inv (x+turn))=g.ell (g.inv x)
      rw [SmoothLift.inv_turn g]
      exact g.ell_periodic _)).choose_spec.2 0 x

def logRadius (g : SmoothLift) : ℝ := Real.sqrt (halfEnergy (liftedLog g))

theorem logRadius_nonneg (g : SmoothLift) : 0≤logRadius g := Real.sqrt_nonneg _

theorem logRadius_id : logRadius SmoothLift.idLift=0 := by
  have h : liftedLog SmoothLift.idLift=0 := by
    apply PeriodicProfile.ext_real_coe
    intro x
    rw [liftedLog_eval]
    simp [SmoothLift.ell,SmoothLift.idLift]
  simp [logRadius,h,halfEnergy,fourierCoeff]

theorem closed_log_endpoint {p : BaseLeg} (B : ClosedPeriodicLeg p)
    (hB : ∀ s∈LegTimes p, ∀ x, B.value (s,x)=(p.lift s).ell ((p.lift s).inv x))
    {s : ℝ} (hs : s∈LegTimes p) :
    B.clamped s = liftedLog (p.lift s) := by
  apply PeriodicProfile.ext_real_coe
  intro x
  rw [B.clamped_eval hs,hB s hs,liftedLog_eval]

def criticalGrowth (L B : ℝ) : ℝ := (B+L)*Real.exp (Real.pi*L)

theorem central_leg_original_balance (p : CentralLeg) (S : p.JointSmooth) :
    ∃ L : ℝ, 0≤L ∧ p.length (3/2)=ENNReal.ofReal L ∧
    logRadius p.finish.1 ≤ criticalGrowth L (logRadius p.start.1) ∧
    |p.finish.2-p.start.2| ≤ L+Real.pi*L*criticalGrowth L (logRadius p.start.1) := by
  obtain ⟨B,U,hB,hU⟩ := closed_original_profiles p.base S.baseSmooth
  obtain ⟨A,hA,hAe⟩ := S.centerExt
  let T := p.base.duration
  let D := fun t => p.base.drift t
  let a := fun t => deriv A t-D t
  let u := fun t => homogeneousCritical (U.clamped t)
  let v := fun t => fullCritical (U.clamped t)
  let E := fun t => halfEnergy (B.clamped t)
  let l := fun t => Real.sqrt (v t^2+a t^2)
  let L := ∫ t in 0..T,l t
  let Uc := fun t => ∫ s in (0:ℝ)..t,u s
  have hT : 0≤T := p.base.duration_pos.le
  have hAc : ContinuousOn a (Icc 0 T) :=
    ((contDiff_infty_iff_deriv.mp hA).2.continuous.continuousOn).sub p.base.drift_cont
  have hu : Continuous u := (closed_leg_original_energies U).2.2.2.2.1.comp
    (legTime_continuous p.base)
  have hv : Continuous v := (closed_leg_original_energies U).2.2.2.1.comp
    (legTime_continuous p.base)
  have hE : Continuous E := (closed_leg_original_energies B).2.2.2.2.2.comp
    (legTime_continuous p.base)
  have hl : ContinuousOn l (Icc 0 T) := (hv.continuousOn.pow 2 |>.add (hAc.pow 2)).sqrt
  have hLi : IntervalIntegrable l volume 0 T := hl.intervalIntegrable_of_Icc hT
  have ai : IntervalIntegrable a volume 0 T := hAc.intervalIntegrable_of_Icc hT
  have Di : IntervalIntegrable D volume 0 T := p.base.drift_cont.intervalIntegrable_of_Icc hT
  have aE (t : ℝ) (ht : t∈Ioo 0 T) : a t=p.At t-p.base.drift t := by
    have H := (hA.differentiable (by simp) t).hasDerivAt
    have H' : p.A =ᶠ[𝓝 t] A := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hAe (Ioo_subset_Icc_self hs)).symm
    have eq := (H.congr_of_eventuallyEq H').unique (p.center_deriv t ht)
    rw [show a t=deriv A t-p.base.drift t from rfl,eq]
  have hLength := CentralLeg.physical_length_from_closed (p := p) U hU a hAc aE
  have hupos (t : ℝ) : 0≤u t := Real.sqrt_nonneg _
  have hEpos (t : ℝ) : 0≤E t := tsum_nonneg (fun _=>by positivity)
  have hL0 : 0≤L := intervalIntegral.integral_nonneg_of_forall hT (fun t=>Real.sqrt_nonneg _)
  have hfull (t : ℝ) : u t^2≤v t^2 :=
    full_critical_dominates _ ((closed_leg_original_energies U).2.1 (legTime p.base t))
      ((closed_leg_original_energies U).1 (legTime p.base t))
  have hUL : Uc T≤L := intervalIntegral.integral_mono_on hT (hu.intervalIntegrable ..) hLi (fun t _=>by
    apply (Real.le_sqrt (hupos t) (by dsimp [v]; positivity)).2
    exact (hfull t).trans (le_add_of_nonneg_right (sq_nonneg _)))
  have hU0 (t : ℝ) (ht : t∈Icc 0 T) : 0≤Uc t := intervalIntegral.integral_nonneg_of_forall ht.1 hupos
  have hUM (t : ℝ) (ht : t∈Icc 0 T) : Uc t≤L := by
    refine le_trans ?_ hUL
    change (∫ s in (0:ℝ)..t,u s) ≤ ∫ s in (0:ℝ)..T,u s
    rw [←intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 0 t) (hu.intervalIntegrable t T)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall ht.2 hupos)
  have hUc : ContinuousOn Uc (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      (intervalIntegral.continuousOn_primitive_interval' (hu.intervalIntegrable 0 T) left_mem_uIcc)
  have hUD (t : ℝ) : HasDerivAt Uc (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable ..)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  have E' (t : ℝ) (ht : t∈Ioo 0 T) :=
    (physical_leg_differential_estimates p S B U hB hU ht).1
  classical
  let e (t : ℝ) : ℝ := if ht : t∈Ioo 0 T then (E' t ht).choose else 0
  have he (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt E (e t) t := by
    rw [show e t = (E' t ht).choose by exact dif_pos ht]
    exact (E' t ht).choose_spec.1
  have leb (t : ℝ) (ht : t∈Ioo 0 T) : e t≤2*u t*Real.sqrt (E t)+2*Real.pi*u t*E t := by
    rw [show e t = (E' t ht).choose by exact dif_pos ht]
    exact (E' t ht).choose_spec.2
  have hBound (t : ℝ) (ht : t∈Icc 0 T) : Real.sqrt (E t)≤criticalGrowth L (Real.sqrt (E 0)) := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hsub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have Q := sqrt_energy_from_initial ht.1 Real.pi_pos.le (hUc.mono hsub) hE.continuousOn
      (U:=Uc) (u:=u) (E:=E) (e:=e) (fun s _=>hUD s) (fun s hs=>he s (hsub' hs))
      (by simp [Uc]) (fun s hs => hU0 s (hsub hs)) (fun s _=>hupos s) hEpos
      (fun s hs=>leb s (hsub' hs))
    apply Q.trans
    exact mul_le_mul (add_le_add_left (hUM t ht) _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hUM t ht) Real.pi_pos.le))
      (Real.exp_nonneg _) (by positivity)
  have hAeq := integral_eq_sub_off_finset ∅ hT p.center_cont (ai.add Di) (fun t ht _=>by
    rw [show a t+D t=p.At t by dsimp [D]; rw [aE t ht]; ring]
    exact p.center_deriv t ht)
  rw [intervalIntegral.integral_add ai Di] at hAeq
  have aid : |∫ t in 0..T,a t|≤L := (intervalIntegral.abs_integral_le_integral_abs hT).trans
    (intervalIntegral.integral_mono_on hT ai.abs hLi (fun t _=>by
      apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
      rw [sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)))
  let K := Real.pi*criticalGrowth L (Real.sqrt (E 0))
  have K0 : 0≤K := by unfold K criticalGrowth; positivity
  have dae : (fun t => |D t|) ≤ᵐ[volume.restrict (Icc 0 T)] (fun t=>K*u t) := by
    have h₁ : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
    have h₂ : ∀ᵐ t ∂volume, t ≠ T := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae h₁,ae_restrict_of_ae h₂] with t hh h0 ht
    have ht' : t∈Ioo 0 T := ⟨lt_of_le_of_ne hh.1 h0.symm,lt_of_le_of_ne hh.2 ht⟩
    have Hb := (physical_leg_differential_estimates p S B U hB hU ht').2
    exact Hb.trans ((mul_le_mul_of_nonneg_left (hBound t hh)
      (mul_nonneg Real.pi_pos.le (hupos t))).trans_eq (by unfold K; ring))
  have dik := intervalIntegral.integral_mono_ae_restrict hT Di.abs
    ((hu.intervalIntegrable 0 T).const_mul K) dae
  rw [intervalIntegral.integral_const_mul] at dik
  have did : |∫ t in 0..T,D t|≤K*L := (intervalIntegral.abs_integral_le_integral_abs hT).trans
    (dik.trans (mul_le_mul_of_nonneg_left hUL K0))
  have EB0 : logRadius p.start.1 = Real.sqrt (E 0) := by
    unfold logRadius E
    rw [closed_log_endpoint B hB ⟨le_rfl,hT⟩]
    rfl
  have EBT : logRadius p.finish.1=Real.sqrt (E T) := by
    unfold logRadius E
    rw [closed_log_endpoint B hB ⟨hT,le_rfl⟩]
    rfl
  refine ⟨L,hL0,hLength,by rw [EB0,EBT]; exact hBound T ⟨hT,le_rfl⟩,?_⟩
  rw [EB0]
  change |p.A T-p.A 0|≤_
  rw [←hAeq]
  exact (abs_add_le _ _).trans ((add_le_add aid did).trans_eq (by unfold K; ring))

#print axioms central_leg_original_balance
end VirasoroCritical
