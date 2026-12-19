import IntrinsicCriticalLegEstimate

open Set Filter Topology Function MeasureTheory AddCircle
open scoped ContDiff ENNReal

noncomputable section
namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg CentralLeg SmoothLift turn)
open VirasoroCircleLift (timePartial timePartial_hasDerivAt)

def legTime (p : BaseLeg) (s : ℝ) : LegTimes p :=
  ⟨max 0 (min s p.duration), le_max_left _ _, max_le p.duration_pos.le (min_le_right _ _)⟩

theorem legTime_continuous (p : BaseLeg) : Continuous (legTime p) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem legTime_eq {p : BaseLeg} {s : ℝ} (hs : s∈LegTimes p) :
    (legTime p s : ℝ)=s := by
  change max 0 (min s p.duration)=s
  rw [min_eq_left hs.2,max_eq_right hs.1]

def ClosedPeriodicLeg.clamped {p : BaseLeg} (P : ClosedPeriodicLeg p) (s : ℝ) : CircleProfile :=
  P.circ (legTime p s)

theorem ClosedPeriodicLeg.clamped_continuous {p : BaseLeg} (P : ClosedPeriodicLeg p) :
    Continuous P.clamped := P.circ_cont.comp (legTime_continuous p)

theorem ClosedPeriodicLeg.clamped_eval {p : BaseLeg} (P : ClosedPeriodicLeg p)
    {s : ℝ} (hs : s∈LegTimes p) (x : ℝ) :
    P.clamped s x = (P.value (s,x) : ℂ) := by
  unfold ClosedPeriodicLeg.clamped
  rw [P.circ_eval,legTime_eq hs]

theorem PeriodicProfile.ext_real_coe {F G : CircleProfile} (h : ∀ x : ℝ, F x=G x) : F=G := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  exact h x

theorem ClampedLeg.closed_profile_matching {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t)
    (ht : t∈Ioo 0 p.duration) (B U : ClosedPeriodicLeg p)
    (hB : ∀ s∈LegTimes p, ∀ x, B.value (s,x)=(p.lift s).ell ((p.lift s).inv x))
    (hU : ∀ s∈Ioo 0 p.duration, ∀ x, (U.value (s,x):ℂ)=p.euler s x) :
    L.logPeriodic.circ =ᶠ[𝓝 t] B.clamped ∧ L.eulerPeriodic.circ t = U.clamped t := by
  constructor
  · filter_upwards [L.timeLocal,Ioo_mem_nhds ht.1 ht.2] with s hts hs
    apply PeriodicProfile.ext_real_coe
    intro x
    rw [L.logPeriodic.circ_eval,B.clamped_eval (Ioo_subset_Icc_self hs),
      hB s (Ioo_subset_Icc_self hs)]
    change (L.logEuler (s,x):ℂ) = _
    rw [L.logEuler_eq,hts]
    rfl
  · apply PeriodicProfile.ext_real_coe
    intro x
    rw [L.eul_value ht,U.clamped_eval (Ioo_subset_Icc_self ht),hU t ht]

theorem physical_leg_differential_estimates (p : CentralLeg) (S : p.JointSmooth)
    (B U : ClosedPeriodicLeg p.base)
    (hB : ∀ s∈LegTimes p.base, ∀ x, B.value (s,x)=(p.base.lift s).ell ((p.base.lift s).inv x))
    (hU : ∀ s∈Ioo 0 p.base.duration, ∀ x, (U.value (s,x):ℂ)=p.base.euler s x)
    {t : ℝ} (ht : t ∈ Ioo 0 p.base.duration) :
    (∃ e, HasDerivAt (fun s => halfEnergy (B.clamped s)) e t ∧
      e ≤ 2*homogeneousCritical (U.clamped t)*Real.sqrt (halfEnergy (B.clamped t)) +
      2*Real.pi*homogeneousCritical (U.clamped t)*halfEnergy (B.clamped t)) ∧
    |p.base.drift t| ≤ Real.pi*homogeneousCritical (U.clamped t)*Real.sqrt (halfEnergy (B.clamped t)) := by
  obtain ⟨L⟩ := BaseLeg.clamped_exists p.base S.baseSmooth ht
  obtain ⟨hbl,hul⟩ := L.closed_profile_matching ht B U hB hU
  obtain ⟨Q,M,hMC,hD⟩ := L.actual_leg_motion ht B.clamped hbl (p.center_deriv t ht)
  have hsu := (closed_leg_original_energies U).2.1 (legTime p.base t)
  have hsb := (closed_leg_original_energies B).2.2.1 (legTime p.base t)
  change Summable (fun k : ℤ => |(k:ℝ)|^3 * ‖fourierCoeff (U.clamped t) k‖^2) at hsu
  change Summable (fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff (B.clamped t) k‖^2) at hsb
  rw [←hul] at hsu
  have Hr := chart_energy_bound Q (fun x => by apply Complex.ext <;> simp [M.uReal x])
    (profile_transport_of_motion M) hsu hsb
  have HH := congrArg homogeneousCritical hul
  rw [HH] at Hr
  have hpi : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  constructor
  · refine ⟨_,chart_energy_eq Q,Hr.trans ?_⟩
    have H0 : 0≤homogeneousCritical (U.clamped t) * halfEnergy (B.clamped t) :=
      mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _=>by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpi) H0]
  · have hb : Summable (fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff (Q.chart t) k‖^2) := by
      rw [Q.agrees t Q.tI]; exact hsb
    have H := physical_pair_local _ _ _ _ _ _ Q.du (Q.dspace t) (Q.dspace2 t) Q.dspace3 hsu hb
    rw [Q.agrees t Q.tI,HH] at H
    rw [←hD,abs_mul,abs_of_pos (by norm_num : 0<(1/2:ℝ))]
    unfold period at H
    linarith

#print axioms physical_leg_differential_estimates
end VirasoroCritical
