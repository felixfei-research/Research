import IntrinsicCriticalClosedControls

open Set Filter Topology Function MeasureTheory AddCircle
open scoped ContDiff ENNReal

noncomputable section
namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg CentralLeg SmoothLift turn)

theorem physical_criticalWeight_eq (k : ℤ) :
    VirasoroCollapse.coeffWeight (3/2) k = criticalWeight k := by
  unfold VirasoroCollapse.coeffWeight criticalWeight
  let x := 1+(k:ℝ)^2
  change x^(3/2:ℝ)=(Real.sqrt x)^3
  calc
    _ = x^((1/2:ℝ)*3) := by congr 1; norm_num
    _ = _ := by
      rw [Real.rpow_mul (by dsimp [x]; positivity),←Real.sqrt_eq_rpow]
      exact Real.rpow_natCast _ 3

theorem fullCritical_readout (f : CircleProfile)
    (hf : Summable (fun k : ℤ => criticalWeight k * ‖fourierCoeff f k‖^2)) :
    VirasoroCollapse.normSq (3/2) (fun x : ℝ => f x) =
      ENNReal.ofReal (fullCritical f ^2) := by
  unfold VirasoroCollapse.normSq fullCritical
  simp_rw [physical_criticalWeight_eq]
  have h (k : ℤ) : VirasoroCollapse.coeff (fun x : ℝ => f x) k = fourierCoeff f k :=
    circleFourier_eq_haar _ _
  simp_rw [h]
  rw [Real.sq_sqrt (tsum_nonneg fun _=>by positivity)]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun k=>mul_nonneg
    (pow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _)) hf).symm

theorem CentralLeg.physical_length_from_closed {p : CentralLeg}
    (U : ClosedPeriodicLeg p.base)
    (hU : ∀ s∈Ioo 0 p.base.duration, ∀ x, (U.value (s,x):ℂ)=p.base.euler s x)
    (a : ℝ→ℝ) (ha : ContinuousOn a (LegTimes p.base))
    (hA : ∀ t∈Ioo 0 p.base.duration, a t=p.At t-p.base.drift t) :
    p.length (3/2) = ENNReal.ofReal (∫ t in 0..p.base.duration,
      Real.sqrt (fullCritical (U.clamped t)^2 + a t^2)) := by
  let T := p.base.duration
  let l := fun t => Real.sqrt (fullCritical (U.clamped t)^2+a t^2)
  have hvc : Continuous (fun s => fullCritical (U.clamped s)) :=
    (closed_leg_original_energies U).2.2.2.1.comp (legTime_continuous p.base)
  have hl : ContinuousOn l (Icc 0 T) := ((hvc.continuousOn.pow 2).add (ha.pow 2)).sqrt
  have hi : IntervalIntegrable l volume 0 T :=
    hl.intervalIntegrable_of_Icc p.base.duration_pos.le
  have he (t : ℝ) (ht : t∈Ioo 0 T) : p.speed (3/2) t=ENNReal.ofReal (l t) := by
    have hsu := (closed_leg_original_energies U).1 (legTime p.base t)
    have hF : p.base.euler t = fun x : ℝ => U.clamped t x :=
      funext (fun x => by rw [U.clamped_eval (Ioo_subset_Icc_self ht),hU t ht])
    unfold CentralLeg.speed
    rw [hF]
    dsimp only
    change Summable (fun k : ℤ => criticalWeight k * ‖fourierCoeff (U.clamped t) k‖^2) at hsu
    rw [fullCritical_readout _ hsu,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (sq_nonneg _),← hA t ht]
  have haE : ∀ᵐ t ∂volume.restrict (Icc 0 T), t∈Ioo 0 T := by
    have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
    have h2 : ∀ᵐ t ∂volume, t ≠ T := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae h1,ae_restrict_of_ae h2] with t hh h0 ht
    exact ⟨lt_of_le_of_ne hh.1 h0.symm,lt_of_le_of_ne hh.2 ht⟩
  have hI : Integrable l (volume.restrict (Icc 0 T)) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hi.1
  calc
    p.length (3/2) = ∫⁻ t in Icc 0 T, ENNReal.ofReal (l t) := lintegral_congr_ae (haE.mono he)
    _ = ENNReal.ofReal (∫ t in Icc 0 T,l t) :=
      (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>Real.sqrt_nonneg _)).symm
    _ = _ := by rw [intervalIntegral.integral_of_le p.base.duration_pos.le,integral_Icc_eq_integral_Ioc]

#print axioms CentralLeg.physical_length_from_closed
end VirasoroCritical
