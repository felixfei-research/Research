import IwaniecActualLowerCollars

/-! Exact radial decomposition of the entire sharp witness and the
fixed collar terms. No asymptotic bounded-error hypothesis. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

theorem actual_lower_radial_continuity (ε p : ℝ) :
    ContinuousOn (actualLowerG ε p) (Ioi (0:ℝ)) ∧
    ContinuousOn (actualLowerDG ε p) (Ioi (0:ℝ)) := by
  have hTrans : Continuous Real.smoothTransition := (Real.smoothTransition.contDiff (n:=1)).continuous
  have hTDer : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=1)).continuous_deriv_one
  have hi : Continuous (actualLowerInner ε) := by
    unfold actualLowerInner
    exact hTrans.comp ((continuous_id.sub continuous_const).div_const ε)
  have ho : Continuous actualLowerOuter := by
    unfold actualLowerOuter
    exact hTrans.comp (continuous_const.sub continuous_id)
  have hid : Continuous (actualLowerInnerD ε) := by
    unfold actualLowerInnerD
    exact (hTDer.comp ((continuous_id.sub continuous_const).div_const ε)).div_const ε
  have hod : Continuous actualLowerOuterD := by
    unfold actualLowerOuterD
    exact (hTDer.comp (continuous_const.sub continuous_id)).neg
  have hPow (a : ℝ) : ContinuousOn (fun r : ℝ=>r^a) (Ioi 0) := by
    intro r hr
    exact (Real.continuousAt_rpow_const r a (Or.inl (ne_of_gt hr))).continuousWithinAt
  constructor
  · exact (hi.continuousOn.mul ho.continuousOn).mul (hPow _)
  · exact ((hid.continuousOn.mul ho.continuousOn).add (hi.continuousOn.mul hod.continuousOn)).mul (hPow _) |>.add
      (((hi.continuousOn.mul ho.continuousOn).mul (continuousOn_const.mul (hPow _))))

theorem actual_lower_radial_power_continuity (ε p : ℝ) (hp : 2<p) :
    ContinuousOn (fun r=>r*actualLowerSumPower ε p r) (Ioi (0:ℝ)) ∧
    ContinuousOn (fun r=>r*actualLowerDiffPower ε p r) (Ioi (0:ℝ)) := by
  obtain ⟨hG,hDG⟩ := actual_lower_radial_continuity ε p
  have hp0 : 0≤p := by linarith
  have hP : Continuous (fun r : ℝ=>|r|^p) :=
    (Real.continuous_rpow_const hp0).comp continuous_abs
  constructor
  · exact continuousOn_id.mul (hP.comp_continuousOn (continuousOn_id.mul hDG))
  · exact continuousOn_id.mul (hP.comp_continuousOn ((continuousOn_const.mul hG).add (continuousOn_id.mul hDG)))

theorem actual_radial_split (f : ℝ→ℝ) (ε : ℝ) (hε : 0<ε) (hε2 : 2*ε≤1)
    (hCont : ContinuousOn f (Ioi 0))
    (hZero : ∀ r,r≤ε∨2≤r→f r=0) :
    (∫ r in Ioi (0:ℝ),f r)=
      (∫ r in ε..2*ε,f r)+(∫ r in 2*ε..1,f r)+(∫ r in (1:ℝ)..2,f r) := by
  have hεle : ε≤2*ε := by linarith
  have h2 : ε≤2 := by linarith
  have hEq : (∫ r in Ioi (0:ℝ),f r)=∫ r in Ioc ε 2,f r := by
    have he : (∫ r in Ioi (0:ℝ),f r)=∫ r in Ioi (0:ℝ),(Ioc ε 2).indicator f r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      by_cases h : r∈Ioc ε 2
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact hZero r (by by_contra hn; push_neg at hn; exact h ⟨hn.1,hn.2.le⟩)
    rw [he,integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (hε.le)))]
  have hInt (a b : ℝ) (ha : ε≤a) (hab : a≤b) :
      IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hCont.mono fun r hr=>hε.trans_le (ha.trans hr.1)
  rw [hEq,←intervalIntegral.integral_of_le h2,
    ←intervalIntegral.integral_add_adjacent_intervals (hInt ε (2*ε) le_rfl hεle)
      (hInt (2*ε) 2 hεle (by linarith)),
    ←intervalIntegral.integral_add_adjacent_intervals (hInt (2*ε) 1 hεle hε2)
      (hInt 1 2 (by linarith) (by norm_num))]
  ring

#print axioms IwaniecMartin.actual_lower_radial_continuity
#print axioms IwaniecMartin.actual_lower_radial_power_continuity
#print axioms IwaniecMartin.actual_radial_split
end IwaniecMartin
