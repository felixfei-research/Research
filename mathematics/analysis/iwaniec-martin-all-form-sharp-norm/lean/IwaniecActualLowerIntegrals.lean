import IwaniecActualLowerRadial

/-! Polar integration of the two literal cutoff witness fields.
The radial integral formula is checked on the actual planar measure,
and the central annulus powers integrate to the original logarithms. -/
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

theorem actual_planar_radial_integral (f : ℝ→ℝ) :
    (∫ x : ℝ×ℝ,f (actualPlanarRadius x))=
      2*Real.pi*(∫ r in Ioi (0:ℝ),r*f r) := by
  rw [←integral_comp_polarCoord_symm (fun x : ℝ×ℝ=>f (actualPlanarRadius x)),polarCoord_target]
  have he : (∫ x in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,x.1 • f (actualPlanarRadius (polarCoord.symm x)))=
      ∫ x in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,(x.1*f x.1)*(1:ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    change x.1 • f (actualPlanarRadius (polarCoord.symm x))=(x.1*f x.1)*1
    rw [polarCoord_symm_apply,actual_planar_radius_polar _ _ (le_of_lt hx.1),smul_eq_mul,mul_one]
  rw [he]
  change (∫ x, (x.1*f x.1)*(1:ℝ) ∂((volume:Measure ℝ).prod volume).restrict (_ ×ˢ _))=_
  rw [←Measure.prod_restrict,integral_prod_mul (fun r=>r*f r) (fun _ : ℝ=>(1:ℝ)),
    integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),smul_eq_mul]
  ring

def actualLowerSumPower (ε p r : ℝ) : ℝ := |r*actualLowerDG ε p r|^p
def actualLowerDiffPower (ε p r : ℝ) : ℝ := |2*actualLowerG ε p r+r*actualLowerDG ε p r|^p

theorem actual_planar_lower_power_integrals (ε p : ℝ) (hε : 0<ε) (hp : 2<p) :
    let X := actualPlanarX (actualLowerG ε p) (actualLowerDG ε p)
    let Y := actualPlanarY (actualLowerG ε p) (actualLowerDG ε p)
    ((∫ x,actualPlanarRadius (X x+Y x)^p)=2*Real.pi*(∫ r in Ioi (0:ℝ),r*actualLowerSumPower ε p r)) ∧
    ((∫ x,actualPlanarRadius (X x-Y x)^p)=2*Real.pi*(∫ r in Ioi (0:ℝ),r*actualLowerDiffPower ε p r)) := by
  let X := actualPlanarX (actualLowerG ε p) (actualLowerDG ε p)
  let Y := actualPlanarY (actualLowerG ε p) (actualLowerDG ε p)
  have hSum (x : ℝ×ℝ) : actualPlanarRadius (X x+Y x)^p=actualLowerSumPower ε p (actualPlanarRadius x) := by
    by_cases hr : 0<actualPlanarRadius x
    · unfold X Y actualLowerSumPower
      rw [actual_planar_sum_radius _ _ x hr]
    · have h0 : actualPlanarRadius x=0 := le_antisymm (le_of_not_gt hr) (Real.sqrt_nonneg _)
      obtain ⟨h1,h2⟩ := actual_lower_radial_zero ε p (actualPlanarRadius x) hε (Or.inl (by linarith))
      have hX : X x=0 := by simp [X,actualPlanarX,h1,h2]
      have hY : Y x=0 := by simp [Y,actualPlanarY,h1,h2]
      rw [hX,hY,add_zero]
      rw [actualLowerSumPower,h2,mul_zero,abs_zero]
      simp [actualPlanarRadius]
  have hDiff (x : ℝ×ℝ) : actualPlanarRadius (X x-Y x)^p=actualLowerDiffPower ε p (actualPlanarRadius x) := by
    by_cases hr : 0<actualPlanarRadius x
    · unfold X Y actualLowerDiffPower
      rw [actual_planar_difference_radius _ _ x hr]
    · have h0 : actualPlanarRadius x=0 := le_antisymm (le_of_not_gt hr) (Real.sqrt_nonneg _)
      obtain ⟨h1,h2⟩ := actual_lower_radial_zero ε p (actualPlanarRadius x) hε (Or.inl (by linarith))
      have hX : X x=0 := by simp [X,actualPlanarX,h1,h2]
      have hY : Y x=0 := by simp [Y,actualPlanarY,h1,h2]
      rw [hX,hY,sub_zero]
      rw [actualLowerDiffPower,h1,h2,mul_zero,mul_zero,add_zero,abs_zero]
      simp [actualPlanarRadius]
  change ((∫ x,actualPlanarRadius (X x+Y x)^p)=2*Real.pi*(∫ r in Ioi (0:ℝ),r*actualLowerSumPower ε p r)) ∧
    ((∫ x,actualPlanarRadius (X x-Y x)^p)=2*Real.pi*(∫ r in Ioi (0:ℝ),r*actualLowerDiffPower ε p r))
  constructor
  · simp_rw [hSum]
    exact actual_planar_radial_integral _
  · simp_rw [hDiff]
    exact actual_planar_radial_integral _

theorem actual_lower_central_annulus_integrals (ε p : ℝ) (hε : 0<ε) (hε2 : 2*ε≤1) (hp : 2<p) :
    let α := actualLowerAlpha p
    let X := actualPlanarX (actualLowerG ε p) (actualLowerDG ε p)
    let Y := actualPlanarY (actualLowerG ε p) (actualLowerDG ε p)
    ((∫ x in actualPlanarAnnulus (2*ε) 1,actualPlanarRadius (X x+Y x)^p)=
      2*Real.pi*(1-α)^p*Real.log (1/(2*ε))) ∧
    ((∫ x in actualPlanarAnnulus (2*ε) 1,actualPlanarRadius (X x-Y x)^p)=
      2*Real.pi*(1+α)^p*Real.log (1/(2*ε))) := by
  let α := actualLowerAlpha p
  let X := actualPlanarX (actualLowerG ε p) (actualLowerDG ε p)
  let Y := actualPlanarY (actualLowerG ε p) (actualLowerDG ε p)
  have hm : MeasurableSet (actualPlanarAnnulus (2*ε) 1) :=
    actual_planar_radius_continuous.measurable measurableSet_Ioc
  have hEq (x : ℝ×ℝ) (hx : x∈actualPlanarAnnulus (2*ε) 1) :
      (actualPlanarRadius (X x+Y x))^p=(1-α)^p*((actualPlanarRadius x)^2)⁻¹ ∧
      (actualPlanarRadius (X x-Y x))^p=(1+α)^p*((actualPlanarRadius x)^2)⁻¹ :=
    actual_lower_central_power_pair ε p hε hp x (show 2*ε<actualPlanarRadius x from hx.1).le hx.2
  constructor
  · rw [setIntegral_congr_fun hm (fun x hx=>(hEq x hx).1),integral_const_mul,
      actual_planar_annulus_radial_integral (2*ε) 1 (by positivity) hε2]
    ring
  · rw [setIntegral_congr_fun hm (fun x hx=>(hEq x hx).2),integral_const_mul,
      actual_planar_annulus_radial_integral (2*ε) 1 (by positivity) hε2]
    ring

#print axioms IwaniecMartin.actual_planar_radial_integral
#print axioms IwaniecMartin.actual_planar_lower_power_integrals
#print axioms IwaniecMartin.actual_lower_central_annulus_integrals
end IwaniecMartin
