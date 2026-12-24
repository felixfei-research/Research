import IwaniecActualLowerSplit

/-! Whole-plane exact p-energy of the original cutoff family:
the central log grows, and both collars are literal fixed constants. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

theorem actual_lower_central_radial_values (ε p r : ℝ)
    (hε : 0<ε) (hp : 2<p) (ha : 2*ε≤r) (hb : r≤1) :
    r*actualLowerSumPower ε p r=(1-actualLowerAlpha p)^p*r⁻¹ ∧
    r*actualLowerDiffPower ε p r=(1+actualLowerAlpha p)^p*r⁻¹ := by
  have hr : 0<r := by linarith
  have hR : actualPlanarRadius (r,0)=r := by
    unfold actualPlanarRadius
    simp [Real.sqrt_sq hr.le]
  have hh := actual_lower_central_power_pair ε p hε hp (r,0) (by rw [hR]; exact ha) (by rwa [hR])
  dsimp only at hh
  have hR1 := actual_planar_sum_radius (actualLowerG ε p) (actualLowerDG ε p)
    (r,0) (by rwa [hR])
  have hR2 := actual_planar_difference_radius (actualLowerG ε p) (actualLowerDG ε p)
    (r,0) (by rwa [hR])
  rw [hR1,hR] at hh
  rw [hR2,hR] at hh
  have he1 : actualLowerSumPower ε p r=(1-actualLowerAlpha p)^p*(r^2)⁻¹ := hh.1
  have he2 : actualLowerDiffPower ε p r=(1+actualLowerAlpha p)^p*(r^2)⁻¹ := hh.2
  constructor
  · rw [he1]; field_simp [hr.ne']
  · rw [he2]; field_simp [hr.ne']

theorem actual_lower_central_radial_integrals (ε p : ℝ)
    (hε : 0<ε) (hε2 : 2*ε≤1) (hp : 2<p) :
    ((∫ r in 2*ε..1,r*actualLowerSumPower ε p r)=
      (1-actualLowerAlpha p)^p*Real.log (1/(2*ε))) ∧
    ((∫ r in 2*ε..1,r*actualLowerDiffPower ε p r)=
      (1+actualLowerAlpha p)^p*Real.log (1/(2*ε))) := by
  have helper (f : ℝ→ℝ) (c : ℝ) (h : ∀ r∈Icc (2*ε) 1,f r=c*r⁻¹) :
      (∫ r in 2*ε..1,f r)=c*Real.log (1/(2*ε)) := by
    have hEq : (∫ r in 2*ε..1,f r)=∫ r in 2*ε..1,c*r⁻¹ := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hε2] at hr
      exact h r hr
    rw [hEq,intervalIntegral.integral_const_mul,integral_inv]
    rw [uIcc_of_le hε2]
    exact fun hr=>by linarith only [hε,hr.1]
  exact ⟨helper _ _ fun r hr=>(actual_lower_central_radial_values ε p r hε hp hr.1 hr.2).1,
    helper _ _ fun r hr=>(actual_lower_central_radial_values ε p r hε hp hr.1 hr.2).2⟩

def actualLowerCollarPlus (p : ℝ) : ℝ :=
  (∫ s in (1:ℝ)..2,s*actualLowerInnerPlus p s)+
  (∫ r in (1:ℝ)..2,r*|r*actualLowerOuterProfileD p r|^p)

def actualLowerCollarMinus (p : ℝ) : ℝ :=
  (∫ s in (1:ℝ)..2,s*actualLowerInnerMinus p s)+
  (∫ r in (1:ℝ)..2,r*|2*actualLowerOuterProfile p r+r*actualLowerOuterProfileD p r|^p)

def actualLowerEnergyPlus (ε p : ℝ) : ℝ :=
  ∫ x,actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x+
    actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x)^p

def actualLowerEnergyMinus (ε p : ℝ) : ℝ :=
  ∫ x,actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x-
    actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x)^p

theorem actual_lower_total_planar_energies (ε p : ℝ)
    (hε : 0<ε) (hε2 : 2*ε≤1) (hp : 2<p) :
    actualLowerEnergyPlus ε p=2*Real.pi*((1-actualLowerAlpha p)^p*Real.log (1/(2*ε))+actualLowerCollarPlus p) ∧
    actualLowerEnergyMinus ε p=2*Real.pi*((1+actualLowerAlpha p)^p*Real.log (1/(2*ε))+actualLowerCollarMinus p) := by
  have hh := actual_planar_lower_power_integrals ε p hε hp
  dsimp only at hh
  obtain ⟨hC1,hC2⟩ := actual_lower_radial_power_continuity ε p hp
  have hz1 (r : ℝ) (hr : r≤ε∨2≤r) : r*actualLowerSumPower ε p r=0 := by
    obtain ⟨hg,hd⟩ := actual_lower_radial_zero ε p r hε hr
    simp [actualLowerSumPower,hd,Real.zero_rpow (show p≠0 by linarith)]
  have hz2 (r : ℝ) (hr : r≤ε∨2≤r) : r*actualLowerDiffPower ε p r=0 := by
    obtain ⟨hg,hd⟩ := actual_lower_radial_zero ε p r hε hr
    simp [actualLowerDiffPower,hg,hd,Real.zero_rpow (show p≠0 by linarith)]
  obtain ⟨hi1,hi2⟩ := actual_lower_inner_collar_integrals ε p hε hε2 hp
  obtain ⟨ho1,ho2⟩ := actual_lower_outer_collar_integrals ε p hε hε2
  obtain ⟨hm1,hm2⟩ := actual_lower_central_radial_integrals ε p hε hε2 hp
  constructor
  · unfold actualLowerEnergyPlus actualLowerCollarPlus
    rw [hh.1,actual_radial_split _ ε hε hε2 hC1 hz1,hi1,hm1,ho1]
    ring
  · unfold actualLowerEnergyMinus actualLowerCollarMinus
    rw [hh.2,actual_radial_split _ ε hε hε2 hC2 hz2,hi2,hm2,ho2]
    ring

#print axioms IwaniecMartin.actual_lower_central_radial_values
#print axioms IwaniecMartin.actual_lower_central_radial_integrals
#print axioms IwaniecMartin.actual_lower_total_planar_energies
end IwaniecMartin
