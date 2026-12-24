import WedgeBoundaryRadialIntegral
open Real Set MeasureTheory intervalIntegral Filter
noncomputable section
namespace BrownianWedgeOccupation

def cutoffRadius (K s : ℝ) := Real.sqrt (K*s*Real.log s)
def timeStart : ℝ := Real.exp 1
def slack (α : ℝ) := min α 1 / 8
def powerConstant (K b d : ℝ) := K^(b/2)*((b/2)/d)^(b/2)

theorem radius_at_least_one (K s : ℝ) (hK : 1≤K) (hs : timeStart≤s) :
    1≤cutoffRadius K s := by
  have ht : 1<timeStart := by unfold timeStart; simpa using Real.exp_lt_exp.mpr (by norm_num : (0:ℝ)<1)
  have hs1 : 1≤s := ht.le.trans hs
  have hlog : 1≤Real.log s := by
    simpa [timeStart] using Real.log_le_log (Real.exp_pos 1) hs
  unfold cutoffRadius
  rw [← Real.sqrt_one]
  have hks : 1≤K*s := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hs1)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hks) (sub_nonneg.mpr hlog)])

theorem cutoff_power_bound (K s b d : ℝ) (hK : 0<K) (hs : 1≤s) (hb : 0<b) (hd : 0<d) :
    (cutoffRadius K s)^b ≤ powerConstant K b d*s^(b/2+d) := by
  have hs0 : 0<s := lt_of_lt_of_le zero_lt_one hs
  have hl : 0≤Real.log s := Real.log_nonneg hs
  have hprod : 0≤K*s*Real.log s := by positivity
  have hlog := log_power_majorant s (b/2) d hs (by linarith) hd
  unfold cutoffRadius powerConstant
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hprod,show (1/2:ℝ)*b=b/2 by ring,
    Real.mul_rpow (by positivity : 0≤K*s) hl,Real.mul_rpow hK.le hs0.le]
  calc
    _ ≤ K^(b/2)*s^(b/2)*(((b/2)/d)^(b/2)*s^d) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by rw [Real.rpow_add hs0]; ring

/-- The physical near-ray bracket occurring after the three-piece
semigroup split and the actual logarithmic radial cutoff. -/
def boundaryBracket (α K s : ℝ) :=
    s^(-(1/2):ℝ)*(cutoffRadius K s)^α+
      ∫ r in (0:ℝ)..cutoffRadius K s, radialWeight α r

/-- A single bound valid on all three paper regimes α<1, α=1, α>1.
We use exponent slack d to obtain integrability, not the sharp logs. -/
theorem actual_bracket_bound (α K s d : ℝ) (hα : 0<α) (hK : 1≤K)
    (hs : timeStart≤s) (hd : 0<d) :
    let M := max (α-1) 0
    let B := Real.sqrt (Real.log 3)/α+logWeightConstant d/(M+d)
    boundaryBracket α K s ≤
       (powerConstant K α d+B*powerConstant K (M+d) d)*s^(M/2+3*d/2) := by
  dsimp
  let M := max (α-1) 0
  let B := Real.sqrt (Real.log 3)/α+logWeightConstant d/(M+d)
  have hM : 0≤M := le_max_right _ _
  have hMd : 0<M+d := by linarith
  have h1 : 1≤s := by
    have ht : 1<timeStart := by unfold timeStart; simpa using Real.exp_lt_exp.mpr (by norm_num : (0:ℝ)<1)
    exact ht.le.trans hs
  have hs0 : 0<s := lt_of_lt_of_le zero_lt_one h1
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  have hR := radius_at_least_one K s hK hs
  have hRad := actual_radial_integral_bound α (cutoffRadius K s) d hα hR hd
  have hB : 0≤B := by unfold B logWeightConstant; positivity
  have hpc1 : 0≤powerConstant K α d := by unfold powerConstant; positivity
  have hpc2 : 0≤powerConstant K (M+d) d := by unfold powerConstant; positivity
  have hCa := cutoff_power_bound K s α d hK0 h1 hα hd
  have hCb := cutoff_power_bound K s (M+d) d hK0 h1 hMd hd
  have hleft : s^(-(1/2):ℝ)*(cutoffRadius K s)^α ≤ powerConstant K α d*s^(M/2+3*d/2) := by
    calc
      _ ≤ s^(-(1/2):ℝ)*(powerConstant K α d*s^(α/2+d)) :=
        mul_le_mul_of_nonneg_left hCa (by positivity)
      _ = powerConstant K α d*s^((α-1)/2+d) := by
        rw [show (α-1)/2+d=-(1/2)+(α/2+d) by ring,Real.rpow_add hs0 (-(1/2)) (α/2+d)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_max_left (α-1) 0])) hpc1
  have hright : (∫ r in (0:ℝ)..cutoffRadius K s, radialWeight α r) ≤
       B*powerConstant K (M+d) d*s^(M/2+3*d/2) := by
    calc
      _ ≤ B*(cutoffRadius K s)^(M+d) := hRad
      _ ≤ B*(powerConstant K (M+d) d*s^((M+d)/2+d)) := mul_le_mul_of_nonneg_left hCb hB
      _ = _ := by rw [show (M+d)/2+d=M/2+3*d/2 by ring]; ring
  unfold boundaryBracket
  change _ ≤ (powerConstant K α d+B*powerConstant K (M+d) d)*s^(M/2+3*d/2)
  linarith [show (powerConstant K α d+B*powerConstant K (M+d) d)*s^(M/2+3*d/2)=
    powerConstant K α d*s^(M/2+3*d/2)+B*powerConstant K (M+d) d*s^(M/2+3*d/2) by ring]

/-- Multiply the actual q bound from the logarithmic enlargement with
the bracket bound. Time exponent is strictly below −1 uniformly in
each fixed allowed α>0. -/
theorem flux_exponent_slack (α : ℝ) (hα : 0<α) :
    0<slack α ∧ -1-α/2+slack α+max (α-1) 0/2+3*slack α/2 ≤ -1-slack α := by
  unfold slack
  constructor
  · positivity
  · by_cases h : α≤1
    · rw [min_eq_left h,max_eq_right (by linarith : α-1≤0)]
      linarith
    · rw [min_eq_right (by linarith : 1≤α),max_eq_left (by linarith : 0≤α-1)]
      linarith

/-- Explicit majorant of the actual boundary flux near-ray expression
s^{-1} q(s) bracket, with the crude bound q(s)≤C s^{-α/2}(log s)^α. -/
theorem actual_flux_tail_bound (α K C s q : ℝ)
    (hα : 0<α) (hK : 1≤K) (hC : 0≤C) (hs : timeStart≤s)
    (hq0 : 0≤q) (hq : q≤C*s^(-α/2)*(Real.log s)^α) :
    ∃ A : ℝ, 0≤A ∧
      A=C*(α/slack α)^α*(powerConstant K α (slack α)+
        (Real.sqrt (Real.log 3)/α+logWeightConstant (slack α)/(max (α-1) 0+slack α))*
           powerConstant K (max (α-1) 0+slack α) (slack α)) ∧
      s⁻¹*q*boundaryBracket α K s≤A*s^(-1-slack α) := by
  let d := slack α
  let M := max (α-1) 0
  let B := Real.sqrt (Real.log 3)/α+logWeightConstant d/(M+d)
  let D := powerConstant K α d+B*powerConstant K (M+d) d
  let A := C*(α/d)^α*D
  have hd := (flux_exponent_slack α hα).1
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  have hM : 0≤M := le_max_right _ _
  have hMd : 0<M+d := by unfold d; linarith
  have h1 : 1≤s := by
    have ht : 1<timeStart := by unfold timeStart; simpa using Real.exp_lt_exp.mpr (by norm_num : (0:ℝ)<1)
    exact ht.le.trans hs
  have hs0 : 0<s := lt_of_lt_of_le zero_lt_one h1
  have hB : 0≤B := by unfold B logWeightConstant; positivity
  have hD : 0≤D := by unfold D powerConstant; positivity
  have hA : 0≤A := by unfold A; positivity
  have hlog := log_power_majorant s α d h1 hα hd
  have hq' : q≤C*(α/d)^α*s^(-α/2+d) := by
    calc
      _ ≤ C*s^(-α/2)*(Real.log s)^α := hq
      _ ≤ C*s^(-α/2)*((α/d)^α*s^d) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [Real.rpow_add hs0]; ring
  have hbr := actual_bracket_bound α K s d hα hK hs hd
  have hbr0 : 0≤boundaryBracket α K s := by
    unfold boundaryBracket
    apply add_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg (by unfold cutoffRadius; positivity) _))
    apply intervalIntegral.integral_nonneg (by linarith [radius_at_least_one K s hK hs])
    intro x hx
    exact radial_weight_nonnegative α x hx.1
  have hprod := mul_le_mul hq' hbr hbr0 (by positivity : 0≤C*(α/d)^α*s^(-α/2+d))
  refine ⟨A,hA,rfl,?_⟩
  calc
    _ ≤ s⁻¹*(C*(α/d)^α*s^(-α/2+d)*(D*s^(M/2+3*d/2))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = A*s^(-1-α/2+d+M/2+3*d/2) := by
      unfold A
      rw [show -1-α/2+d+M/2+3*d/2=(-1)+(-α/2+d)+(M/2+3*d/2) by ring,
        Real.rpow_add hs0 ((-1)+(-α/2+d)) (M/2+3*d/2),
        Real.rpow_add hs0 (-1) (-α/2+d),Real.rpow_neg hs0.le 1,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 ((flux_exponent_slack α hα).2)) hA

#print axioms radius_at_least_one
#print axioms cutoff_power_bound
#print axioms actual_bracket_bound
#print axioms flux_exponent_slack
#print axioms actual_flux_tail_bound
end BrownianWedgeOccupation

