import IwaniecActualPlanarGradients

/-! Original sharp planar witness with explicit inner and outer
smooth cutoffs. The central annulus has the literal uncut radial
power and its derivative; both cutoff tails are identically zero. -/
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualLowerAlpha (p : ℝ) : ℝ := 1-2/p

theorem actual_lower_alpha_bounds (p : ℝ) (hp : 2<p) :
    0<actualLowerAlpha p ∧ actualLowerAlpha p<1 := by
  have hp' : 0<p := by linarith
  unfold actualLowerAlpha
  have h1 : 2/p<1 := (div_lt_iff₀ hp').mpr (by linarith)
  have h2 : 0<2/p := by positivity
  constructor <;> linarith

def actualLowerInner (ε r : ℝ) : ℝ := Real.smoothTransition ((r-ε)/ε)
def actualLowerOuter (r : ℝ) : ℝ := Real.smoothTransition (2-r)
def actualLowerInnerD (ε r : ℝ) : ℝ := deriv Real.smoothTransition ((r-ε)/ε)/ε
def actualLowerOuterD (r : ℝ) : ℝ := -deriv Real.smoothTransition (2-r)

def actualLowerG (ε p r : ℝ) : ℝ :=
  actualLowerInner ε r*actualLowerOuter r*r^(actualLowerAlpha p-1)

def actualLowerDG (ε p r : ℝ) : ℝ :=
  (actualLowerInnerD ε r*actualLowerOuter r+actualLowerInner ε r*actualLowerOuterD r)*r^(actualLowerAlpha p-1)+
  actualLowerInner ε r*actualLowerOuter r*((actualLowerAlpha p-1)*r^(actualLowerAlpha p-2))

theorem actual_lower_radial_derivative (ε p r : ℝ) (hr : 0<r) :
    HasDerivAt (actualLowerG ε p) (actualLowerDG ε p r) r := by
  have h1 : HasDerivAt (actualLowerInner ε) (actualLowerInnerD ε r) r := by
    unfold actualLowerInner actualLowerInnerD
    have h := ((hasDerivAt_id r).sub_const ε).div_const ε
    have hd := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) ((r-ε)/ε)).hasDerivAt
    convert hd.comp r h using 1
    ring
  have h2 : HasDerivAt actualLowerOuter (actualLowerOuterD r) r := by
    unfold actualLowerOuter actualLowerOuterD
    have h := (hasDerivAt_id r).const_sub 2
    have hd := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) (2-r)).hasDerivAt
    convert hd.comp r h using 1
    ring
  have h3 := Real.hasDerivAt_rpow_const (x:=r) (p:=actualLowerAlpha p-1) (Or.inl hr.ne')
  have hh := (h1.mul h2).mul h3
  convert hh using 1
  unfold actualLowerDG
  rw [show actualLowerAlpha p-1-1=actualLowerAlpha p-2 by ring]
  rfl

theorem actual_lower_inner_zero (ε r : ℝ) (hε : 0<ε) (hr : r≤ε) :
    actualLowerInner ε r=0 ∧ actualLowerInnerD ε r=0 := by
  have h : (r-ε)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  exact ⟨Real.smoothTransition.zero_of_nonpos h,by unfold actualLowerInnerD; rw [actualSmoothTransition_deriv_zero _ h,zero_div]⟩

theorem actual_lower_inner_one (ε r : ℝ) (hε : 0<ε) (hr : 2*ε≤r) :
    actualLowerInner ε r=1 ∧ actualLowerInnerD ε r=0 := by
  have h : 1≤(r-ε)/ε := (le_div_iff₀ hε).mpr (by linarith)
  exact ⟨Real.smoothTransition.one_of_one_le h,by unfold actualLowerInnerD; rw [actualSmoothTransition_deriv_one _ h,zero_div]⟩

theorem actual_lower_outer_zero (r : ℝ) (hr : 2≤r) :
    actualLowerOuter r=0 ∧ actualLowerOuterD r=0 := by
  have h : 2-r≤0 := by linarith
  exact ⟨Real.smoothTransition.zero_of_nonpos h,by unfold actualLowerOuterD; rw [actualSmoothTransition_deriv_zero _ h,neg_zero]⟩

theorem actual_lower_outer_one (r : ℝ) (hr : r≤1) :
    actualLowerOuter r=1 ∧ actualLowerOuterD r=0 := by
  have h : 1≤2-r := by linarith
  exact ⟨Real.smoothTransition.one_of_one_le h,by unfold actualLowerOuterD; rw [actualSmoothTransition_deriv_one _ h,neg_zero]⟩

theorem actual_lower_radial_zero (ε p r : ℝ) (hε : 0<ε) (hr : r≤ε∨2≤r) :
    actualLowerG ε p r=0 ∧ actualLowerDG ε p r=0 := by
  rcases hr with h|h
  · obtain ⟨h1,h2⟩ := actual_lower_inner_zero ε r hε h
    simp [actualLowerG,actualLowerDG,h1,h2]
  · obtain ⟨h1,h2⟩ := actual_lower_outer_zero r h
    simp [actualLowerG,actualLowerDG,h1,h2]

theorem actual_lower_radial_central (ε p r : ℝ) (hε : 0<ε) (ha : 2*ε≤r) (hb : r≤1) :
    actualLowerG ε p r=r^(actualLowerAlpha p-1) ∧
      actualLowerDG ε p r=(actualLowerAlpha p-1)*r^(actualLowerAlpha p-2) := by
  obtain ⟨h1,h2⟩ := actual_lower_inner_one ε r hε ha
  obtain ⟨h3,h4⟩ := actual_lower_outer_one r hb
  simp [actualLowerG,actualLowerDG,h1,h2,h3,h4]

theorem actual_lower_central_radius_pair (ε p : ℝ) (hε : 0<ε) (hp : 2<p) (x : ℝ×ℝ)
    (ha : 2*ε≤actualPlanarRadius x) (hb : actualPlanarRadius x≤1) :
    let r := actualPlanarRadius x
    let α := actualLowerAlpha p
    let X := actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x
    let Y := actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x
    actualPlanarRadius (X+Y)=(1-α)*r^(α-1) ∧
      actualPlanarRadius (X-Y)=(1+α)*r^(α-1) := by
  let r := actualPlanarRadius x
  let α := actualLowerAlpha p
  have hr : 0<r := by dsimp [r]; linarith only [hε,ha]
  have ⟨hα0,hα1⟩ := actual_lower_alpha_bounds p hp
  obtain ⟨hg,hdg⟩ := actual_lower_radial_central ε p r hε ha hb
  have hrd : r*actualLowerDG ε p r=(α-1)*r^(α-1) := by
    rw [hdg]
    change r*((α-1)*r^(α-2))=_
    rw [show α-1=1+(α-2) by ring,Real.rpow_add hr,Real.rpow_one]
    ring
  constructor
  · rw [actual_planar_sum_radius _ _ x hr]
    change |r*actualLowerDG ε p r|=_
    rw [hrd,abs_mul,abs_of_neg (show α-1<0 by linarith only [hα1]),abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    ring
  · rw [actual_planar_difference_radius _ _ x hr]
    change |2*actualLowerG ε p r+r*actualLowerDG ε p r|=_
    rw [hg,hrd]
    change |2*r^(α-1)+(α-1)*r^(α-1)|=_
    rw [show 2*r^(α-1)+(α-1)*r^(α-1)=(1+α)*r^(α-1) by ring,abs_of_nonneg (by positivity)]

theorem actual_lower_central_power_pair (ε p : ℝ) (hε : 0<ε) (hp : 2<p) (x : ℝ×ℝ)
    (ha : 2*ε≤actualPlanarRadius x) (hb : actualPlanarRadius x≤1) :
    let r := actualPlanarRadius x
    let α := actualLowerAlpha p
    let X := actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x
    let Y := actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x
    (actualPlanarRadius (X+Y))^p=(1-α)^p*(r^2)⁻¹ ∧
      (actualPlanarRadius (X-Y))^p=(1+α)^p*(r^2)⁻¹ := by
  let r := actualPlanarRadius x
  let α := actualLowerAlpha p
  have hr : 0<r := by dsimp [r]; linarith only [hε,ha]
  have ⟨hα0,hα1⟩ := actual_lower_alpha_bounds p hp
  have hCalc : (r^(α-1))^p=(r^2)⁻¹ := by
    rw [←Real.rpow_mul hr.le]
    have hExp : (α-1)*p= -2 := by unfold α actualLowerAlpha; field_simp [show p≠0 by linarith]; ring
    rw [hExp,Real.rpow_neg hr.le,Real.rpow_two]
  have h := actual_lower_central_radius_pair ε p hε hp x ha hb
  dsimp only at h ⊢
  rw [h.1,h.2]
  constructor
  · rw [Real.mul_rpow (by linarith only [hα1] : 0≤1-α) (Real.rpow_nonneg hr.le _),hCalc]
  · rw [Real.mul_rpow (by linarith only [hα0] : 0≤1+α) (Real.rpow_nonneg hr.le _),hCalc]

#print axioms IwaniecMartin.actual_lower_radial_derivative
#print axioms IwaniecMartin.actual_lower_radial_zero
#print axioms IwaniecMartin.actual_lower_radial_central
#print axioms IwaniecMartin.actual_lower_central_radius_pair
#print axioms IwaniecMartin.actual_lower_central_power_pair
end IwaniecMartin
