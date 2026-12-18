import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity

open scoped ENNReal
open Set MeasureTheory
noncomputable section
namespace GWNoAC

abbrev upperDomain : Set ℂ := {z | 0<z.im}
abbrev Upper := ↥upperDomain

theorem upper_measurable : MeasurableSet upperDomain :=
  measurableSet_lt measurable_const Complex.continuous_im.measurable

def shiftP (p : ℝ) (z : Upper) : Upper := ⟨z.val+(p:ℂ),by change 0<(z.val+(p:ℂ)).im; simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using z.property⟩

theorem upper_ne_zero (z : Upper) : z.val≠0 := by
  intro h
  have hz : 0 < z.val.im := z.property
  rw [h] at hz
  simpa using hz

def invP (z : Upper) : Upper :=
  ⟨-z.val⁻¹,by
    change 0 < (-z.val⁻¹).im
    simp only [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    exact div_pos z.property (Complex.normSq_pos.mpr (upper_ne_zero z))⟩

def shiftU (p : ℝ) : Upper ≃ᵐ Upper where
  toFun := shiftP p
  invFun := shiftP (-p)
  left_inv z := by ext; simp [shiftP,add_assoc]
  right_inv z := by ext; simp [shiftP,add_assoc]
  measurable_toFun := (measurable_subtype_coe.add measurable_const).subtype_mk
  measurable_invFun := (measurable_subtype_coe.add measurable_const).subtype_mk

def invU : Upper ≃ᵐ Upper where
  toFun := invP
  invFun := invP
  left_inv z := by ext; change -(-z.val⁻¹)⁻¹=z.val; simp
  right_inv z := by ext; change -(-z.val⁻¹)⁻¹=z.val; simp
  measurable_toFun := measurable_subtype_coe.inv.neg.subtype_mk
  measurable_invFun := measurable_subtype_coe.inv.neg.subtype_mk

def lowerU (q : ℝ) : Upper ≃ᵐ Upper := invU.trans ((shiftU q).trans invU)

theorem shiftP_re (p : ℝ) (z : Upper) : (shiftP p z).val.re=z.val.re+p := by simp [shiftP]

theorem invP_re (z : Upper) : (invP z).val.re= -z.val.re/Complex.normSq z.val := by
  simp [invP,Complex.inv_re,neg_div]

theorem re_abs_mul_inv_re_abs_le (z : Upper) :
    |z.val.re| * |(invP z).val.re| ≤ 1 := by
  rw [invP_re,abs_div,abs_neg,abs_of_nonneg (Complex.normSq_nonneg _),←mul_div_assoc,
    div_le_iff₀ (Complex.normSq_pos.mpr (upper_ne_zero z)),one_mul,←sq, sq_abs]
  simp only [Complex.normSq_apply]
  nlinarith [sq_nonneg z.val.im]

def chamberMinus (p : ℝ) : Set Upper := {z | z.val.re < -p/2}
def chamberPlus (p : ℝ) : Set Upper := {z | p/2 ≤ z.val.re}

theorem chamberMinus_measurable (p : ℝ) : MeasurableSet (chamberMinus p) :=
  measurableSet_lt (Complex.continuous_re.measurable.comp measurable_subtype_coe) measurable_const

theorem chamberPlus_measurable (p : ℝ) : MeasurableSet (chamberPlus p) :=
  measurableSet_le measurable_const (Complex.continuous_re.measurable.comp measurable_subtype_coe)

theorem upper_exact_chamber (p : ℝ) (z : Upper) :
    shiftU p z ∈ chamberPlus p ↔ z ∉ chamberMinus p := by
  change p/2 ≤ (shiftP p z).val.re ↔ ¬ z.val.re < -p/2
  rw [shiftP_re,not_lt]
  constructor <;> intro h <;> linarith

theorem lower_exact_chamber (q : ℝ) (z : Upper) :
    lowerU q z ∈ invU ⁻¹' chamberPlus q ↔ z ∉ invU ⁻¹' chamberMinus q := by
  change invU (invU (shiftU q (invU z))) ∈ chamberPlus q ↔ invU z ∉ chamberMinus q
  rw [show invU (invU (shiftU q (invU z)))=shiftU q (invU z) from invU.left_inv _]
  exact upper_exact_chamber q (invU z)

theorem chamber_separation (p q : ℝ) (hp : 15/4≤p) (hq : 15/4≤q) (z : Upper) :
    (z∈chamberMinus p → z∉chamberPlus p ∧ z∉invU ⁻¹' chamberMinus q ∧ z∉invU ⁻¹' chamberPlus q) ∧
    (z∈chamberPlus p → z∉invU ⁻¹' chamberMinus q ∧ z∉invU ⁻¹' chamberPlus q) ∧
    (z∈invU ⁻¹' chamberMinus q → z∉invU ⁻¹' chamberPlus q) := by
  have hZ : |z.val.re| * |(invP z).val.re| ≤ 1 := re_abs_mul_inv_re_abs_le z
  have hCross (a : p/2≤|z.val.re|) (b : q/2≤|(invP z).val.re|) : False := by
    have hm := mul_le_mul a b (by linarith) (abs_nonneg _)
    nlinarith [mul_nonneg (show 0≤p-15/4 by linarith) (show 0≤q-15/4 by linarith)]
  have hm (ha : z.val.re < -p/2) : p/2≤|z.val.re| := by linarith [neg_le_abs z.val.re]
  have hP (ha : p/2≤z.val.re) : p/2≤|z.val.re| := ha.trans (le_abs_self _)
  have hM (ha : (invP z).val.re < -q/2) : q/2≤|(invP z).val.re| := by linarith [neg_le_abs (invP z).val.re]
  have hn (ha : q/2≤(invP z).val.re) : q/2≤|(invP z).val.re| := ha.trans (le_abs_self _)
  change (z.val.re < -p/2 → ¬ p/2≤z.val.re ∧ ¬ (invP z).val.re < -q/2 ∧ ¬ q/2≤(invP z).val.re) ∧
    (p/2≤z.val.re → ¬ (invP z).val.re < -q/2 ∧ ¬ q/2≤(invP z).val.re) ∧
    ((invP z).val.re < -q/2 → ¬ q/2≤(invP z).val.re)
  exact ⟨fun ha => ⟨fun hb=>by linarith, fun hc=>hCross (hm ha) (hM hc),fun hd=>hCross (hm ha) (hn hd)⟩,
     fun hb => ⟨fun hc=>hCross (hP hb) (hM hc),fun hd=>hCross (hP hb) (hn hd)⟩,
     fun hc hd => by linarith⟩

#print axioms chamber_separation
#print axioms lower_exact_chamber
end GWNoAC
