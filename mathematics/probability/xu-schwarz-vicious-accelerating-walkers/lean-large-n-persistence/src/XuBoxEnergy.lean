import XuBoxReturn
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

noncomputable def controlSecond (δ a b s : ℝ) : ℝ :=
  a*(-6+12*s)+(b-3*δ*a/2)*(-4+6*s)

noncomputable def controlForce (δ a b s : ℝ) : ℝ :=
  controlSecond δ a b s + 2*δ*controlDerivative δ a b s +
    (3*δ^2/4)*controlPosition δ a b s

theorem controlForce_abs_le {δ a b s : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ (1:ℝ)/32) (hb : |b| ≤ (1:ℝ)/32) :
    |controlForce δ a b s| ≤ 5 := by
  have hd0 := hd.1
  have hd1 := hd.2
  have hs0 := hs.1
  have hs1 := hs.2
  have hδ : |3*δ/2*a| ≤ (3:ℝ)/64 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*δ/2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (abs_nonneg a)]
  have hab : |b - 3*δ*a/2| ≤ (5:ℝ)/64 := by
    have e : 3*δ*a/2 = 3*δ/2*a := by ring
    rw [e]
    linarith [abs_sub b (3*δ/2*a), hδ]
  have hc : |(-6 + 12*s)| ≤ 6 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hk : |(-4 + 6*s)| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hsec : |controlSecond δ a b s| ≤ (1:ℝ)/2 := by
    unfold controlSecond
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ha hc (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/32)
    have h2 := mul_le_mul hab hk (abs_nonneg _) (by norm_num : 0 ≤ (5:ℝ)/64)
    linarith
  have hs2 : s^2 ≤ s := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hc' : |(-6*s+6*s^2)| ≤ 6 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hk' : |(1-4*s+3*s^2)| ≤ 4 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hder : |controlDerivative δ a b s| ≤ (1:ℝ)/2 := by
    unfold controlDerivative
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul ha hc' (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/32)
    have h2 := mul_le_mul hab hk' (abs_nonneg _) (by norm_num : 0 ≤ (5:ℝ)/64)
    linarith
  have hp := controlPosition_abs_le hd0 hd1 hs0 hs1 ha hb
  have hd2 : δ^2 ≤ 1 := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd1)]
  have h1 : |2*δ*controlDerivative δ a b s| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*δ)]
    have h := mul_le_mul (by linarith : 2*δ ≤ 2) hder (abs_nonneg _) (by norm_num : 0 ≤ (2:ℝ))
    norm_num at h
    exact h
  have h2 : |3*δ^2/4*controlPosition δ a b s| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*δ^2/4)]
    have h := mul_le_mul (by linarith : 3*δ^2/4 ≤ 1) hp (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
    linarith
  unfold controlForce
  linarith [abs_add_le (controlSecond δ a b s + 2*δ*controlDerivative δ a b s)
      (3*δ^2/4*controlPosition δ a b s),
    abs_add_le (controlSecond δ a b s) (2*δ*controlDerivative δ a b s)]

theorem controlEnergy_le {δ a b : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1)
    (ha : |a| ≤ (1:ℝ)/32) (hb : |b| ≤ (1:ℝ)/32) :
    (∫ s in (0:ℝ)..1, controlForce δ a b s ^ 2) ≤ 25 := by
  have hc : Continuous (controlForce δ a b) := by
    unfold controlForce controlSecond controlDerivative controlPosition
    fun_prop
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (controlForce δ a b s)^2 ≤ 25 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (controlForce_abs_le hd hs ha hb) 2
    rw [sq_abs] at h; norm_num at h; exact h
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((hc.pow 2).intervalIntegrable 0 1)
    ((continuous_const : Continuous fun _ : ℝ => (25:ℝ)).intervalIntegrable 0 1) hp
  simpa using h


theorem controlDerivative_hasDerivAt (δ a b s : ℝ) :
    HasDerivAt (controlDerivative δ a b) (controlSecond δ a b s) s := by
  unfold controlDerivative controlSecond
  convert ((((hasDerivAt_id s).const_mul (-6)).add (((hasDerivAt_id s).pow 2).const_mul 6)).const_mul a).add
    (((((hasDerivAt_const s 1).sub ((hasDerivAt_id s).const_mul 4)).add
      (((hasDerivAt_id s).pow 2).const_mul 3))).const_mul (b - 3*δ*a/2)) using 1
  dsimp
  ring

theorem control_satisfies_kinetic_equations (δ a b s : ℝ) :
    HasDerivAt (controlPosition δ a b)
      (controlVelocity δ a b s - (3*δ/2)*controlPosition δ a b s) s ∧
    HasDerivAt (controlVelocity δ a b)
      (controlForce δ a b s - (δ/2)*controlVelocity δ a b s) s := by
  constructor
  · convert controlPosition_hasDerivAt δ a b s using 1
    unfold controlVelocity
    ring
  · unfold controlVelocity
    convert (controlDerivative_hasDerivAt δ a b s).add
      ((controlPosition_hasDerivAt δ a b s).const_mul (3*δ/2)) using 1
    simp only [controlForce,Pi.add_apply]
    ring

end XuLargeN
