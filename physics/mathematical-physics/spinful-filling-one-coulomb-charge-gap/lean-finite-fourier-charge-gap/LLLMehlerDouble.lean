import LLLComplexMoments
import LLLMehlerEigen
import LLLCharacteristic

open MeasureTheory
namespace LLLCharge
noncomputable section

def mehlerExponent (r x y u v : ℝ) : ℂ :=
  -((u : ℂ)^2+(v : ℂ)^2)/2 +
    (r : ℂ)*((x : ℂ)+Complex.I*(u : ℂ))*((y : ℂ)+Complex.I*(v : ℂ))

def gaussRoot : ℂ := (2*(Real.pi : ℂ))^(1/2 : ℂ)

def mehlerOne (r x y u : ℝ) : ℂ :=
   - (1-(r : ℂ)^2)*(u : ℂ)^2/2
   + Complex.I*((r : ℂ)*(y : ℂ)-(r : ℂ)^2*(x : ℂ))*(u : ℂ)
   + ((r : ℂ)*(x : ℂ)*(y : ℂ)-(r : ℂ)^2*(x : ℂ)^2/2)

theorem mehler_integral_inner (r x y u : ℝ) :
    (∫ v : ℝ, Complex.exp (mehlerExponent r x y u v)) =
      gaussRoot * Complex.exp (mehlerOne r x y u) := by
  let c := Complex.I * (r : ℂ) * ((x : ℂ) + Complex.I*(u : ℂ))
  let d := -(u : ℂ)^2/2 + (r : ℂ)*((x : ℂ)+Complex.I*(u : ℂ))*(y : ℂ)
  have H (v : ℝ) : mehlerExponent r x y u v = (-1/2 : ℂ)*(v : ℂ)^2+c*(v : ℂ)+d := by
    unfold mehlerExponent
    dsimp [c,d]
    ring
  simp_rw [H]
  rw [integral_cexp_quadratic (by norm_num [Complex.div_re,Complex.normSq] :
    (-1/2 : ℂ).re < 0)]
  congr 1
  · unfold gaussRoot
    congr 1
    ring
  · congr 1
    dsimp [mehlerOne,c,d]
    ring_nf
    rw [Complex.I_sq, show Complex.I^3 = -Complex.I by rw [pow_succ, Complex.I_sq,neg_one_mul],
        show Complex.I^4 = 1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]; norm_num]
    ring

theorem mehler_integral_double {r : ℝ} (hr : 0<1-r^2) (x y : ℝ) :
    (∫ u : ℝ, ∫ v : ℝ, Complex.exp (mehlerExponent r x y u v)) =
      gaussRoot * ((2*(Real.pi : ℂ)/(1-(r : ℂ)^2))^(1/2 : ℂ)) *
        Complex.exp (((r : ℂ)*(x : ℂ)*(y : ℂ) -
          (r : ℂ)^2*((x : ℂ)^2+(y : ℂ)^2)/2)/(1-(r : ℂ)^2)) := by
  let D : ℂ := 1-(r : ℂ)^2
  have hD : D = ((1-r^2:ℝ):ℂ) := by push_cast; rfl
  have hD0 : D ≠ 0 := by rw [hD]; exact_mod_cast hr.ne'
  have hneg : (-D/2).re < 0 := by
    rw [hD, ← Complex.ofReal_neg,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_div, Complex.ofReal_re]
    linarith
  simp_rw [mehler_integral_inner,integral_const_mul]
  have E (u : ℝ) : mehlerOne r x y u =
      (-D/2)*(u : ℂ)^2 +
        (Complex.I*((r : ℂ)*(y : ℂ)-(r : ℂ)^2*(x : ℂ)))*(u : ℂ) +
        ((r : ℂ)*(x : ℂ)*(y : ℂ)-(r : ℂ)^2*(x : ℂ)^2/2) := by
    unfold mehlerOne
    ring
  simp_rw [E]
  rw [integral_cexp_quadratic hneg,← mul_assoc]
  congr 1
  · congr 2
    change (Real.pi : ℂ)/ -(-D/2) = 2*(Real.pi : ℂ)/D
    field_simp
  · congr 1
    dsimp [D] at hD0 ⊢
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

#print axioms mehler_integral_double
end
end LLLCharge
