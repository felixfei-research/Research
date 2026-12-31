import KlingerStirlingOffset

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace PushyBethe

def rangeMass (D C m : ℕ) (p : ℝ) : ℝ :=
  (C:ℝ)/(C+D*m:ℕ)*((C+D*m).choose m:ℝ)*p^m*(1-p)^(C+(D-1)*m)

def rangeRate (D : ℕ) (p : ℝ) : ℝ := binomialBase D*p*(1-p)^(D-1)
def rangeAmplitude (D C : ℕ) (p : ℝ) : ℝ :=
  (C:ℝ)/D*binomialCoefficient D*((D:ℝ)*(1-p)/((D:ℝ)-1))^C

theorem rangeMass_stirling (D C : ℕ) (hD : 2≤D) (p : ℝ) :
    (fun m : ℕ=>rangeMass D C m p) ~[atTop]
      (fun m=>rangeAmplitude D C p / ((m:ℝ)*Real.sqrt (m:ℝ)) * rangeRate D p^m) := by
  have h := ((prefactor_asymptotic D C (by omega)).mul
    ((base_binomial_asymptotic D hD).mul (offset_product_asymptotic D C hD))).mul
      (IsEquivalent.refl : (fun m : ℕ=>p^m) ~[atTop] (fun m=>p^m))
  have h' := h.mul (IsEquivalent.refl :
      (fun m : ℕ=>(1-p)^(C+(D-1)*m)) ~[atTop] (fun m=>(1-p)^(C+(D-1)*m)))
  have heL : (fun m : ℕ=>((C:ℝ)/((C+D*m:ℕ):ℝ)*(((D*m).choose m:ℝ)*offsetProduct D C m))*p^m*
      (1-p)^(C+(D-1)*m)) =ᶠ[atTop] (fun m=>rangeMass D C m p) := by
    filter_upwards [] with m
    rw [rangeMass,offset_choose_exact D C m (by omega)]
  have heR : (fun m : ℕ=>((C:ℝ)/((D:ℝ)*(m:ℝ))*(binomialCoefficient D/Real.sqrt (m:ℝ)*binomialBase D^m*
       ((D:ℝ)/((D:ℝ)-1))^C))*p^m*(1-p)^(C+(D-1)*m)) =ᶠ[atTop]
       (fun m=>rangeAmplitude D C p/((m:ℝ)*Real.sqrt (m:ℝ))*rangeRate D p^m) := by
    filter_upwards [] with m
    unfold rangeAmplitude rangeRate
    rw [pow_add,pow_mul,mul_pow,mul_pow,show ((D:ℝ)*(1-p)/((D:ℝ)-1))^C =
      ((D:ℝ)/((D:ℝ)-1))^C*(1-p)^C from by rw [←mul_pow]; congr 1; ring]
    ring
  exact (h'.congr_left heL).congr_right heR

#print axioms rangeMass_stirling
end PushyBethe
