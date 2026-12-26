import KleinGordonStokesSign
import Mathlib.RingTheory.PowerSeries.Trunc

open Finset
open scoped BigOperators
namespace KGActual
namespace Formal
variable {A : Type*} [CommRing A]

/-- The exact coefficient of the full odd nonlinear forcing applied to a formal
inverse-radius series. Since the input has zero constant coefficient, only the
finite powers appearing here can contribute. The sequence c gives every odd
nonlinearity coefficient, not just the pure cubic. -/
noncomputable def sourceCoeff (c : ℕ → A) (f : PowerSeries A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range (k+1), if 3≤j ∧ Odd j then c j * PowerSeries.coeff k (f^j) else 0

theorem pow_diff_divisible (f g : PowerSeries A) (m j : ℕ)
    (hf : PowerSeries.X ∣ f) (hg : PowerSeries.X ∣ g)
    (hd : PowerSeries.X^m ∣ f-g) :
    (PowerSeries.X : PowerSeries A)^(m+j) ∣ f^(j+1)-g^(j+1) := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    obtain ⟨h,hh⟩ := hd
    obtain ⟨u,hu⟩ := ih
    refine ⟨p*u+h*q^(j+1),?_⟩
    calc
      _ = f*(f^(j+1)-g^(j+1))+(f-g)*g^(j+1) := by ring
      _ = (PowerSeries.X : PowerSeries A)^(m+(j+1))*(p*u+h*q^(j+1)) := by
        rw [hu,hh]
        nth_rw 1 [hp]
        rw [hq,mul_pow]
        simp only [pow_add,pow_one]
        ring

theorem coeff_pow_diff_low (f g : PowerSeries A) (m j k : ℕ) (hj : 1≤j)
    (hf : PowerSeries.X ∣ f) (hg : PowerSeries.X ∣ g)
    (hd : PowerSeries.X^m ∣ f-g) (hk : k < m+j-1) :
    PowerSeries.coeff k (f^j) = PowerSeries.coeff k (g^j) := by
  have h := pow_diff_divisible f g m (j-1) hf hg hd
  rw [show j-1+1=j by omega,show m+(j-1)=m+j-1 by omega] at h
  have hz := PowerSeries.X_pow_dvd_iff.mp h k hk
  rw [map_sub,sub_eq_zero] at hz
  exact hz

theorem sourceCoeff_triangular (c : ℕ → A) (f g : PowerSeries A) (m k : ℕ)
    (hf : PowerSeries.X ∣ f) (hg : PowerSeries.X ∣ g)
    (hd : PowerSeries.X^m ∣ f-g) (hk : k < m+2) :
    sourceCoeff c f k = sourceCoeff c g k := by
  unfold sourceCoeff
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · rw [coeff_pow_diff_low f g m j k (by omega) hf hg hd (by omega)]
  · rfl

/-- At the first degree where a difference in the input can influence the full
nonlinear forcing, only the cubic term contributes. Its exact coefficient is
three times the common leading coefficient squared times the changed input
coefficient. This is the algebraic source of the exceptional central diagonal. -/
theorem cubic_first_difference (f g : PowerSeries A) (m : ℕ) (_hm : 1≤m)
    (hf : PowerSeries.X ∣ f) (hg : PowerSeries.X ∣ g)
    (hd : PowerSeries.X^m ∣ f-g) (hfirst : PowerSeries.coeff 1 f = PowerSeries.coeff 1 g) :
    PowerSeries.coeff (m+2) (f^3-g^3) =
      3*(PowerSeries.coeff 1 f)^2*(PowerSeries.coeff m (f-g)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  obtain ⟨h,hh⟩ := hd
  have he : f^3-g^3 = (PowerSeries.X : PowerSeries A)^(m+2)*(h*(p^2+p*q+q^2)) := by
    calc
      _ = (f-g)*(f^2+f*g+g^2) := by ring
      _ = _ := by
        rw [hh,hp,hq,pow_add,pow_succ,pow_one]
        ring
  have hp0 : PowerSeries.coeff 1 f = PowerSeries.constantCoeff p := by
    rw [hp,← pow_one (PowerSeries.X : PowerSeries A),PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hq0 : PowerSeries.coeff 1 g = PowerSeries.constantCoeff q := by
    rw [hq,← pow_one (PowerSeries.X : PowerSeries A),PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hh0 : PowerSeries.coeff m (f-g) = PowerSeries.constantCoeff h := by
    rw [hh,PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [he,PowerSeries.coeff_X_pow_mul',hp0,hh0]
  simp only [le_refl,if_true,Nat.sub_self]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_add,map_pow]
  have hpq : PowerSeries.constantCoeff p = PowerSeries.constantCoeff q := hp0.symm.trans (hfirst.trans hq0)
  rw [← hpq]
  ring

theorem sourceCoeff_first_difference (c : ℕ → A) (f g : PowerSeries A) (m : ℕ) (hm : 1≤m)
    (hf : PowerSeries.X ∣ f) (hg : PowerSeries.X ∣ g)
    (hd : PowerSeries.X^m ∣ f-g) (hfirst : PowerSeries.coeff 1 f = PowerSeries.coeff 1 g) :
    sourceCoeff c f (m+2)-sourceCoeff c g (m+2) =
      c 3*(3*(PowerSeries.coeff 1 f)^2*(PowerSeries.coeff m (f-g))) := by
  unfold sourceCoeff
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 3]
  · have hodd : Odd (3:ℕ) := by decide
    simp only [hodd,and_true,le_refl,if_true]
    rw [← mul_sub,← map_sub,cubic_first_difference f g m hm hf hg hd hfirst]
  · intro j hj hne
    split_ifs with h
    · have hj5 : 5≤j := by
        obtain ⟨a,ha⟩ := h.2
        omega
      rw [coeff_pow_diff_low f g m j (m+2) (by omega) hf hg hd (by omega),sub_self]
    · simp
  · simp
    omega

end Formal
end KGActual

#print axioms KGActual.Formal.sourceCoeff_triangular
#print axioms KGActual.Formal.cubic_first_difference
#print axioms KGActual.Formal.sourceCoeff_first_difference
