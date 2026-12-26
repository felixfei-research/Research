import KleinGordonCentralGermBound

open Finset
open scoped BigOperators
namespace KGActual

theorem inverseBorel_difference_divisible (U V : ℕ → Fourier) (m : ℕ)
    (h : ∀ j<m, U j=V j) :
    (PowerSeries.X : InnerSeries)^(m+1) ∣ inverseBorel U-inverseBorel V := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro k hk
  rw [map_sub,sub_eq_zero]
  by_cases h0 : k=0
  · subst k; rw [inverseBorel_zero,inverseBorel_zero]
  · simp only [inverseBorel,PowerSeries.coeff_mk,h0,if_false]
    rw [h (k-1) (by omega)]

theorem inverseBorel_coeff_succ (U : ℕ → Fourier) (m : ℕ) :
    PowerSeries.coeff (m+1) (inverseBorel U) = scalarFourier (m.factorial:ℂ)*U m := by
  simp [inverseBorel,PowerSeries.coeff_mk]

/-- Exact first affected Borel-source coefficient of two formal germs with common
lower coefficients. All odd analytic nonlinearity terms j≥5 disappear at this
degree by the actual inverse-radius coefficient divisibility theorem. The leading
cubic contribution has the precise beta-factorial coefficient. -/
theorem actual_borelSource_first_difference (c : ℕ → ℂ) (hc : c 3=1/3)
    (U V : ℕ → Fourier) (m : ℕ) (hm : 2≤m)
    (hU : U 0=leadFourier) (h : ∀ j<m, U j=V j) :
    borelSource c U (m+2)-borelSource c V (m+2) =
      scalarFourier (1/(((m:ℂ)+1)*((m:ℂ)+2)))*(leadFourier^2*(U m-V m)) := by
  let f := inverseBorel U
  let g := inverseBorel V
  have hf0 : PowerSeries.coeff 0 f=0 := inverseBorel_zero U
  have hg0 : PowerSeries.coeff 0 g=0 := inverseBorel_zero V
  have hfd : PowerSeries.X ∣ f := PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hf0])
  have hgd : PowerSeries.X ∣ g := PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hg0])
  have hd : (PowerSeries.X : InnerSeries)^(m+1) ∣ f-g := inverseBorel_difference_divisible U V m h
  have hf1 : PowerSeries.coeff 1 f=leadFourier := by
    change PowerSeries.coeff (0+1) (inverseBorel U)=_
    rw [inverseBorel_coeff_succ,hU]
    simp [scalarFourier_one]
  have hg1 : PowerSeries.coeff 1 g=leadFourier := by
    change PowerSeries.coeff (0+1) (inverseBorel V)=_
    rw [inverseBorel_coeff_succ,← h 0 (by omega),hU]
    simp [scalarFourier_one]
  have hs := Formal.sourceCoeff_first_difference (fun j => scalarFourier (c j)) f g (m+1)
    (by omega) hfd hgd hd (hf1.trans hg1.symm)
  dsimp only at hs
  rw [hc,hf1] at hs
  have hcancel (p : Fourier) : scalarFourier (1/3)*(3*leadFourier^2*p)=leadFourier^2*p := by
    calc
      _ = (scalarFourier (1/3)*3)*leadFourier^2*p := by ring
      _ = _ := by rw [scalar_cubic_cancel,one_mul]
  rw [hcancel] at hs
  have hmcoeff : PowerSeries.coeff (m+1) (f-g) = scalarFourier (m.factorial:ℂ)*(U m-V m) := by
    rw [map_sub]
    change PowerSeries.coeff (m+1) (inverseBorel U)-PowerSeries.coeff (m+1) (inverseBorel V)=_
    rw [inverseBorel_coeff_succ,inverseBorel_coeff_succ]
    ring
  have hfact : ((m+2).factorial:ℂ)=((m:ℂ)+2)*((m:ℂ)+1)*(m.factorial:ℂ) := by
    rw [show m+2=m+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  have hf0' : PowerSeries.coeff 0 (inverseBorel U)=0 := hf0
  have hg0' : PowerSeries.coeff 0 (inverseBorel V)=0 := hg0
  have hSU : borelSource c U (m+2) = scalarFourier (1/((m+2).factorial:ℂ))*Formal.sourceCoeff (fun j => scalarFourier (c j)) f (m+3) := by
    have hh := borelSource_exact c (inverseBorel U) hf0' (m+2)
    rw [borel_inverseBorel U] at hh
    exact hh
  have hSV : borelSource c V (m+2) = scalarFourier (1/((m+2).factorial:ℂ))*Formal.sourceCoeff (fun j => scalarFourier (c j)) g (m+3) := by
    have hh := borelSource_exact c (inverseBorel V) hg0' (m+2)
    rw [borel_inverseBorel V] at hh
    exact hh
  rw [hSU,hSV,← mul_sub]
  change scalarFourier (1/((m+2).factorial:ℂ))*
      (Formal.sourceCoeff (fun j => scalarFourier (c j)) f (m+1+2)-
       Formal.sourceCoeff (fun j => scalarFourier (c j)) g (m+1+2)) = _
  rw [hs,hmcoeff]
  calc
    _ = (scalarFourier (1/((m+2).factorial:ℂ))*scalarFourier (m.factorial:ℂ))*
      (leadFourier^2*(U m-V m)) := by ring
    _ = _ := by
      rw [scalarFourier_mul,hfact]
      congr 1
      have hm0 : (m.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
      field_simp

/-- Actual leading germ difference after central ξ² inversion, in the precise
finite Fourier Wiener norm. This is the exact 2/3 contraction at the current
Taylor degree, not a bound on a hypothesized scalar recurrence. -/
theorem actual_borelSource_central_germ_contraction (c : ℕ → ℂ) (hc : c 3=1/3)
    (U V : ℕ → Fourier) (m : ℕ) (hm : 2≤m)
    (hU : U 0=leadFourier) (h : ∀ j<m,U j=V j) :
    centralL1 (borelSource c U (m+2)-borelSource c V (m+2)) ≤
      (2/3:ℝ)*fourierL1 (U m-V m) := by
  rw [actual_borelSource_first_difference c hc U V m hm hU h]
  exact actual_central_germ_linear_bound m hm (U m-V m)

end KGActual

#print axioms KGActual.actual_borelSource_first_difference
#print axioms KGActual.actual_borelSource_central_germ_contraction
