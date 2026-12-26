import KleinGordonActualFormalUniqueness

open Finset
open scoped BigOperators
namespace KGActual

theorem scalarFourier_mul (a b : ℂ) : scalarFourier a*scalarFourier b=scalarFourier (a*b) := by
  simp [scalarFourier,AddMonoidAlgebra.single_mul_single]

theorem scalarFourier_one : scalarFourier 1=1 :=
  AddMonoidAlgebra.one_def.symm

theorem scalarFourier_apply_mul (a : ℂ) (p : Fourier) (n : ℤ) :
    (scalarFourier a*p) n = a*p n := by
  rw [scalarFourier,AddMonoidAlgebra.single_mul_apply]
  simp

/-- Actual factorial-normalized coefficient transform r^(-l) ↦ ξ^(l−1)/(l−1)!,
retaining the full Fourier coefficient algebra. -/
noncomputable def borelCoeff (f : InnerSeries) (m : ℕ) : Fourier :=
  scalarFourier (1/(m.factorial:ℂ))*PowerSeries.coeff (m+1) f

/-- Formal straight-segment convolution, derived below from the exact beta-factorial
coefficient of raw inverse-radius multiplication. -/
noncomputable def borelConvolution (U V : ℕ → Fourier) (m : ℕ) : Fourier :=
  ∑ i ∈ Finset.range m, scalarFourier (((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ)) *
      U i * V (m-1-i)

theorem coeff_mul_zero_constant (f g : InnerSeries) (m : ℕ)
    (hf : PowerSeries.coeff 0 f=0) (hg : PowerSeries.coeff 0 g=0) :
    PowerSeries.coeff (m+1) (f*g) =
      ∑ i ∈ Finset.range m, PowerSeries.coeff (i+1) f * PowerSeries.coeff (m-i) g := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f*PowerSeries.coeff j g),Finset.sum_range_succ]
  simp only [Nat.sub_self, hg,mul_zero,add_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero,hf,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show m+1-(i+1)=m-i by omega]

/-- Borel convolution is exactly the factorial transform of raw inverse-radius
multiplication, for any two series with vanishing constant term. -/
theorem borel_product_is_convolution (f g : InnerSeries) (hf : PowerSeries.coeff 0 f=0)
    (hg : PowerSeries.coeff 0 g=0) :
    borelCoeff (f*g)=borelConvolution (borelCoeff f) (borelCoeff g) := by
  funext m
  unfold borelCoeff borelConvolution
  rw [coeff_mul_zero_constant f g m hf hg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hidx : m-1-i+1=m-i := by have h := Finset.mem_range.mp hi;omega
  dsimp only
  rw [hidx]
  have hi0 : (i.factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero i)
  have hj0 : ((m-1-i).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (m-1-i))
  have hm0 : (m.factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  calc
    _ = (scalarFourier (((i.factorial:ℂ)*((m-1-i).factorial:ℂ))/(m.factorial:ℂ))*
          scalarFourier (1/(i.factorial:ℂ))*scalarFourier (1/((m-1-i).factorial:ℂ))) *
          (PowerSeries.coeff (i+1) f * PowerSeries.coeff (m-i) g) := by
      rw [scalarFourier_mul,scalarFourier_mul]
      congr 2
      field_simp
    _ = _ := by ring

noncomputable def borelFold (U : ℕ → Fourier) (j : ℕ) : ℕ → Fourier :=
  match j with
  | 0 => fun _ => 0
  | 1 => U
  | j+2 => borelConvolution U (borelFold U (j+1))

theorem coeff0_pow_zero (f : InnerSeries) (hf : PowerSeries.coeff 0 f=0) (j : ℕ) (hj : 1≤j) :
    PowerSeries.coeff 0 (f^j)=0 := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow] at hf ⊢
  rw [hf,zero_pow (by omega : j≠0)]

theorem borel_pow_is_fold (f : InnerSeries) (hf : PowerSeries.coeff 0 f=0) (j : ℕ) (hj : 1≤j) :
    borelCoeff (f^j)=borelFold (borelCoeff f) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j=0
    · subst j; simp [borelFold]
    · have hj' : 1≤j := by omega
      have hg0 := coeff0_pow_zero f hf j hj'
      rw [pow_succ',borel_product_is_convolution f (f^j) hf hg0,ih hj']
      cases j with
      | zero => contradiction
      | succ j => rfl

/-- The full nonlinear Borel source; all odd powers j≥3 with possible degree
contribution appear, not merely a cubic approximant. -/
noncomputable def borelSource (c : ℕ → ℂ) (U : ℕ → Fourier) (m : ℕ) : Fourier :=
  ∑ j ∈ Finset.range (m+2), if 3≤j ∧ Odd j then scalarFourier (c j)*borelFold U j m else 0

theorem borelSource_exact (c : ℕ → ℂ) (f : InnerSeries) (hf : PowerSeries.coeff 0 f=0)
    (m : ℕ) :
    borelSource c (borelCoeff f) m = scalarFourier (1/(m.factorial:ℂ))*
      Formal.sourceCoeff (fun j => scalarFourier (c j)) f (m+1) := by
  unfold borelSource Formal.sourceCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h
  · rw [← borel_pow_is_fold f hf j (by omega)]
    unfold borelCoeff
    ring
  · simp

theorem borelConst_inverse_factorial (f : InnerSeries) (m : ℕ) (n : ℤ) :
    borelCoeff f m n = PowerSeries.coeff (m+1) f n / (m.factorial:ℂ) := by
  unfold borelCoeff
  rw [scalarFourier_apply_mul]
  ring

/-- The actual normalized inverse-radius coefficient equation transforms into the
full Borel equation D(ξ)U=Σ c_j U^{*j}, at all degrees m≥2 and all modes. -/
theorem actual_borel_equation_high_degree (c : ℕ → ℂ) (f : InnerSeries)
    (h : NormalizedSeries c f) (m : ℕ) (hm : 2≤m) (n : ℤ) :
    borelCoeff f (m-2) n-((n:ℂ)^2-1)*borelCoeff f m n =
      borelSource c (borelCoeff f) m n := by
  obtain ⟨h0,_,_,_,he⟩ := h
  have hh := he (m+1) (by omega) n
  rw [show m+1-2=m-1 by omega,show m+1-1=m by omega] at hh
  rw [borelSource_exact c f h0,scalarFourier_apply_mul,borelConst_inverse_factorial,borelConst_inverse_factorial]
  rw [show m-2+1=m-1 by omega]
  have hm0 : (m.factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  have hm'0 : ((m-2).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (m-2))
  have hfact : (m.factorial:ℂ) = (m:ℂ)*((m-1:ℕ):ℂ)*((m-2).factorial:ℂ) := by
    have hnat : m.factorial = m*(m-1)*(m-2).factorial := by
      have hA := Nat.factorial_succ (m-1)
      have hB := Nat.factorial_succ (m-2)
      rw [show m-1+1=m by omega] at hA
      rw [show m-2+1=m-1 by omega] at hB
      rw [hA,hB]
      ring
    exact_mod_cast hnat
  have hconv : (m.factorial:ℂ)/((m-2).factorial:ℂ) = (m:ℂ)*((m-1:ℕ):ℂ) := by
    rw [hfact]; field_simp
  apply (mul_right_cancel₀ hm0)
  calc
    _ = ((m.factorial:ℂ)/((m-2).factorial:ℂ))*PowerSeries.coeff (m-1) f n -
        ((n:ℂ)^2-1)*PowerSeries.coeff (m+1) f n := by field_simp
    _ = (Formal.sourceCoeff (fun j => scalarFourier (c j)) f (m+1)) n := by rw [hconv]; linear_combination hh
    _ = _ := by field_simp

/-- The exact inverse formal Borel transform on zero-constant series. -/
noncomputable def inverseBorel (U : ℕ → Fourier) : InnerSeries :=
  PowerSeries.mk (fun k => if k=0 then 0 else
    scalarFourier ((k-1).factorial:ℂ)*U (k-1))

theorem inverseBorel_zero (U : ℕ → Fourier) : PowerSeries.coeff 0 (inverseBorel U)=0 := by
  simp [inverseBorel,PowerSeries.coeff_mk]

theorem inverseBorel_borel (f : InnerSeries) (h0 : PowerSeries.coeff 0 f=0) :
    inverseBorel (borelCoeff f)=f := by
  apply PowerSeries.ext
  intro k
  by_cases h : k=0
  · subst k;rw [inverseBorel_zero,h0]
  · simp only [inverseBorel,PowerSeries.coeff_mk,h,if_false,borelCoeff]
    rw [show k-1+1=k by omega,← mul_assoc,scalarFourier_mul]
    have hn : ((k-1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (k-1)
    rw [show ((k-1).factorial:ℂ)*(1/((k-1).factorial:ℂ))=1 by field_simp,
      scalarFourier_one,one_mul]

theorem borel_inverseBorel (U : ℕ → Fourier) : borelCoeff (inverseBorel U)=U := by
  funext m
  simp only [borelCoeff,inverseBorel,PowerSeries.coeff_mk,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
  rw [← mul_assoc,scalarFourier_mul]
  have hn : (m.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [show (1/(m.factorial:ℂ))*(m.factorial:ℂ)=1 by field_simp,scalarFourier_one,one_mul]

theorem borelSource_initial_zero (c : ℕ → ℂ) (U : ℕ → Fourier) (m : ℕ) (hm : m<2) :
    borelSource c U m=0 := by
  unfold borelSource
  apply Finset.sum_eq_zero
  intro j hj
  have h := Finset.mem_range.mp hj
  have h' : ¬ (3≤j ∧ Odd j) := by omega
  simp [h']

theorem actual_borel_initial_coefficients (c : ℕ → ℂ) (f : InnerSeries) (h : NormalizedSeries c f) :
    borelCoeff f 0=leadFourier ∧ borelCoeff f 1=0 := by
  obtain ⟨h0,h1,h2,_,_⟩ := h
  simp [borelCoeff,h1,h2,scalarFourier_one]

/-- Actual Borel equation, with low degrees included. The central multiplier
vanishes only for n=±1, and only those leading Fourier modes are nonzero. -/
theorem actual_borel_equation_all_degrees (c : ℕ → ℂ) (f : InnerSeries)
    (h : NormalizedSeries c f) (m : ℕ) (n : ℤ) :
    (if 2≤m then borelCoeff f (m-2) n else 0)-((n:ℂ)^2-1)*borelCoeff f m n =
      borelSource c (borelCoeff f) m n := by
  by_cases hm : 2≤m
  · rw [if_pos hm]
    exact actual_borel_equation_high_degree c f h m hm n
  · have hm' : m<2 := by omega
    rw [if_neg hm,borelSource_initial_zero c (borelCoeff f) m hm']
    obtain ⟨h0,h1⟩ := actual_borel_initial_coefficients c f h
    interval_cases m
    · rw [h0]
      change 0-((n:ℂ)^2-1)*leadFourier n = 0
      by_cases hn : n=1
      · subst n; norm_num
      · by_cases hn' : n= -1
        · subst n; norm_num
        · have hz : leadFourier n=0 := by
            unfold leadFourier
            change (AddMonoidAlgebra.single 1 leadAmplitude) n+
              (AddMonoidAlgebra.single (-1) (-leadAmplitude)) n=0
            simp [AddMonoidAlgebra.single_apply,Ne.symm hn,Ne.symm hn']
          rw [hz,mul_zero,sub_zero]
    · rw [h1]
      simp

end KGActual

#print axioms KGActual.borel_product_is_convolution
#print axioms KGActual.borel_pow_is_fold
#print axioms KGActual.borelSource_exact
#print axioms KGActual.actual_borel_equation_high_degree
#print axioms KGActual.inverseBorel_borel
#print axioms KGActual.borel_inverseBorel
#print axioms KGActual.actual_borel_equation_all_degrees
