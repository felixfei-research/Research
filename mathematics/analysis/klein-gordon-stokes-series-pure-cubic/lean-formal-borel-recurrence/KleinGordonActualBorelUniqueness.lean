import KleinGordonBorelTransform

open Finset
open scoped BigOperators
namespace KGActual

def NormalizedBorel (c : ℕ → ℂ) (U : ℕ → Fourier) : Prop :=
  U 0=leadFourier ∧ U 1=0 ∧ (∀ m n, U m (-n) = -U m n) ∧
  ∀ m≥2, ∀ n : ℤ, U (m-2) n-((n:ℂ)^2-1)*U m n = borelSource c U m n

theorem inverseBorel_coefficient (U : ℕ → Fourier) (k : ℕ) (hk : 0<k) (n : ℤ) :
    PowerSeries.coeff k (inverseBorel U) n = ((k-1).factorial:ℂ)*U (k-1) n := by
  simp only [inverseBorel,PowerSeries.coeff_mk,hk.ne',if_false,scalarFourier_apply_mul]

theorem NormalizedBorel_to_series (c : ℕ → ℂ) (U : ℕ → Fourier)
    (h : NormalizedBorel c U) : NormalizedSeries c (inverseBorel U) := by
  obtain ⟨h0,h1,ho,he⟩ := h
  let f := inverseBorel U
  have hf0 : PowerSeries.coeff 0 f=0 := inverseBorel_zero U
  have hf1 : PowerSeries.coeff 1 f=leadFourier := by
    change PowerSeries.coeff 1 (inverseBorel U)=_
    simp [inverseBorel,PowerSeries.coeff_mk,h0,scalarFourier_one]
  have hf2 : PowerSeries.coeff 2 f=0 := by
    change PowerSeries.coeff 2 (inverseBorel U)=_
    simp [inverseBorel,PowerSeries.coeff_mk,h1]
  refine ⟨hf0,hf1,hf2,?_,?_⟩
  · intro k n
    by_cases hk : k=0
    · subst k;rw [hf0];simp
    · change PowerSeries.coeff k (inverseBorel U) (-n) = -(PowerSeries.coeff k (inverseBorel U) n)
      rw [inverseBorel_coefficient U k (by omega),inverseBorel_coefficient U k (by omega),ho]
      ring
  · intro k hk n
    by_cases hk2 : k=2
    · subst k
      change ((2-2:ℕ):ℂ)*((2-1:ℕ):ℂ)*(PowerSeries.coeff (2-2) f) n-
        ((n:ℂ)^2-1)*(PowerSeries.coeff 2 f) n = (Formal.sourceCoeff (fun j => scalarFourier (c j)) f 2) n
      rw [hf2]
      norm_num
      have hz : Formal.sourceCoeff (fun j => scalarFourier (c j)) f 2=0 := by
        unfold Formal.sourceCoeff
        apply Finset.sum_eq_zero
        intro j hj
        have h := Finset.mem_range.mp hj
        have hn : ¬(3≤j ∧ Odd j) := by omega
        simp [hn]
      rw [hz]
      rfl
    · have hk3 : 3≤k := by omega
      let m := k-1
      have hm : 2≤m := by unfold m;omega
      have hh := he m hm n
      rw [← borel_inverseBorel U] at hh
      rw [borelSource_exact c f hf0,scalarFourier_apply_mul,borelConst_inverse_factorial,borelConst_inverse_factorial] at hh
      have hidx1 : m+1=k := by unfold m; omega
      have hidx2 : m-2+1=k-2 := by unfold m;omega
      rw [hidx1,hidx2] at hh
      have hfact : (m.factorial:ℂ) = ((k-1:ℕ):ℂ)*((k-2:ℕ):ℂ)*((m-2).factorial:ℂ) := by
        have hA := Nat.factorial_succ (m-1)
        have hB := Nat.factorial_succ (m-2)
        rw [show m-1+1=m by omega] at hA
        rw [show m-2+1=m-1 by omega] at hB
        have hnat : m.factorial = (k-1)*(k-2)*(m-2).factorial := by
          rw [hA,hB,show m=k-1 by rfl,show k-1-1=k-2 by omega,show k-1-2=m-2 by rfl]
          ring
        exact_mod_cast hnat
      have hm0 : (m.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hm'0 : ((m-2).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (m-2)
      have hscaled := congrArg (fun z : ℂ => z*(m.factorial:ℂ)) hh
      have hconv : (m.factorial:ℂ)/((m-2).factorial:ℂ) = ((k-1:ℕ):ℂ)*((k-2:ℕ):ℂ) := by
        rw [hfact];field_simp
      calc
        _ = (((PowerSeries.coeff (k-2) f n)/((m-2).factorial:ℂ)) -
            ((n:ℂ)^2-1)*((PowerSeries.coeff k f n)/(m.factorial:ℂ)))*(m.factorial:ℂ) := by
          field_simp [hm0,hm'0]
          rw [hfact]
          ring
        _ = _ := by rw [hh];field_simp; rfl

theorem actual_normalized_borel_unique (c : ℕ → ℂ) (hc : c 3=1/3) (U V : ℕ → Fourier)
    (hU : NormalizedBorel c U) (hV : NormalizedBorel c V) : U=V := by
  have hh := actual_normalized_series_unique c hc _ _ (NormalizedBorel_to_series c U hU)
    (NormalizedBorel_to_series c V hV)
  rw [← borel_inverseBorel U,← borel_inverseBorel V,hh]

end KGActual

#print axioms KGActual.NormalizedBorel_to_series
#print axioms KGActual.actual_normalized_borel_unique
