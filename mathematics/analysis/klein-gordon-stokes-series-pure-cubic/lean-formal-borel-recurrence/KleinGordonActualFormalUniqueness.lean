import KleinGordonBorelRecurrence
import Mathlib.Algebra.MonoidAlgebra.Basic

open Finset
open scoped BigOperators
namespace KGActual

abbrev Fourier := AddMonoidAlgebra ℂ ℤ
abbrev InnerSeries := PowerSeries Fourier

noncomputable def scalarFourier (z : ℂ) : Fourier := AddMonoidAlgebra.single 0 z

/-- Fourier coefficients of the paper's actual leading mode 2 sqrt(2) sin τ:
−i sqrt 2 at +1 and +i sqrt 2 at −1. -/
noncomputable def leadAmplitude : ℂ := -(Real.sqrt 2 : ℂ)*Complex.I

noncomputable def leadFourier : Fourier :=
  AddMonoidAlgebra.single 1 leadAmplitude + AddMonoidAlgebra.single (-1) (-leadAmplitude)

theorem leadAmplitude_sq : leadAmplitude^2 = -2 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast hs
  unfold leadAmplitude
  rw [mul_pow,neg_sq,hc,pow_two,Complex.I_mul_I]
  norm_num

theorem leadFourier_sq : leadFourier^2 =
    AddMonoidAlgebra.single 2 (-2) + AddMonoidAlgebra.single 0 4 +
      AddMonoidAlgebra.single (-2) (-2) := by
  have ha : leadAmplitude*leadAmplitude = -2 := by rw [← pow_two,leadAmplitude_sq]
  have hb : leadAmplitude*(-leadAmplitude) = 2 := by rw [mul_neg,ha];norm_num
  have hc : (-leadAmplitude)*leadAmplitude = 2 := by rw [neg_mul,ha];norm_num
  have hd : (-leadAmplitude)*(-leadAmplitude) = -2 := by rw [neg_mul_neg,ha]
  unfold leadFourier
  simp only [pow_two,add_mul,mul_add,AddMonoidAlgebra.single_mul_single,ha,hb,hc,hd]
  norm_num
  have he : (AddMonoidAlgebra.single 0 2 : Fourier)+AddMonoidAlgebra.single 0 2 = AddMonoidAlgebra.single 0 4 := by
    rw [← AddMonoidAlgebra.single_add]; norm_num
  rw [← he]
  abel

/-- Exact central linearization P₁(A₀² v)=6 v on the odd ±1 Fourier subspace. -/
theorem leadFourier_sq_central (v : Fourier) (hodd : v (-1) = -v 1) (h3 : v 3 = 0) :
    (leadFourier^2*v) 1 = 6*v 1 := by
  rw [leadFourier_sq,add_mul,add_mul]
  change ((AddMonoidAlgebra.single 2 (-2) : Fourier)*v) 1+((AddMonoidAlgebra.single 0 4 : Fourier)*v) 1+((AddMonoidAlgebra.single (-2) (-2) : Fourier)*v) 1 = _
  simp only [AddMonoidAlgebra.single_mul_apply]
  norm_num
  rw [hodd,h3]
  ring

theorem scalar_cubic_cancel : scalarFourier (1/3) * (3:Fourier) = 1 := by
  unfold scalarFourier
  change AddMonoidAlgebra.single 0 (1/3) * ((3:ℕ):Fourier) = 1
  rw [AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_mul_single]
  norm_num

/-- Normalized original inverse-radius Fourier equation. This is the exact
coefficient equation of v_rr+v_ττ+v=N(v); all positive odd nonlinear powers are
present in the source. The translation coefficient at r^-2 is fixed to zero. -/
def NormalizedSeries (c : ℕ → ℂ) (f : InnerSeries) : Prop :=
  PowerSeries.coeff 0 f = 0 ∧
  PowerSeries.coeff 1 f = leadFourier ∧
  PowerSeries.coeff 2 f = 0 ∧
  (∀ k n, (PowerSeries.coeff k f) (-n) = -(PowerSeries.coeff k f) n) ∧
  ∀ k≥2, ∀ n : ℤ,
    ((k-2:ℕ):ℂ)*((k-1:ℕ):ℂ)*(PowerSeries.coeff (k-2) f) n -
      ((n:ℂ)^2-1)*(PowerSeries.coeff k f) n =
    (Formal.sourceCoeff (fun j => scalarFourier (c j)) f k) n

theorem mode_factor_nonzero (n : ℤ) (hn1 : n ≠ 1) (hn2 : n ≠ -1) :
    ((n:ℂ)^2-1) ≠ 0 := by
  intro he
  have h : ((n:ℂ)-1)*((n:ℂ)+1)=0 := by linear_combination he
  rcases mul_eq_zero.mp h with h|h
  · have hz : (n:ℂ) = 1 := sub_eq_zero.mp h
    exact hn1 (by exact_mod_cast hz)
  · have hz : (n:ℂ) = -1 := eq_neg_of_add_eq_zero_left h
    exact hn2 (by exact_mod_cast hz)

/-- The original normalized Fourier power series is unique, for every analytic
odd nonlinearity's formal coefficient sequence with cubic coefficient 1/3.
Every noncentral mode at a new degree is forced by lower degrees, and the
central mode is forced two degrees later by the genuine cubic diagonal 6.
No analytic convergence statement is used or claimed here. -/
theorem actual_normalized_series_unique (c : ℕ → ℂ) (hc : c 3=1/3) (f g : InnerSeries)
    (hf : NormalizedSeries c f) (hg : NormalizedSeries c g) : f=g := by
  obtain ⟨hf0,hf1,hf2,hfo,hfe⟩ := hf
  obtain ⟨hg0,hg1,hg2,hgo,hge⟩ := hg
  have hfd : PowerSeries.X ∣ f := PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hf0])
  have hgd : PowerSeries.X ∣ g := PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hg0])
  have hfirst := hf1.trans hg1.symm
  ext k n
  have hall (k : ℕ) : PowerSeries.coeff k f = PowerSeries.coeff k g := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k<3
      · interval_cases k
        · rw [hf0,hg0]
        · rw [hf1,hg1]
        · rw [hf2,hg2]
      · have hk3 : 3≤k := by omega
        have hdiff : (PowerSeries.X : InnerSeries)^k ∣ f-g := by
          apply PowerSeries.X_pow_dvd_iff.mpr
          intro j hj
          rw [map_sub,ih j hj,sub_self]
        have hsource := Formal.sourceCoeff_triangular (fun j => scalarFourier (c j)) f g k k hfd hgd hdiff (by omega)
        let v := PowerSeries.coeff k (f-g)
        have hv (n : ℤ) : v n = (PowerSeries.coeff k f) n-(PowerSeries.coeff k g) n := by
          unfold v; rw [map_sub];rfl
        have hnon (n : ℤ) (hn1 : n≠1) (hn2 : n≠ -1) : v n=0 := by
          have h := hfe k (by omega) n
          have h' := hge k (by omega) n
          rw [ih (k-2) (by omega),hsource] at h
          have hmul : ((n:ℂ)^2-1)*v n=0 := by rw [hv];linear_combination h'-h
          exact (mul_eq_zero.mp hmul).resolve_left (mode_factor_nonzero n hn1 hn2)
        have hodd : v (-1) = -v 1 := by
          rw [hv,hv,hfo k 1,hgo k 1]
          ring
        have h3 : v 3=0 := hnon 3 (by decide) (by decide)
        have hcentral := leadFourier_sq_central v hodd h3
        have hsrc := Formal.sourceCoeff_first_difference (fun j => scalarFourier (c j)) f g k (by omega) hfd hgd hdiff hfirst
        dsimp only at hsrc
        rw [hc,hf1] at hsrc
        change Formal.sourceCoeff (fun j => scalarFourier (c j)) f (k+2)-
          Formal.sourceCoeff (fun j => scalarFourier (c j)) g (k+2) =
          scalarFourier (1/3)*(3*leadFourier^2*v) at hsrc
        have hcancel : scalarFourier (1/3)*(3*leadFourier^2*v) = leadFourier^2*v := by
          calc
            _ = (scalarFourier (1/3)*3)*leadFourier^2*v := by ring
            _ = _ := by rw [scalar_cubic_cancel,one_mul]
        rw [hcancel] at hsrc
        have hs1 := congrArg (fun p : Fourier => p 1) hsrc
        change (Formal.sourceCoeff (fun j => scalarFourier (c j)) f (k+2)) 1-
          (Formal.sourceCoeff (fun j => scalarFourier (c j)) g (k+2)) 1 =
          (leadFourier^2*v) 1 at hs1
        rw [hcentral] at hs1
        have h1 := hfe (k+2) (by omega) 1
        have h1' := hge (k+2) (by omega) 1
        norm_num at h1 h1'
        have heq : (k:ℂ)*((k:ℂ)+1)*v 1 = 6*v 1 := by
          rw [hv]
          rw [hv] at hs1
          linear_combination h1-h1'+hs1
        have hkne : (k:ℂ)*((k:ℂ)+1)-6 ≠ 0 := by
          intro hh
          have hreal : (k:ℝ)*((k:ℝ)+1)-6=0 := by exact_mod_cast hh
          have hkreal : 3≤(k:ℝ) := by exact_mod_cast hk3
          nlinarith [sq_nonneg ((k:ℝ)-3)]
        have hmul : ((k:ℂ)*((k:ℂ)+1)-6)*v 1=0 := by linear_combination heq
        have hv1 := (mul_eq_zero.mp hmul).resolve_left hkne
        have hvn : v (-1)=0 := by rw [hodd,hv1,neg_zero]
        apply Finsupp.ext
        intro n
        have hz : v n=0 := by
          by_cases h : n=1
          · simpa [h] using hv1
          · by_cases h' : n= -1
            · simpa [h'] using hvn
            · exact hnon n h h'
        rw [hv] at hz
        exact sub_eq_zero.mp hz
  exact congrArg (fun p : Fourier => p n) (hall k)

end KGActual

#print axioms KGActual.leadFourier_sq_central
#print axioms KGActual.actual_normalized_series_unique
