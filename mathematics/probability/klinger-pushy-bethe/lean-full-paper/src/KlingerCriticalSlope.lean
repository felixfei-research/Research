import KlingerGeomBounds

noncomputable section
open Set
namespace PushyBethe

/-- Actual finite polynomial estimate, uniform in the vacancy parameter.
The expansion variable is δ = D p − 1. -/
theorem vacancy_critical_slope_bound {D : ℕ} (hD : 2≤D) (C : ℕ) :
    ∃ K : ℝ, 0≤K ∧ ∀ p∈Icc (0:ℝ) 1, 1<(D:ℝ)*p →
       |pushyEscapeMass D C p - 2*(C:ℝ)/((D:ℝ)-1)*((D:ℝ)*p-1)|
          ≤ K*((D:ℝ)*p-1)^2 := by
  let d : ℝ := D
  let c : ℝ := C
  let B : ℝ := (d-1)/2
  have hd : 2≤d := by dsimp [d]; exact_mod_cast hD
  have hd0 : 0<d := by linarith
  have hc : 0≤c := Nat.cast_nonneg C
  have hB : 0<B := by dsimp [B]; linarith
  refine ⟨c^2*d^2+c/B*(d^5+d^2), by positivity, ?_⟩
  intro p hp hsuper
  let u := leastVacancyRoot D p
  let x : ℝ := 1-u
  let e : ℝ := d*p-1
  let A : ℝ := vacancyMoment D u
  let A0 : ℝ := vacancyMoment D 1
  have hu : u∈Icc 0 1 := (vacancy_least_root_actual hD hp).1.1
  have hu' : u<1 := (vacancy_least_root_below_one_iff hD hp).mpr hsuper
  have hx : 0≤x := sub_nonneg.mpr hu.2
  have he : 0≤e := by dsimp [e,d]; linarith
  have hA : 1≤A := vacancy_moment_ge_one hD hu.1
  have hA0 : A0=d*B := by dsimp [A0,d,B]; rw [vacancy_moment_one]; ring
  have hp0 : 0≤p := hp.1
  have hpD : 1≤d*p := by dsimp [d]; linarith
  have hpInv : 1/d≤p := (div_le_iff₀ hd0).mpr (by rw [mul_comm]; exact hpD)
  have hprod : p*vacancyGeom D u=1 :=
    (vacancy_root_below_one_iff hu').mp (vacancy_least_root_actual hD hp).1.2
  have hdef := vacancy_geom_deficit D u
  have hdefp := congrArg (fun y : ℝ => p*y) hdef
  have hxe : p*x*A=e := by dsimp [x,A,e,d]; nlinarith only [hprod,hdefp]
  have hx_bound : x≤d*e := by
    have h1 : x≤d*p*x := by nlinarith only [mul_nonneg (sub_nonneg.mpr hpD) hx]
    have h2 : d*p*x≤d*e := by
      have hp_x : 0≤p*x := mul_nonneg hp0 hx
      have h3 : p*x≤p*x*A := by nlinarith only [mul_nonneg hp_x (sub_nonneg.mpr hA)]
      rw [hxe] at h3
      nlinarith only [mul_le_mul_of_nonneg_left h3 hd0.le]
    exact h1.trans h2
  have hAdef := vacancy_moment_deficit_bound D hu
  change 0≤A0-A ∧ A0-A≤d^3*x at hAdef
  have hA0bound : A0≤d^2 := vacancy_moment_bound D (by exact ⟨zero_le_one,le_rfl⟩)
  have hdelta : p-1/d=e/d := by dsimp [e]; field_simp
  have hBexpr : B=p*A0-(p-1/d)*A0 := by rw [hA0]; field_simp; ring
  have hterm1 : |p*(A0-A)|≤d^3*x := by
    rw [abs_of_nonneg (mul_nonneg hp0 hAdef.1)]
    calc
      _≤1*(A0-A) := mul_le_mul_of_nonneg_right hp.2 hAdef.1
      _≤_ := by simpa using hAdef.2
  have hterm2 : |(p-1/d)*A0|≤d*e := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hpInv) (by rw [hA0]; positivity))]
    calc
      _≤(p-1/d)*d^2 := mul_le_mul_of_nonneg_left hA0bound (sub_nonneg.mpr hpInv)
      _=d*e := by rw [hdelta]; field_simp
  have hdiff : |B-p*A|≤d^3*x+d*e := by
    have hh : B-p*A=p*(A0-A)-(p-1/d)*A0 := by rw [hBexpr]; ring
    rw [hh]
    exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  have hxerr : |x*B-e|≤(d^5+d^2)*e^2 := by
    have hh : x*B-e=x*(B-p*A) := by rw [←hxe]; ring
    rw [hh,abs_mul,abs_of_nonneg hx]
    calc
      _≤x*(d^3*x+d*e) := mul_le_mul_of_nonneg_left hdiff hx
      _≤(d*e)*(d^3*(d*e)+d*e) := by
        gcongr
      _=_ := by ring
  have herr : |x-e/B|≤(d^5+d^2)/B*e^2 := by
    have hh : x-e/B=(x*B-e)/B := by field_simp
    rw [hh,abs_div,abs_of_pos hB]
    apply (div_le_iff₀ hB).mpr
    calc
      _≤_ := hxerr
      _=_ := by field_simp
  have hEeq : pushyEscapeMass D C p=x*vacancyGeom C u := by
    unfold pushyEscapeMass
    exact (vacancy_geom_identity C u).symm
  have hEerr : |pushyEscapeMass D C p-c*x|≤c^2*x^2 := by
    rw [hEeq]
    have hh : x*vacancyGeom C u-c*x= - (x*(c-vacancyGeom C u)) := by ring
    rw [hh,abs_neg,abs_of_nonneg (mul_nonneg hx (vacancy_geom_deficit_bound C hu).1)]
    calc
      _≤x*(c^2*x) := mul_le_mul_of_nonneg_left (vacancy_geom_deficit_bound C hu).2 hx
      _=_ := by ring
  change |pushyEscapeMass D C p-2*c/(d-1)*e|≤_
  have htarget : 2*c/(d-1)*e=c/B*e := by dsimp [B]; field_simp
  rw [htarget]
  have htri := abs_sub_le (pushyEscapeMass D C p) (c*x) (c/B*e)
  apply htri.trans
  have hh : c*x-c/B*e=c*(x-e/B) := by ring
  rw [hh,abs_mul,abs_of_nonneg hc]
  calc
    _≤c^2*x^2+c*((d^5+d^2)/B*e^2) := add_le_add hEerr (mul_le_mul_of_nonneg_left herr hc)
    _≤c^2*(d*e)^2+c*((d^5+d^2)/B*e^2) := by gcongr
    _=_ := by ring

#print axioms vacancy_critical_slope_bound
end PushyBethe
