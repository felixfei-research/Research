import NonMongeGeometry

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NonMongeCoulomb

def NormalTubeData.D {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom) :=
  (2+T.A)*T.B

def NormalTubeData.P {u f : X→ℝ} {dom : Config→Prop} (T : NormalTubeData u f dom) :=
  T.D/(T.c/4)+T.E/T.v₀

lemma tubular_observable_error {u f : X→ℝ} {dom : Config→Prop}
    (T : NormalTubeData u f dom) (q : Config) (hq : dom q)
    (hc : coulomb q≠⊤) (hV : 0≤slack u q)
    (h : ℝ) (hp : 0<h) (hs : h≤1) :
    dual f q ≤ T.divW q/2 + T.D*h + (T.P/h)*slack u q := by
  have hc4 : 0<T.c/4 := div_pos T.cpos (by norm_num)
  have hD : 0≤T.D := mul_nonneg (by linarith [T.Apos]) T.Bpos
  have hV₀ := mul_nonneg (div_nonneg T.Epos T.vpos.le) hV
  have hV₁ := mul_nonneg (div_nonneg hD hc4.le) hV
  have hE : 0≤T.P := add_nonneg (div_nonneg hD hc4.le) (div_nonneg T.Epos T.vpos.le)
  by_cases hi : q∈T.inner
  · have h1 := actual_inner_divergence_deficit T q hi
    change dual f q-T.divW q/2≤T.D*T.radius q at h1
    have h2 := mul_le_mul_of_nonneg_left (true_slack_distance hc4 (T.inner_floor q hi hq hc) hp) hD
    have h3 : T.D*(slack u q/((T.c/4)*h)) ≤ (T.P/h)*slack u q := by
      have he : 0 ≤ T.E/T.v₀/h*slack u q :=
        mul_nonneg (div_nonneg (div_nonneg T.Epos T.vpos.le) hp.le) hV
      unfold NormalTubeData.P
      rw [add_div,add_mul]
      have heq : T.D*(slack u q/((T.c/4)*h)) = T.D/(T.c/4)/h*slack u q := by field_simp
      linarith only [he,heq]
    linarith only [h1,h2,h3]
  · have hh := T.exteriorObservable q hi
    have h1 : dual f q - T.divW q/2 ≤ T.E := by
      linarith [le_abs_self (dual f q),neg_abs_le (T.divW q)]
    have h2 : T.E ≤ (T.E/T.v₀)*slack u q := by
      have hh1 := mul_le_mul_of_nonneg_left (T.outsideFloor q hi hq hc) T.Epos
      have hh2 : T.E*T.v₀ ≤ T.E*slack u q :=
        mul_le_mul_of_nonneg_left (T.outsideFloor q hi hq hc) T.Epos
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ T.vpos).mpr hh2
    have h3 : T.E/T.v₀ ≤ T.P/h := by
      apply (le_div_iff₀ hp).mpr
      have hm := mul_le_mul_of_nonneg_left hs (div_nonneg T.Epos T.vpos.le)
      unfold NormalTubeData.P
      linarith [div_nonneg hD hc4.le]
    have h4 := mul_le_mul_of_nonneg_right h3 hV
    linarith [mul_nonneg hD hp.le]

lemma universal_lower_rearrange {h D P Z V E : ℝ} (hh : 0<h) (hD : 0≤D) (hP : 0≤P)
    (hVE : V≤E) (hineq : h^2*Z ≤ E+D*h^3+P*h*V) :
    h^2*Z-(D+P*|Z|)*h^3 ≤ E := by
  by_cases hE : h^2*Z ≤ E
  · exact (sub_le_self _ (mul_nonneg (add_nonneg hD (mul_nonneg hP (abs_nonneg _))) (pow_nonneg hh.le 3))).trans hE
  · have hb : V ≤ h^2*|Z| := hVE.trans
      ((le_of_not_ge hE).trans (mul_le_mul_of_nonneg_left (le_abs_self Z) (sq_nonneg _)))
    have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg hP hh.le)
    nlinarith only [hineq,hb']

end NonMongeCoulomb
