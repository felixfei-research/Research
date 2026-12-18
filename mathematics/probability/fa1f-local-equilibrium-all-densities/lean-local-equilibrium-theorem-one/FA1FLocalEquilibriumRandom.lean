import FA1FActualLocalEquilibrium
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FA1FLine

/-- Genuine Bernoulli-complement event in the initial law: the integer
ball of real radius R contains no vacancy. -/
def initialVacancyTail (μ : Measure Layout) (j : ℤ) (R : ℝ) : ℝ :=
  ∫ x, healthyObs (ballSites j ⌊R⌋₊) x ∂μ

lemma actual_initial_tail_is_probability (μ : Measure Layout) [IsProbabilityMeasure μ]
    (j : ℤ) (R : ℝ) :
    initialVacancyTail μ j R = (μ {x | ballHealthy j ⌊R⌋₊ x}).toReal := by
  classical
  let E : Set Layout := {x | ballHealthy j ⌊R⌋₊ x}
  have W : E=(healthyObs (ballSites j ⌊R⌋₊) : Layout→ℝ) ⁻¹' {1} := by
    ext x
    rw [Set.mem_preimage,Set.mem_singleton_iff,healthyObs_exact]
    by_cases h : ballHealthy j ⌊R⌋₊ x <;> simp [E,h]
  have hE : MeasurableSet E := by
    rw [W]
    exact (healthyObs (ballSites j ⌊R⌋₊)).continuous.measurable (measurableSet_singleton _)
  have V : (healthyObs (ballSites j ⌊R⌋₊) : Layout→ℝ)=E.indicator (fun _=>1) := by
    funext x
    rw [healthyObs_exact,Set.indicator]
    rfl
  rw [initialVacancyTail,V,integral_indicator hE]
  simp [E,Measure.real]

def actualLineLawCylinder (μ : Measure Layout) (q t : ℝ) (f : LayoutObs) : ℝ :=
  ∫ x, lineLimit q t f x ∂μ

theorem actual_FA1f_initial_law_error {q : ℝ} (hq : 0<q) (hQ : q<1)
    (gap : NamedFlatBlockGap q) (compare : NamedFiniteEntropyVariance)
    (tensor : NamedFiniteTensorization) (spec : NamedFiniteSpectralGross)
    (K : Finset ℤ) (j : ℤ) :
    ∃ B c C T : ℝ, 0<B ∧ 0<c ∧ 0<C ∧ 0<T ∧
      ∀ t≥T, ∀ (f : LayoutObs), DependsOn f K → ∀ (μ : Measure Layout) [IsProbabilityMeasure μ],
      |actualLineLawCylinder μ q t f-finiteBernCylinderMean q K f|≤
        C*‖f‖*Real.exp (-c*t)+2*‖f‖*initialVacancyTail μ j (t/B) := by
  obtain ⟨B,c,C,T,hB,hc,hC,hT,H⟩ :=
    actual_FA1f_local_equilibrium_all_densities hq hQ gap compare tensor spec K j
  refine ⟨B,c,C,T,hB,hc,hC,hT,?_⟩
  intro t ht f hF μ hμ
  let r := ⌊t/B⌋₊
  let F : LayoutObs := lineLimit q t f
  let g := finiteBernCylinderMean q K f
  let C' := C*‖f‖*Real.exp (-c*t)
  have ht0 := hT.le.trans ht
  have hr : (r:ℝ)≤t/B := Nat.floor_le (by positivity)
  have PW (x : Layout) : |F x-g|≤C'+2*‖f‖*healthyObs (ballSites j r) x := by
    rw [healthyObs_exact]
    split
    · have h₁ := lineLimit_abs_actual hq.le hQ.le ht0 f x
      have h₂ := finiteBernCylinderMean_abs hq.le hQ.le K f
      have h₃ := abs_sub (F x) g
      have h₄ : 0≤C' := by dsimp [C']; positivity
      change |F x|≤‖f‖ at h₁
      change |g|≤‖f‖ at h₂
      linarith only [h₁,h₂,h₃,h₄]
    · rename_i Hb
      unfold ballHealthy at Hb
      push_neg at Hb
      obtain ⟨u,hu,hx⟩ := Hb
      have hf : ((Int.natAbs (u-j)):ℝ)≤r := by exact_mod_cast hu
      have A := H t ht f hF x ⟨u,Bool.eq_true_of_not_eq_false hx,
        by simpa [←Int.cast_sub,Int.natCast_natAbs] using hf.trans hr⟩
      simpa [F,g,C'] using A
  have I := F.integrable μ
  have J := ((healthyObs (ballSites j r)).integrable μ).const_mul (2*‖f‖)
  have U := integral_mono ((I.sub (integrable_const g)).abs) ((integrable_const C').add J) PW
  change (∫ x,|F x-g| ∂μ)≤(∫ x,C'+2*‖f‖*healthyObs (ballSites j r) x ∂μ) at U
  rw [integral_add (integrable_const C') J,integral_const,integral_const_mul] at U
  change |(∫ x,F x ∂μ)-g|≤_
  rw [←show (∫ _ : Layout,g ∂μ)=g by simp,←integral_sub I (integrable_const g)]
  rw [←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm (μ:=μ) _).trans (by simpa [initialVacancyTail,Real.norm_eq_abs,C',r] using U)

theorem actual_initial_vacancy_tail_tendsto_zero (μ : Measure Layout) [IsProbabilityMeasure μ]
    (j : ℤ) (B : ℝ) (hB : 0<B) (H : ∀ᵐ x ∂μ,∃ u : ℤ, x u=true) :
    Tendsto (fun t : ℝ=>initialVacancyTail μ j (t/B)) atTop (𝓝 0) := by
  have Hlim : ∀ᵐ x ∂μ,Tendsto (fun t : ℝ=>healthyObs (ballSites j ⌊t/B⌋₊) x)
      atTop (𝓝 0) := by
    filter_upwards [H] with x hx
    obtain ⟨u,hu⟩ := hx
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (B*((Int.natAbs (u-j)):ℝ))] with t ht
    have G : Int.natAbs (u-j)≤⌊t/B⌋₊ := Nat.le_floor ((le_div_iff₀ hB).mpr (by linarith only [ht]))
    rw [healthyObs_exact,if_neg (fun E=>by
      have f := E u G
      rw [hu] at f
      contradiction)]
  have D := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=(atTop : Filter ℝ))
    (F:=fun t : ℝ=>⇑(healthyObs (ballSites j ⌊t/B⌋₊))) (f:=fun _ : Layout=>0)
    (fun _=>1) (Eventually.of_forall (fun t=>(healthyObs (ballSites j ⌊t/B⌋₊)).integrable μ |>.aestronglyMeasurable))
    (Eventually.of_forall (fun t=>Eventually.of_forall (fun x=>by
      change ‖healthyObs (ballSites j ⌊t/B⌋₊) x‖≤1
      rw [healthyObs_exact]; split <;> norm_num))) (integrable_const 1) Hlim
  simpa [initialVacancyTail] using D

theorem actual_FA1f_initial_law_local_convergence {q : ℝ} (hq : 0<q) (hQ : q<1)
    (gap : NamedFlatBlockGap q) (compare : NamedFiniteEntropyVariance)
    (tensor : NamedFiniteTensorization) (spec : NamedFiniteSpectralGross)
    (K : Finset ℤ) (j : ℤ) (f : LayoutObs) (hF : DependsOn f K)
    (μ : Measure Layout) [IsProbabilityMeasure μ] (H : ∀ᵐ x ∂μ,∃ u : ℤ, x u=true) :
    Tendsto (fun t : ℝ=>actualLineLawCylinder μ q t f) atTop (𝓝 (finiteBernCylinderMean q K f)) := by
  obtain ⟨B,c,C,T,hB,hc,hC,hT,E⟩ := actual_FA1f_initial_law_error hq hQ gap compare tensor spec K j
  have H₁ : Tendsto (fun t : ℝ=>Real.exp (-c*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have H₂ := actual_initial_vacancy_tail_tendsto_zero μ j B hB H
  have W := (H₁.const_mul (C*‖f‖)).add (H₂.const_mul (2*‖f‖))
  rw [mul_zero,mul_zero,zero_add] at W
  let g := finiteBernCylinderMean q K f
  have S : Tendsto (fun t : ℝ=>actualLineLawCylinder μ q t f-g) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ W
    filter_upwards [eventually_ge_atTop T] with t ht
    simpa only [Real.norm_eq_abs] using E t ht f hF μ
  simpa [g] using S.add (tendsto_const_nhds (x:=g))

theorem actual_FA1f_initial_law_exponential {q : ℝ} (hq : 0<q) (hQ : q<1)
    (gap : NamedFlatBlockGap q) (compare : NamedFiniteEntropyVariance)
    (tensor : NamedFiniteTensorization) (spec : NamedFiniteSpectralGross)
    (K : Finset ℤ) (j : ℤ) (μ : Measure Layout) [IsProbabilityMeasure μ]
    {a A : ℝ} (ha : 0<a) (hA : 0<A)
    (H : ∀ R≥0,initialVacancyTail μ j R≤A*Real.exp (-a*R)) :
    ∃ c C T : ℝ, 0<c ∧ 0<C ∧ 0<T ∧ ∀ t≥T, ∀ (f : LayoutObs),DependsOn f K →
      |actualLineLawCylinder μ q t f-finiteBernCylinderMean q K f|≤C*‖f‖*Real.exp (-c*t) := by
  obtain ⟨B,c,C,T,hB,hc,hC,hT,E⟩ := actual_FA1f_initial_law_error hq hQ gap compare tensor spec K j
  let d := min c (a/B)
  refine ⟨d,C+2*A,T,lt_min hc (div_pos ha hB),by positivity,hT,?_⟩
  intro t ht f hF
  have ht0 := hT.le.trans ht
  have W := E t ht f hF μ
  have V := H (t/B) (by positivity)
  have D₁ : Real.exp (-c*t)≤Real.exp (-d*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht0)
  have D₂ : Real.exp (-a*(t/B))≤Real.exp (-d*t) := by
    have N := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c (a/B))) ht0
    exact Real.exp_le_exp.mpr ((show -a*(t/B)=-(a/B)*t by ring).le.trans N)
  refine W.trans ((add_le_add (mul_le_mul_of_nonneg_left D₁ (by positivity))
    (mul_le_mul_of_nonneg_left (V.trans (mul_le_mul_of_nonneg_left D₂ hA.le)) (by positivity))).trans_eq ?_)
  ring

#print axioms actual_initial_tail_is_probability
#print axioms actual_FA1f_initial_law_error
#print axioms actual_FA1f_initial_law_local_convergence
#print axioms actual_FA1f_initial_law_exponential
end FA1FLine
