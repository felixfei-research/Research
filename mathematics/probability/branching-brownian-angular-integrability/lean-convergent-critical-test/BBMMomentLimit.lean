import BBMMomentSpine
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace BBMConvergent

noncomputable def exponentWeight (g : ℝ→ℝ) (q s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s^(-(3/2:ℝ))*Real.exp (q*g s))

lemma gapWeight_uniform {q₀ q p z : ℝ} (hq₀ : 0<q₀) (hq : q₀≤q) (hp : p≤2) (hz : 0≤z) :
    gapWeight q p z≤2+4/q₀^2 := by
  refine (gapWeight_dominated hq hp hz).trans ?_
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h1 : 1≤Real.exp (q₀*z) := Real.one_le_exp (mul_nonneg hq₀.le hz)
  have h2 := Real.pow_div_factorial_le_exp (q₀*z) (show 0≤q₀*z by positivity) 2
  norm_num at h2
  have h3 : z^2≤2/q₀^2*Real.exp (q₀*z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hq₀)]
    nlinarith only [h2]
  calc
    (1+z)^2 ≤ 2+2*z^2 := by nlinarith only [sq_nonneg (z-1)]
    _ ≤ 2*Real.exp (q₀*z)+2*(2/q₀^2*Real.exp (q₀*z)) := by linarith only [h1,h3]
    _ = _ := by ring

theorem weighted_short_endpoint {g : ℝ→ℝ} {m : Measure ℝ} {s G q₀ q p : ℝ}
    (hG : 0≤G) (hg : g s≤G) (hq₀ : 0<q₀) (hq : q₀≤q) (hq2 : q≤1) (hp : p≤2)
    (hm : m univ≤1) (hs : ∀ᵐ z ∂m,0≤z) :
    ∫⁻ z, spineWeight g q p s z ∂m ≤ ENNReal.ofReal (Real.exp G*(2+4/q₀^2)) := by
  let c := ENNReal.ofReal (Real.exp G*(2+4/q₀^2))
  calc
    _ ≤ ∫⁻ _ : ℝ,c ∂m := by
      apply lintegral_mono_ae
      filter_upwards [hs] with z hz
      unfold spineWeight
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (q*g s)≤Real.exp G := by
        apply Real.exp_le_exp.2
        exact (mul_le_mul_of_nonneg_left hg (hq₀.le.trans hq)).trans
          (mul_le_of_le_one_left hG hq2)
      exact mul_le_mul he (gapWeight_uniform hq₀ hq hp hz)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
    _ = c*m univ := lintegral_const _
    _ ≤ _ := (mul_le_mul_left' hm c).trans_eq (mul_one c)

lemma weighted_long_uniform {g : ℝ→ℝ} {m : Measure ℝ} {s C q₀ q p : ℝ}
    (hC : 0≤C) (hs : 0<s) (hq : q₀≤q) (hp : p≤2)
    (hd : m≤positiveGapMeasure.withDensity (fun z => ENNReal.ofReal (C*z*s^(-(3/2:ℝ))))) :
    ∫⁻ z,spineWeight g q p s z ∂m ≤ (ENNReal.ofReal C*zMoment q₀)*exponentWeight g q s := by
  convert weighted_long_endpoint hC hs hq hp hd using 1
  unfold exponentWeight
  rw [mul_right_comm,← ENNReal.ofReal_mul hC]
  congr 2
  ring


theorem passing_killed_moment_to_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ→Ω→ℝ} {Y : Ω→ℝ} {p : ℝ} {B : ℝ≥0∞} (hp : 0≤p)
    (hX : ∀ n,Measurable (X n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n=>X n ω) atTop (𝓝 (Y ω)))
    (hB : ∀ n,(∫⁻ ω,ENNReal.ofReal (X n ω^p) ∂P)≤B) :
    (∫⁻ ω,ENNReal.ofReal (Y ω^p) ∂P)≤B := by
  calc
    _ = ∫⁻ ω, Filter.liminf (fun n=>ENNReal.ofReal (X n ω^p)) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      exact ((ENNReal.tendsto_ofReal
        ((Real.continuousAt_rpow_const (Y ω) p (Or.inr hp)).tendsto.comp hω)).liminf_eq).symm
    _ ≤ Filter.liminf (fun n=>∫⁻ ω,ENNReal.ofReal (X n ω^p) ∂P) atTop :=
      lintegral_liminf_le (fun n => (ENNReal.measurable_ofReal.comp ((hX n).pow_const _)))
    _ ≤ B := liminf_le_of_frequently_le (Eventually.of_forall hB).frequently


noncomputable def endpointMoment (spine : ℝ→Measure ℝ) (g : ℝ→ℝ) (p s : ℝ) :=
  ∫⁻ z,spineWeight g (p-1) p s z ∂spine s

theorem actual_killed_moment_at_infinity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {tree : ℕ→Ω→KilledTree} {g : ℝ→ℝ} {H : ℝ→ℝ→ℝ} {spine : ℝ→Measure ℝ}
    (D : ∀ n, FiniteSpineHorizon P (tree n) (n:ℝ) g H spine)
    {Y : Ω→ℝ} {p C : ℝ} {B₀ B₁ B₂ : ℝ≥0∞}
    (hp : 1≤p) (hp2 : p≤2) (hC : 1≤C) (hH : ∀ s z, 0≤z → 0≤H s z ∧ H s z≤C*(1+z))
    (hmeas : ∀ n, Measurable (fun ω => (tree n ω).mass))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n=>(tree n ω).mass) atTop (𝓝 (Y ω)))
    (hshort : ∀ s∈Ioc 0 (1:ℝ),endpointMoment spine g p s≤B₁)
    (hlong : ∀ s∈Ioi (1:ℝ),endpointMoment spine g p s≤B₂*exponentWeight g (p-1) s)
    (hB₂ : B₂≠⊤)
    (hterminal : ∀ n : ℕ,endpointMoment spine g p (n:ℝ)≤B₀) :
    (∫⁻ ω,ENNReal.ofReal ((Y ω)^p) ∂P)≤
      ENNReal.ofReal (C^2)*B₀+
      8*ENNReal.ofReal (C^2)*(B₁+B₂*(∫⁻ s in Ioi 1,exponentWeight g (p-1) s)) := by
  apply passing_killed_moment_to_limit (by linarith) hmeas hlim
  intro n
  have HS : Ioc (0:ℝ) (n:ℝ)⊆Ioc 0 1∪Ioi 1 := by
    intro s hs
    by_cases h : s≤1
    · exact Or.inl ⟨hs.1,h⟩
    · exact Or.inr (lt_of_not_ge h)
  have hdis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]
    exact fun s hs ht => (not_lt_of_ge hs.2) ht
  have hs : (∫⁻ s in Ioc 0 (n:ℝ), endpointMoment spine g p s) ≤
      B₁+B₂*(∫⁻ s in Ioi 1,exponentWeight g (p-1) s) := by
    refine (lintegral_mono' (Measure.restrict_mono HS le_rfl) le_rfl).trans ?_
    rw [lintegral_union measurableSet_Ioi hdis]
    apply add_le_add
    · calc
        _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1,B₁ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
          exact hshort s hs
        _ = _ := by norm_num [lintegral_const,Real.volume_Ioc]
    · rw [← lintegral_const_mul' _ _ hB₂]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
      exact hlong s hs
  exact (actual_finite_killed_moment (D n) hp hp2 hC hH).trans
    (add_le_add (mul_le_mul_left' (hterminal n) _) (mul_le_mul_left' hs _))

end BBMConvergent
