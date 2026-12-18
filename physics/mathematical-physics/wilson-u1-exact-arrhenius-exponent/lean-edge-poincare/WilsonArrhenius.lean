import WilsonParityLower

noncomputable section
namespace WilsonUpper
open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

def optimalEdgePoincare (n : ℕ) (β : ℝ) : ℝ :=
  sInf {C : ℝ | 0≤C ∧ EdgePoincareBound n β C}

theorem edgePoincare_upper (n : ℕ) (hn : 0<n) (β : ℝ) (hβ : 0 ≤ β) :
    EdgePoincareBound n β (3*Real.pi^2*(area n : ℝ)^2*Real.exp (2*β)) := by
  intro f G hf hg hs hG hGe
  obtain ⟨G',_,hG'e,H⟩ := actual_Wilson_edge_poincare_area n hn β hβ f hf hg (hs.of_le (by norm_num))
  have E : G' = G := by
    funext a
    obtain ⟨x,rfl⟩ := circleEdges_surjective n a
    rw [hG'e,hGe]
  simpa only [E] using H

theorem optimalEdgePoincare_upper (n : ℕ) (hn : 0<n) (β : ℝ) (hβ : 0 ≤ β) :
    optimalEdgePoincare n β ≤ 3*Real.pi^2*(area n : ℝ)^2*Real.exp (2*β) :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity,edgePoincare_upper n hn β hβ⟩

theorem wilson_arrhenius (n : ℝ → ℕ) (A : ℝ) (hA : 0<A)
    (hscale : Tendsto (fun β : ℝ => (area (n β):ℝ)/β) atTop (𝓝 A)) :
    Tendsto (fun β : ℝ => Real.log (optimalEdgePoincare (n β) β)/β) atTop (𝓝 2) := by
  let a₀ := A/2
  let a₁ := 2*A
  have ha₀ : 0<a₀ := by positivity
  have ha₁ : 0<a₁ := by positivity
  have S : ∀ᶠ β : ℝ in atTop, a₀*β ≤ (area (n β):ℝ) ∧ (area (n β):ℝ) ≤ a₁*β := by
    have L := hscale.eventually_const_le (show a₀<A by dsimp [a₀]; linarith)
    have U := hscale.eventually_le_const (show A<a₁ by dsimp [a₁]; linarith)
    filter_upwards [L,U,eventually_ge_atTop (1:ℝ)] with β hl hu hβ
    have H : 0<β := by linarith
    exact ⟨(le_div_iff₀ H).mp hl,(div_le_iff₀ H).mp hu⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0<ε/2 := by positivity
  have HL := wilson_edges_eventual_lower n a₀ a₁ ha₀ ha₁ S (ε/2) he
  have HU := eventually_pow_exp_small 2 (ε/2) he _ (show 0<(3*Real.pi^2*a₁^2)⁻¹ by positivity)
  filter_upwards [S, HL, HU, eventually_ge_atTop (max 1 (2/a₀))] with β hs hl hu hβ
  have hβ₁ : 1≤β := (le_max_left _ _).trans hβ
  have hβP : 0<β := by linarith
  have hn : 0<n β := by
    have H := (div_le_iff₀ ha₀).mp ((le_max_right _ _).trans hβ)
    by_contra! J
    have E : n β = 0 := by omega
    rw [E] at hs
    norm_num [area] at hs
    linarith [hs.1]
  let opt := optimalEdgePoincare (n β) β
  let upper := 3*Real.pi^2*(area (n β):ℝ)^2*Real.exp (2*β)
  have hLo : Real.exp ((2-ε/2)*β) ≤ opt := by
    apply le_csInf ⟨upper,by exact ⟨by dsimp [upper]; positivity,edgePoincare_upper (n β) hn β hβP.le⟩⟩
    exact fun C h => hl C h.1 h.2
  have hOpt : 0<opt := (Real.exp_pos _).trans_le hLo
  have hUp₁ : opt ≤ upper := optimalEdgePoincare_upper (n β) hn β hβP.le
  have hUp₂ : upper ≤ Real.exp ((2+ε/2)*β) := by
    have hu' : β^2*Real.exp (-(ε/2)*β) ≤ 1/(3*Real.pi^2*a₁^2) := by
      simpa only [one_div] using hu
    have H := (le_div_iff₀ (show 0<3*Real.pi^2*a₁^2 by positivity)).mp hu'
    have J := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(area (n β):ℝ)) hs.2 2)
      (show 0≤3*Real.pi^2 by positivity)
    have F : 3*Real.pi^2*((area (n β):ℝ)^2)*Real.exp (-(ε/2)*β) ≤ 1 := by
      have N := mul_le_mul_of_nonneg_right J (Real.exp_pos (-(ε/2)*β)).le
      apply N.trans
      convert H using 1
      ring
    have F' := mul_le_mul_of_nonneg_right F (Real.exp_pos ((2+ε/2)*β)).le
    rw [one_mul,mul_assoc,← Real.exp_add] at F'
    simpa [upper,show -(ε/2*β)+(2+ε/2)*β = 2*β by ring] using F'
  have V₁ := Real.log_le_log (Real.exp_pos _) hLo
  have V₂ := Real.log_le_log hOpt (hUp₁.trans hUp₂)
  rw [Real.log_exp] at V₁ V₂
  have Q₁ := (le_div_iff₀ hβP).mpr V₁
  have Q₂ := (div_le_iff₀ hβP).mpr V₂
  change dist (Real.log opt/β) 2 < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms wilson_arrhenius
end WilsonUpper
end
