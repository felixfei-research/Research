import OverhauserGain

noncomputable section
open Filter
open scoped Topology
namespace OverhauserActual

def logistic (z : ℝ) := (1+Real.exp z)⁻¹

lemma logistic_nonnegative (z : ℝ) : 0≤logistic z := by unfold logistic; positivity
lemma logistic_atMostOne (z : ℝ) : logistic z≤1 := by
  unfold logistic
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos z])

lemma logistic_upper_tail {z m : ℝ} (h : m≤z) : logistic z≤Real.exp (-m) := by
  unfold logistic
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_le_exp.mpr h])

lemma logistic_lower_tail {z m : ℝ} (h : z≤ -m) : 1-Real.exp (-m)≤logistic z := by
  unfold logistic
  have hE : 0<Real.exp z := Real.exp_pos z
  have hl : 1-Real.exp z ≤ (1+Real.exp z)⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ (show 0<1+Real.exp z by positivity)]
    nlinarith [sq_nonneg (Real.exp z)]
  exact (sub_le_sub_left (Real.exp_le_exp.mpr h) 1).trans hl

theorem fermi_contrast_from_opposite_gaps {z₁ z₂ m : ℝ}
    (hg : (z₁≤-m ∧ m≤z₂) ∨ (z₂≤-m ∧ m≤z₁)) :
    1-2*Real.exp (-m)≤|logistic z₁-logistic z₂| ∧ |logistic z₁-logistic z₂|≤1 := by
  constructor
  · rcases hg with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
    · have hl:=logistic_lower_tail h₁
      have hu:=logistic_upper_tail h₂
      linarith [le_abs_self (logistic z₁-logistic z₂)]
    · have hl:=logistic_lower_tail h₂
      have hu:=logistic_upper_tail h₁
      linarith [neg_abs_le (logistic z₁-logistic z₂)]
  · have h1:=logistic_nonnegative z₁
    have h2:=logistic_nonnegative z₂
    have h3:=logistic_atMostOne z₁
    have h4:=logistic_atMostOne z₂
    rw [abs_le]
    constructor <;> linarith

lemma PhysicalTangentReadout.occupation_from_opposite_gaps {U ε τ hom full : ℝ} {u : ℝ→ℝ}
    (P : PhysicalTangentReadout U u ε τ hom full) (s : Bool) (x m : ℝ)
    (hg : ((P.energy₁ s x-P.chemical)/τ≤-m ∧ m≤(P.energy₂ s x-P.chemical)/τ) ∨
      ((P.energy₂ s x-P.chemical)/τ≤-m ∧ m≤(P.energy₁ s x-P.chemical)/τ)) :
    1-2*Real.exp (-m)≤P.occ s x ∧ P.occ s x≤1 := by
  rw [P.occDefinition]
  exact fermi_contrast_from_opposite_gaps hg

end OverhauserActual

namespace OverhauserActual
open MeasureTheory Set

/-- The physical Fock input is now expressed as opposite dispersion gaps
in units of temperature and a uniform rescaled slope estimate, rather
than a supplied occupation contrast or a supplied critical constant. -/
theorem superthreshold_strict_gain_from_physical_dispersion
    (Λ : ℝ) (hΛ : Real.pi^(3/2:ℝ)<Λ) (hom full : ℝ→ℝ→ℝ)
    (physical : ∀ U n, 0<U → 2*U<Λ →
      ∃ m e : ℝ→ℝ, Tendsto m (𝓝[>] 0) atTop ∧ Tendsto e (𝓝[>] 0) (𝓝 0) ∧
       (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ τ, 0<τ → τ≤Real.exp (-Λ/ε) →
         ∃ P : PhysicalTangentReadout U (cut U n) ε τ (hom (ε^2) τ) (full (ε^2) τ),
           (∀ s, ∀ᵐ x ∂Jmeasure U, cut U n x≠0 →
              ((P.energy₁ s x-P.chemical)/τ≤-m ε ∧ m ε≤(P.energy₂ s x-P.chemical)/τ) ∨
              ((P.energy₂ s x-P.chemical)/τ≤-m ε ∧ m ε≤(P.energy₁ s x-P.chemical)/τ)) ∧
           (∀ s, ∀ᵐ x ∂Jmeasure U, cut U n x≠0 →
             |P.energy₂ s x-P.energy₁ s x| ≤ (1+e ε)*(2*|tangentSeparation U x ε s|)))) :
    ∃ g₀>0, ∀ g τ, 0<g → g<g₀ → 0<τ → τ≤Real.exp (-Λ/Real.sqrt g) →
      full g τ<hom g τ := by
  rw [←threshold_normalization] at hΛ
  apply actual_superthreshold_tangent_gain Λ hΛ hom full
  intro U n hU hUΛ
  obtain ⟨m,e,hm,he,hP⟩ := physical U n hU hUΛ
  let η := fun ε => 2*Real.exp (-m ε)+max (e ε) 0
  have hη : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    simpa [η] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).const_mul (2:ℝ)).add
      (he.max (tendsto_const_nhds (x:=(0:ℝ))))
  refine ⟨η,hη,Filter.Eventually.of_forall (fun ε => add_nonneg (by positivity) (le_max_right _ _)),?_⟩
  filter_upwards [hP,self_mem_nhdsWithin] with ε hPε hε
  intro τ hτ hτΛ
  obtain ⟨P,hE,hSl⟩ := hPε τ hτ hτΛ
  refine ⟨P,?_,?_⟩
  · intro s
    filter_upwards [hE s] with x hx
    intro hn
    have h := P.occupation_from_opposite_gaps s x (m ε) (hx hn)
    exact ⟨(show 1-η ε≤1-2*Real.exp (-m ε) by dsimp [η]; linarith [le_max_right (e ε) (0:ℝ)]).trans h.1,h.2⟩
  · intro s
    filter_upwards [hSl s] with x hx
    intro hn
    rw [P.slopeDefinition]
    have hp : 0 < |tangentSeparation U x ε s| := by
      cases s <;> simp [tangentSeparation,Real.exp_pos]
    have hnow := (div_le_iff₀ (show 0<2*|tangentSeparation U x ε s| by positivity)).mpr (hx hn)
    exact hnow.trans (by dsimp [η]; linarith [le_max_left (e ε) (0:ℝ),Real.exp_pos (-m ε)])

end OverhauserActual
