import FermionicCompactness.PureComplexEnergyClosure
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Literal pure constrained-search lower semicontinuity in the whole space

This is the pure ground-state lower direction only. The actual infimum is
over normalized complex antisymmetric states with the exact density and
genuine weak derivatives. The interaction is the true sum over physical
particle pairs. For a measurable nonnegative potential, no finiteness of
the infimum is assumed; the contradiction selects actual finite-cost
competitors in a strict sublevel. No upper bound or ensemble claim occurs.
-/
open MeasureTheory Set Filter Function
open scoped Topology ENNReal BigOperators
namespace FermionicCompactness
set_option maxHeartbeats 900000

variable {d n : ℕ}

structure ExactPureCompetitor
    (V : PhysicalConfig d n → ℝ) (a : PhysicalPoint d → ℝ)
    (ψ : PhysicalConfig d n → ℂ) (g : PhysicalAxis d n → PhysicalConfig d n → ℂ) : Prop where
  measurable_state : Measurable ψ
  square_integrable : Integrable (complexConfigurationProbability ψ) volume
  normalized : (∫ X, complexConfigurationProbability ψ X) = 1
  antisymmetric : complexSpinlessAntisymmetric ψ
  exact_density : actualComplexPhysicalDensity ψ =ᵐ[volume] fun x => (a x)^2
  interaction_integrable : Integrable (fun X => V X*Complex.normSq (ψ X)) volume
  weak_derivatives : ∀ p, Measurable (g p) ∧ Integrable (complexConfigurationProbability (g p)) volume ∧
    complexPhysicalWeakDerivative p ψ (g p)

noncomputable def exactPureConstrainedSearch
    (V : PhysicalConfig d n → ℝ) (a : PhysicalPoint d → ℝ) : ℝ≥0∞ :=
  sInf {e : ℝ≥0∞ | ∃ ψ g, ExactPureCompetitor V a ψ g ∧ e = ENNReal.ofReal (actualPureCost V ψ g)}

private theorem actualComplexKinetic_nonneg (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) :
    0 ≤ actualComplexKinetic q :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => Complex.normSq_nonneg _))

private theorem actual_potentialExpectation_nonneg
    (V : PhysicalConfig d n → ℝ) (hV : ∀ X, 0 ≤ V X) (ψ : PhysicalConfig d n → ℂ) :
    0 ≤ ∫ X, V X*Complex.normSq (ψ X) :=
  integral_nonneg (fun X => mul_nonneg (hV X) (Complex.normSq_nonneg _))

theorem pure_constraint_lower_bound_under_root_L2
    (V : PhysicalConfig d n → ℝ) (hVM : Measurable V) (hV : ∀ X, 0 ≤ V X)
    (a : ℕ → PhysicalPoint d → ℝ) (a₀ : PhysicalPoint d → ℝ)
    (ha : ∀ k, Measurable (a k)) (ha₀ : Measurable a₀)
    (haI : ∀ k, Integrable (fun x => (a k x)^2) volume)
    (haI₀ : Integrable (fun x => (a₀ x)^2) volume)
    (haMass : ∀ k, (∫ x, (a k x)^2) = ((n+1:ℕ):ℝ))
    (hRoot : Tendsto (fun k => ∫ x, (a k x-a₀ x)^2) atTop (𝓝 0)) :
    exactPureConstrainedSearch V a₀ ≤ liminf (fun k => exactPureConstrainedSearch V (a k)) atTop := by
  by_contra! hLT
  obtain ⟨c,hcL,hcR⟩ := exists_between hLT
  have hcFin : c ≠ ∞ := ne_top_of_lt hcR
  have hObs : ∃ᶠ k in atTop, exactPureConstrainedSearch V (a k) < c :=
    frequently_lt_of_liminf_lt (h := hcL)
  obtain ⟨φ,hφ,hφVal⟩ := extraction_of_frequently_atTop hObs
  have hCompet (k : ℕ) : ∃ ψ g, ExactPureCompetitor V (a (φ k)) ψ g ∧
      ENNReal.ofReal (actualPureCost V ψ g) < c := by
    obtain ⟨e,he,hEc⟩ := sInf_lt_iff.mp (hφVal k)
    obtain ⟨ψ,g,hg,rfl⟩ := he
    exact ⟨ψ,g,hg,hEc⟩
  choose u q hValid hLe using hCompet
  have hCost₀ (k : ℕ) : 0 ≤ actualPureCost V (u k) (q k) :=
    add_nonneg (actualComplexKinetic_nonneg _) (actual_potentialExpectation_nonneg V hV _)
  have hCostB (k : ℕ) : actualPureCost V (u k) (q k) ≤ c.toReal :=
    ((ENNReal.ofReal_lt_iff_lt_toReal (hCost₀ k) hcFin).mp (hLe k)).le
  have hCostMem (k : ℕ) : actualPureCost V (u k) (q k) ∈ Icc 0 c.toReal := ⟨hCost₀ k,hCostB k⟩
  obtain ⟨L,hLB,θ,hθ,hCostT⟩ := isCompact_Icc.tendsto_subseq hCostMem
  let η := φ ∘ θ
  have hη := hφ.comp hθ
  have hKBound (k : ℕ) : actualComplexKinetic (q (θ k)) ≤ c.toReal := by
    refine le_trans ?_ (hCostB (θ k))
    exact le_add_of_nonneg_right (actual_potentialExpectation_nonneg V hV _)
  obtain ⟨ψ,hψM,hψI,hψN,hψS,hψR,hψP,g,hg,hCost⟩ :=
    pure_complex_exact_density_energy_closed_at_finite_limit V hVM hV (u ∘ θ)
      (fun k => (hValid (θ k)).measurable_state)
      (fun k => (hValid (θ k)).square_integrable)
      (fun k => (hValid (θ k)).normalized)
      (fun k => (hValid (θ k)).antisymmetric)
      (fun k => (hValid (θ k)).interaction_integrable)
      (a ∘ η) a₀ (fun k => ha (η k)) ha₀ (fun k => haI (η k)) haI₀
      (fun k => (hValid (θ k)).exact_density)
      (hRoot.comp hη.tendsto_atTop) (q ∘ θ)
      (fun k p => (hValid (θ k)).weak_derivatives p)
      ((n+1:ℕ):ℝ) c.toReal ENNReal.toReal_nonneg
      (fun k => (haMass (η k)).le) hKBound L hCostT
  have hEligible : ExactPureCompetitor V a₀ ψ g := ⟨hψM,hψI,hψN,hψS,hψR,hψP,hg⟩
  have hOne : exactPureConstrainedSearch V a₀ ≤ ENNReal.ofReal (actualPureCost V ψ g) :=
    sInf_le ⟨ψ,g,hEligible,rfl⟩
  exact (not_lt_of_ge (hOne.trans ((ENNReal.ofReal_le_iff_le_toReal hcFin).mpr
    (hCost.trans hLB.2)))) hcR

noncomputable def physicalPairInteraction (w : PhysicalPoint d → ℝ) (X : PhysicalConfig d n) : ℝ :=
  ∑ j : Fin (n+1), ∑ k : Fin (n+1), if j < k then w (X j-X k) else 0

theorem physicalPairInteraction_measurable
    (w : PhysicalPoint d → ℝ) (hw : Measurable w) :
    Measurable (physicalPairInteraction (n := n) w) := by
  unfold physicalPairInteraction
  refine Finset.measurable_fun_sum _ (fun j _ => Finset.measurable_fun_sum _ (fun k _ => ?_))
  by_cases he : j < k
  · simpa only [if_pos he] using hw.comp ((measurable_pi_apply j).sub (measurable_pi_apply k))
  · simp only [if_neg he, measurable_const]

theorem physicalPairInteraction_nonneg (w : PhysicalPoint d → ℝ) (hw₀ : ∀ x, 0 ≤ w x)
    (X : PhysicalConfig d n) : 0 ≤ physicalPairInteraction w X :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    by
      by_cases hij : j < k
      · simpa only [if_pos hij] using hw₀ (X j-X k)
      · simp only [if_neg hij,le_refl]

/-- Literal entire-space pure spinless constrained-search liminf for the
physical pair potential. The original nonnegative interaction class is
included on taking measurable, finite representatives. This lower
direction needs only the root L² convergence implied by strong H¹. -/
theorem literal_pure_LevyLieb_whole_space_liminf
    (w : PhysicalPoint d → ℝ) (hwM : Measurable w) (hw : ∀ x, 0 ≤ w x)
    (a : ℕ → PhysicalPoint d → ℝ) (a₀ : PhysicalPoint d → ℝ)
    (ha : ∀ k, Measurable (a k)) (ha₀ : Measurable a₀)
    (haI : ∀ k, Integrable (fun x => (a k x)^2) volume)
    (haI₀ : Integrable (fun x => (a₀ x)^2) volume)
    (haMass : ∀ k, (∫ x, (a k x)^2) = ((n+1:ℕ):ℝ))
    (hRoot : Tendsto (fun k => ∫ x, (a k x-a₀ x)^2) atTop (𝓝 0)) :
    exactPureConstrainedSearch (physicalPairInteraction (n := n) w) a₀ ≤
      liminf (fun k => exactPureConstrainedSearch (physicalPairInteraction (n := n) w) (a k)) atTop :=
  pure_constraint_lower_bound_under_root_L2
    (physicalPairInteraction (n := n) w) (physicalPairInteraction_measurable (n := n) w hwM)
    (physicalPairInteraction_nonneg (n := n) w hw) a a₀ ha ha₀ haI haI₀ haMass hRoot

end FermionicCompactness
