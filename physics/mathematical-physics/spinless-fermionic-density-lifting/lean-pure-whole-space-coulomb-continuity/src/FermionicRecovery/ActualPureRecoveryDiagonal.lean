import FermionicRecovery.StrongRecoveryFromActualDeficit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact whole-sequence choice from true normalized pure fibers

The recovery objects are chosen for the original density sequence.
A vanishing tolerance chooses from each literal nonempty competitor
set, so no preliminary a.e. subsequence becomes the final output.
-/
open MeasureTheory Filter Set Function
open scoped Topology ENNReal BigOperators
namespace FermionicRecovery
open FermionicReservoir FermionicCompactness
set_option maxHeartbeats 950000

theorem vanishing_error_choose_actual_whole_sequence {A : Type*}
    (Good : ℕ → A → Prop) (cost : ℕ → A → ℝ)
    (hNonempty : ∀ k, ∃ x, Good k x)
    (hCost : ∀ k x, Good k x → 0 ≤ cost k x)
    (hApprox : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∃ x, Good k x ∧ cost k x < η) :
    ∃ x : ℕ → A, (∀ k, Good k (x k)) ∧ Tendsto (fun k => cost k (x k)) atTop (𝓝 0) := by
  let E (k : ℕ) : Set ℝ := {e | ∃ x, Good k x ∧ e = cost k x}
  let m (k : ℕ) := sInf (E k)
  have hE (k : ℕ) : (E k).Nonempty := by
    obtain ⟨x,hx⟩ := hNonempty k
    exact ⟨cost k x,x,hx,rfl⟩
  have hB (k : ℕ) : BddBelow (E k) := by
    refine ⟨0,fun y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := hy
    exact hCost k x hx
  have hm₀ (k : ℕ) : 0 ≤ m k := le_csInf (hE k) (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := hy
    exact hCost k x hx)
  have hm : Tendsto m atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun r h => Eventually.of_forall fun k => h.trans_le (hm₀ k),?_⟩
    intro r hr
    filter_upwards [hApprox r hr] with k hk
    obtain ⟨x,hx,hc⟩ := hk
    exact (csInf_le (hB k) (show cost k x∈E k from ⟨x,hx,rfl⟩)).trans_lt hc
  let δ (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hSelect (k : ℕ) : ∃ x, Good k x ∧ cost k x < m k+δ k := by
    obtain ⟨y,hy,hy'⟩ := (csInf_lt_iff (hB k) (hE k)).mp (lt_add_of_pos_right (m k) (hδ k))
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,hx,hy'⟩
  choose x hx hxCost using hSelect
  refine ⟨x,hx,?_⟩
  apply squeeze_zero (fun k => hCost k (x k) (hx k)) (fun k => (hxCost k).le)
  simpa only [zero_add] using hm.add hδ₀

variable {d n : ℕ}

def LiteralNormalizedWeakPureAt
    (a : PhysicalPoint d → ℝ) (u : PhysicalConfig d n → ℂ)
    (q : PhysicalAxis d n → PhysicalConfig d n → ℂ) : Prop :=
  Measurable u ∧ Integrable (complexConfigurationProbability u) volume ∧
  (∫ X, complexConfigurationProbability u X) = 1 ∧ complexSpinlessAntisymmetric u ∧
  (actualComplexPhysicalDensity u =ᵐ[volume] fun x => a x^2) ∧
  (∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
    complexPhysicalWeakDerivative p u (q p))

theorem literal_whole_sequence_pure_recovery_of_fixed_tolerance
    (a : ℕ → PhysicalPoint d → ℝ)
    (u : PhysicalConfig d n → ℂ) (q : PhysicalAxis d n → PhysicalConfig d n → ℂ)
    (hNonempty : ∀ k, ∃ (Ψ : PhysicalConfig d n → ℂ)
        (g : PhysicalAxis d n → PhysicalConfig d n → ℂ), LiteralNormalizedWeakPureAt (a k) Ψ g)
    (hLocal : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∃ Ψ g,
      LiteralNormalizedWeakPureAt (a k) Ψ g ∧ actualPureH1DiffSq Ψ u g q < η) :
    ∃ Ψ : ℕ → PhysicalConfig d n → ℂ, ∃ g : ℕ → PhysicalAxis d n → PhysicalConfig d n → ℂ,
      (∀ k, LiteralNormalizedWeakPureAt (a k) (Ψ k) (g k)) ∧
      Tendsto (fun k => actualPureH1DiffSq (Ψ k) u (g k) q) atTop (𝓝 0) := by
  let A := (PhysicalConfig d n → ℂ) × (PhysicalAxis d n → PhysicalConfig d n → ℂ)
  let Good (k : ℕ) (x : A) := LiteralNormalizedWeakPureAt (a k) x.1 x.2
  let cost (_ : ℕ) (x : A) := actualPureH1DiffSq x.1 u x.2 q
  obtain ⟨x,hx,hT⟩ := vanishing_error_choose_actual_whole_sequence Good cost
    (fun k => by obtain ⟨Ψ,g,h⟩ := hNonempty k; exact ⟨(Ψ,g),h⟩)
    (fun _ x _ => actualPureH1DiffSq_nonneg x.1 u x.2 q)
    (fun η hη => (hLocal η hη).mono fun k hk => by
      obtain ⟨Ψ,g,hΨ,hE⟩ := hk
      exact ⟨(Ψ,g),hΨ,hE⟩)
  exact ⟨fun k => (x k).1,fun k => (x k).2,hx,hT⟩

end FermionicRecovery
