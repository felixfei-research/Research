import BrownianSpanActualCount
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace BrownianSpan

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The global dyadic upper bounds of Part II §1. Brownian inputs are the
independent bridge/endpoint representation, the classical path modulus, and
the independent half-block strict-sign event from the reflection principle. -/
theorem partII_global_dyadic_upper (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω→ℝ→ℝ)
    (hB : ∀ x, ContinuousOn (B x) timeUnit)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    (hmod : ∀ s : ℝ, 1/Real.sqrt 2<s → ∀ᵐ x ∂μ.prod (gaussianReal 0 1),
      ∀ᶠ n in atTop, modulusAt (addBridge B x) (invScale n) (s^n))
    (hm : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, MeasurableSet (blockEvent (addBridge B) sgn n i))
    (hi : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n,
      iIndepSet (fun i : Fin n => blockEvent (addBridge B) sgn n i) (μ.prod (gaussianReal 0 1)))
    (hp : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, i<n →
      (μ.prod (gaussianReal 0 1)) (blockEvent (addBridge B) sgn n i) = (1:ℝ≥0∞)/4) :
    ∀ᵐ x ∂μ.prod (gaussianReal 0 1), ∀ q : ℝ, Real.sqrt 2 < q →
      ∀ᶠ n in atTop, ∃ F : Finset (CellIdx n), (F.card:ℝ) < q^n ∧
        CoversLags (addBridge B x) 0 F ∧ ∀ pos : Bool,
          Finite (LongComponents (addBridge B x) pos (invScale n)) ∧
          (Nat.card (LongComponents (addBridge B x) pos (invScale n)) : ℝ) < q^n+1 := by
  have hW (x : Ω×ℝ) : ContinuousOn (addBridge B x) timeUnit :=
    (hB _).add (continuous_const.mul continuous_id).continuousOn
  filter_upwards [all_local_dyad_upper μ B hB hU hL hmod,
    ae_frontier_away_zero (μ.prod (gaussianReal 0 1)) (addBridge B) hW hm hi hp] with x hx hy q hq
  obtain ⟨a,ha,haF⟩ := hy
  filter_upwards [hx a q ha hq] with n hn
  obtain ⟨F,hcount,hcover⟩ := hn
  have hc : CoversLags (addBridge B x) 0 F := fun h hh _ => hcover h hh (haF _ hh)
  refine ⟨F,hcount,hc,fun pos => ?_⟩
  obtain ⟨hf,hcnt⟩ := actual_component_count (hW x) F hc pos
  exact ⟨hf,(show (Nat.card (LongComponents (addBridge B x) pos (invScale n)):ℝ) ≤
    (F.card:ℝ)+1 by exact_mod_cast hcnt).trans_lt (by linarith)⟩

end BrownianSpan
