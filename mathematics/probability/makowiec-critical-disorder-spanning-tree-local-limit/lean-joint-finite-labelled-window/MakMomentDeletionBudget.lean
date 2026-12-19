import MakDegreeLIntegral
open Filter MeasureTheory Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem actual_deleted_cost_moment_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω→Network V E) (lo : Ω→E→Prop) (S : Ω→V→Finset E)
    (hS : ∀ ω i e,e∈S ω i ↔ lo ω e ∧ ((N ω).head e=i ∨ (N ω).tail e=i))
    (o : Ω→V) (D : ℕ) (hD : 0<D) (a : ℝ) (ha : 0≤a)
    (hC : ∀ ω e,lo ω e → (N ω).conductance e≤1)
    (hm : Measurable (fun ω => (S ω (o ω)).card))
    (hLong : Measurable (fun ω => incidentCost (N ω)
      (fun e => ¬lo ω e ∧ (N ω).head e≠(N ω).tail e) (o ω)))
    (L A : ℝ) (hL : 0≤L) (hA : 0≤A)
    (hLongBound : (∫⁻ ω,incidentCost (N ω) (fun e => ¬lo ω e ∧
      (N ω).head e≠(N ω).tail e) (o ω) ∂μ) ≤ ENNReal.ofReal L)
    (hDegI : Integrable (fun ω => ((S ω (o ω)).card:ℝ)^2) μ)
    (hDegBound : (∫ ω,((S ω (o ω)).card:ℝ)^2 ∂μ) ≤ A)
    (hMTP : let T ω := lowFiniteStars (N ω) (lo ω) (S ω) (hS ω)
      let M ω i j := finiteStarsNeighborBadMass (fun ω => subNetwork (N ω) (lo ω)) T D ω i j
      (∫⁻ ω,∑' j, M ω (o ω) j ∂μ) = ∫⁻ ω,∑' i,M ω i (o ω) ∂μ) :
    let P ω := degreeKeep (N ω) (lo ω) (fun i => (S ω i).card) D
    (∫⁻ ω,∑' e : {f // ¬P ω f},
      (if (N ω).head e.val=(N ω).tail e.val then 0 else ENNReal.ofReal (a*(N ω).conductance e.val)) *
       endpointShare ((N ω).head e.val) ((N ω).tail e.val) (o ω) ∂μ) ≤
    ENNReal.ofReal (a*(L+2*(A/(D:ℝ)))) := by
  have hm' : Measurable (fun ω => if D<(S ω (o ω)).card then ((S ω (o ω)).card:ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hm)
      ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp hm) measurable_const
  refine (expected_actual_deleted_cost μ N lo S hS o D a ha hC hm' hLong hMTP).trans ?_
  have hd := high_degree_nonnegative_mean μ (fun ω => (S ω (o ω)).card) hm D hD A hDegBound hDegI
  rw [ENNReal.ofReal_mul ha,ENNReal.ofReal_add hL (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_ofNat]
  exact mul_le_mul_left' (add_le_add hLongBound (mul_le_mul_left' hd _)) _
end MakWindow
