import MakTrueTailBudget
open Set Filter Finset MeasureTheory
open scoped ENNReal
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem expected_actual_deleted_cost (μ : Measure Ω)
    (N : Ω→Network V E) (lo : Ω→E→Prop) (S : Ω→V→Finset E)
    (hS : ∀ ω i e,e∈S ω i ↔ lo ω e ∧ ((N ω).head e=i ∨ (N ω).tail e=i))
    (o : Ω→V) (D : ℕ) (a : ℝ) (ha : 0≤a)
    (hC : ∀ ω e,lo ω e → (N ω).conductance e≤1)
    (hm : Measurable (fun ω => if D<(S ω (o ω)).card then ((S ω (o ω)).card:ℝ≥0∞) else 0))
    (hL : Measurable (fun ω => incidentCost (N ω)
      (fun e => ¬lo ω e ∧ (N ω).head e≠(N ω).tail e) (o ω)))
    (hMTP : let T ω := lowFiniteStars (N ω) (lo ω) (S ω) (hS ω)
      let M ω i j := finiteStarsNeighborBadMass (fun ω => subNetwork (N ω) (lo ω)) T D ω i j
      (∫⁻ ω,∑' j, M ω (o ω) j ∂μ) = ∫⁻ ω,∑' i,M ω i (o ω) ∂μ) :
    let P ω := degreeKeep (N ω) (lo ω) (fun i => (S ω i).card) D
    (∫⁻ ω,∑' e : {f // ¬P ω f},
      (if (N ω).head e.val=(N ω).tail e.val then 0 else ENNReal.ofReal (a*(N ω).conductance e.val)) *
       endpointShare ((N ω).head e.val) ((N ω).tail e.val) (o ω) ∂μ) ≤
    ENNReal.ofReal a * ((∫⁻ ω,incidentCost (N ω) (fun e => ¬lo ω e ∧
      (N ω).head e≠(N ω).tail e) (o ω) ∂μ) +
      2*(∫⁻ ω,if D<(S ω (o ω)).card then ((S ω (o ω)).card:ℝ≥0∞) else 0 ∂μ)) := by
  let L ω := incidentCost (N ω) (fun e => ¬lo ω e ∧ (N ω).head e≠(N ω).tail e) (o ω)
  let T ω := lowFiniteStars (N ω) (lo ω) (S ω) (hS ω)
  let H ω := ∑ e∈(T ω).inc (o ω), if D<((T ω).inc (o ω)).card ∨
      D<((T ω).inc (other (subNetwork (N ω) (lo ω)) (o ω) e)).card
        then ENNReal.ofReal ((subNetwork (N ω) (lo ω)).conductance e) else 0
  have hT (ω i) : ((T ω).inc i).card=(S ω i).card :=
    lowFiniteStars_card (N ω) (lo ω) (S ω) (hS ω) i
  have hg := finite_stars_expected_degree_delete μ (fun ω => subNetwork (N ω) (lo ω)) T o D
    (fun ω e => hC ω e.val e.property) (by simpa only [hT] using hm) hMTP
  dsimp only
  refine (lintegral_mono (fun ω => actual_delete_budget_point (N ω) (lo ω) (S ω)
    (hS ω) D (o ω) a ha)).trans ?_
  change (∫⁻ ω, ENNReal.ofReal a*(L ω+H ω) ∂μ) ≤ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hL]
  apply mul_le_mul_left'
  apply add_le_add_left
  simpa only [H,hT] using hg

end MakWindow
