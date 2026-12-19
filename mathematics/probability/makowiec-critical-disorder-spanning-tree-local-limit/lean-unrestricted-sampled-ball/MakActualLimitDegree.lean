import MakRootChartDegreeLaw
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
local instance : MeasurableSpace BondShape := ⊤
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Apply the exact physical finite-chart degree read to the finite side.
The original complete-graph spanning tree controls the test on every
cutoff, rather than requiring any tail moment for the WSF. -/
theorem finite_chart_root_degree_expect
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (x : Ω→Sym2 (vertexAt n)→ℝ) (o : Ω→vertexAt n)
    (e : Ω→finiteRelabel n) (T : Ω→SimpleGraph (vertexAt n)) (b R : ℝ)
    (r : ℕ) (hr : 1≤r) (ho : ∀ ω,e ω (o ω)=[])
    (hT : ∀ᵐ ω ∂μ,(T ω).IsTree)
    (hRoot : (∫⁻ ω,(treeDegree T ω (o ω):ℝ≥0∞) ∂μ)=
      ∫⁻ ω,uniformRootAverage (fun v => (treeDegree T ω v:ℝ≥0∞)) ∂μ) :
    let A ω := completeCostPatch (x ω) R r (o ω)
    let Q ω := chartBondPairs (A ω) (e ω)
    (∫⁻ ω,(chartMarkedRootTest (Q ω)
      (fun i => treeMark T ω (completeFiberEdge (A ω) (e ω) (o ω) i.val)) []:ℝ≥0∞) ∂μ)≤2 := by
  dsimp only
  refine (lintegral_mono (g := fun ω => (treeDegree T ω (o ω):ℝ≥0∞)) ?_).trans
    (finite_gibbs_root_mean_degree μ T o hT hRoot)
  intro ω
  have hEq := complete_chart_sampled_root_count (x ω) b R r hr (o ω) (e ω) (treeMark T ω)
  dsimp only at hEq
  rw [ho ω] at hEq
  exact hEq.trans_le (finite_true_marked_incidence_bound T ω (x ω) b R (o ω))

/-- Apply the exact PWIT incidence reindexing to an already bounded
finite-window test, then exhaust the cost schedules. -/
theorem actual_pwit_degree_and_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω→PWVertex→ℕ→ℝ) (b : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b*pwCost (g ω) (v,k))))
    (m : Ω→PWEdge→Bool)
    (hm : ∀ f,Measurable (fun ω => m ω f))
    (hx : ∀ v k,Measurable (fun ω => g ω v k))
    (r : ℕ) (hr : 1≤r)
    (hClip : ∀ R M : ℕ,
      let A ω := pwitCostPatch (g ω) (arr ω) R r []
      let Q ω := chartBondPairs (A ω) (Function.Embedding.refl _)
      (∫⁻ ω,min (M:ℝ≥0∞) (chartMarkedRootTest (Q ω) (fun i => m ω (realPWITBond i.val)) []:ℝ≥0∞) ∂μ)≤2) :
    (∫⁻ ω,∑' f,if (pwHead f=[] ∨ pwTail f=[]) ∧ m ω f=true then (1:ℝ≥0∞) else 0 ∂μ)≤2 ∧
    Tendsto (fun R : ℕ => μ {ω | ∃ f,((pwHead f=[] ∨ pwTail f=[]) ∧ m ω f=true) ∧
      (R:ℝ)<pwCost (g ω) f}) atTop (𝓝 0) := by
  classical
  let P (ω : Ω) (f : PWEdge) := (pwHead f=[] ∨ pwTail f=[]) ∧ m ω f=true
  have hp (f : PWEdge) : MeasurableSet {ω | P ω f} :=
    (MeasurableSet.const _).inter (hm f (measurableSet_singleton true))
  have hD := limiting_marked_degree_bound μ P (fun ω => pwCost (g ω)) hp (pwCost_measurable g hx) 2 (by
    intro R M
    have hEq (ω : Ω) : (chartMarkedRootTest (chartBondPairs (pwitCostPatch (g ω) (arr ω) R r [])
        (Function.Embedding.refl _)) (fun i => m ω (realPWITBond i.val)) []:ℝ≥0∞) =
        ∑' f,if P ω f ∧ pwCost (g ω) f≤R then 1 else 0 := by
      have h := pwit_chart_sampled_root_count (g ω) b R r hr (arr ω) (hs ω) (m ω)
      dsimp only at h ⊢
      rw [h]
      apply tsum_congr
      intro f
      have he : ((pwCost (g ω) f≤R ∧ ((pwNetwork (g ω) b (hs ω)).head f=[] ∨
          (pwNetwork (g ω) b (hs ω)).tail f=[])) ∧ m ω f=true) ↔ P ω f ∧ pwCost (g ω) f≤R := by
        unfold P
        change ((pwCost (g ω) f≤R ∧ (pwHead f=[] ∨ pwTail f=[])) ∧ m ω f=true) ↔ _
        tauto
      by_cases hf : P ω f ∧ pwCost (g ω) f≤R
      · rw [if_pos (he.mpr hf),if_pos hf]
      · rw [if_neg (hf ∘ he.mp),if_neg hf]
    have hR := hClip R M
    dsimp only at hR
    convert hR using 1
    apply lintegral_congr
    intro ω
    congr 1
    rw [hEq]
    apply tsum_congr
    intro f
    by_cases hh : P ω f ∧ pwCost (g ω) f≤R
    · simp [hh]
    · simp [hh])
  have h2 : (2:ℝ≥0∞)≠∞ := by norm_num
  have hFin := finite_actual_incident_marks_ae μ P hp (ne_top_of_le_ne_top h2 hD)
  refine ⟨?_,finite_marks_root_tail_probability μ P (fun ω => pwCost (g ω)) hp (pwCost_measurable g hx) hFin⟩
  convert hD using 1
  apply lintegral_congr
  intro ω
  apply tsum_congr
  intro f
  by_cases hh : (pwHead f=[] ∨ pwTail f=[]) ∧ m ω f=true
  · simp [P,hh]
  · simp [P,hh]
end MakWindow
