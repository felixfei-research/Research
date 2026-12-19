import MakActualRelabel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem CostPatch.matches_card {U V : Type*} [DecidableEq U] [DecidableEq V]
    (A : CostPatch U) (B : CostPatch V) (e : U ↪ V) (δ : ℝ) (h : A.matches B e δ) :
    A.vertices.card=B.vertices.card := by
  have he : A.vertices.map e=B.vertices := by
    ext x
    rw [Finset.mem_map]
    exact (h.1 x).symm
  rw [← he,card_map]

/-- Tightness of the actual unmarked square-window size, derived from
eventual matched charts and finiteness of every limiting cost ball. -/
theorem eventual_equal_size_tight (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : ℕ→Ω→ℕ) (s₀ : Ω→ℕ)
    (hs : ∀ n,Measurable (s n)) (hs₀ : Measurable s₀)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,s n ω=s₀ ω) :
    ∀ δ>(0:ℝ≥0∞),∃ M : ℕ, μ {ω | M<s₀ ω}≤δ ∧ ∀ᶠ n in atTop,μ {ω | M<s n ω}≤δ := by
  intro δ hδ
  let S (k : ℕ) := {ω | k<s₀ ω}
  have hS (k) : MeasurableSet (S k) := measurableSet_lt measurable_const hs₀
  have hDecr : Antitone S := fun a b hab ω hw => lt_of_le_of_lt hab hw
  have hEmpty : (⋂ k,S k)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hh
    have hh' : s₀ ω < s₀ ω := mem_iInter.mp hh (s₀ ω)
    exact lt_irrefl _ hh'
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hS k).nullMeasurableSet) hDecr ⟨0,measure_ne_top _ _⟩
  rw [hEmpty,measure_empty] at ht
  obtain ⟨M,hM⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨M,hM.le,?_⟩
  let F (n : ℕ) (ω : Ω) : ℝ := if M<s n ω then 1 else 0
  let F₀ (ω : Ω) : ℝ := if M<s₀ ω then 1 else 0
  have hE : ∀ᵐ ω ∂μ,Tendsto (fun n => F n ω) atTop (𝓝 (F₀ ω)) := by
    filter_upwards [he] with ω hω
    have hEq : (fun n => F n ω) =ᶠ[atTop] (fun _ : ℕ => F₀ ω) :=
      hω.mono (fun n h => by simp [F,F₀,h])
    exact tendsto_const_nhds.congr' hEq.symm
  have hm (n : ℕ) : Measurable (F n) :=
    Measurable.ite (measurableSet_lt measurable_const (hs n)) measurable_const measurable_const
  have hConv := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _) (fun n => Eventually.of_forall fun ω => by
      unfold F; split_ifs <;> simp) hE
  have hF (n : ℕ) : (∫ ω,F n ω ∂μ)=μ.real {ω | M<s n ω} := by
    have hEq : F n = {ω | M<s n ω}.indicator (fun _ => (1:ℝ)) := by
      ext ω
      simp [F,Set.indicator]
    rw [hEq]
    exact integral_indicator_one (measurableSet_lt measurable_const (hs n))
  have hF₀ : (∫ ω,F₀ ω ∂μ)=μ.real {ω | M<s₀ ω} := by
    have hEq : F₀ = {ω | M<s₀ ω}.indicator (fun _ => (1:ℝ)) := by
      ext ω
      simp [F₀,Set.indicator]
    rw [hEq]
    exact integral_indicator_one (hS M)
  simp_rw [hF,hF₀] at hConv
  have hh : Tendsto (fun n => μ {ω | M<s n ω}) atTop (𝓝 (μ {ω | M<s₀ ω})) :=
    (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp hConv
  exact (hh.eventually (gt_mem_nhds hM)).mono fun _ h => h.le
end MakWindow
