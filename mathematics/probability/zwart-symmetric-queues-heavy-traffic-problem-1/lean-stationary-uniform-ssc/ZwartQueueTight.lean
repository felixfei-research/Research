import ZwartStationaryGridProbability
open Finset Set MeasureTheory
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

theorem actual_queue_cap_bound (μ : Measure Ω) (X : Ω → Trace I)
    {T T' e W A : ℝ} (r M : ℕ) (G : Finset ℝ)
    (he : 0 < e) (hW₀ : 0 ≤ W) (hM : (r:ℝ) + 2*W/e+A ≤ M)
    (meshOK : Ω → Prop)
    (har : ∀ x, meshOK x → ∀ t ∈ Set.Icc 0 T, ∃ s ∈ G, s ∈ Set.Icc 0 T' ∧ s ≤ t ∧
      (((X x).arrivals s t).card : ℝ) ≤ A)
    {pw pa p : ℝ≥0∞}
    (hW : μ {x | ∃ t ∈ Set.Icc 0 T', W < (X x).workload t} ≤ pw)
    (hA : μ {x | ¬ meshOK x} ≤ pa)
    (htail : ∀ s ∈ G, μ {x | r ≤ ((X x).active s).card ∧
      (X x).workload s < e*((X x).active s).card/2} ≤ p) :
    μ {x | ¬ capped (X x) T M} ≤ pw+pa+(G.card : ℝ≥0∞)*p := by
  let B := {x | ∃ t ∈ Set.Icc 0 T', W < (X x).workload t}
  let C := {x | ¬ meshOK x}
  let H (s : ℝ) := {x | r ≤ ((X x).active s).card ∧
      (X x).workload s < e*((X x).active s).card/2}
  have hsub : {x | ¬ capped (X x) T M} ⊆ B ∪ C ∪ (⋃ s ∈ G, H s) := by
    intro x hx
    by_contra! h
    simp only [Set.mem_union, not_or] at h
    apply hx
    intro t ht
    have hc : meshOK x := Classical.byContradiction h.1.2
    obtain ⟨s, hs, hsT, hst, ha⟩ := har x hc t ht
    have hw : (X x).workload s ≤ W := le_of_not_gt (fun h' => h.1.1 ⟨s,hsT,h'⟩)
    have hcap : ((X x).active s).card < r ∨ e*((X x).active s).card/2 ≤ W := by
      by_cases hsr : r ≤ ((X x).active s).card
      · right
        by_contra! h'
        exact h.2 (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,hsr,hw.trans_lt h'⟩⟩)
      · exact Or.inl (lt_of_not_ge hsr)
    have hnc : ((X x).active t).card ≤ ((X x).active s).card + ((X x).arrivals s t).card :=
      queue_increment (X x) hst
    have hn : (((X x).active t).card : ℝ) ≤ (((X x).active s).card : ℝ) +
        (((X x).arrivals s t).card : ℝ) := by exact_mod_cast hnc
    have hnon : 0 ≤ 2*W/e := by positivity
    have hns : (((X x).active s).card : ℝ) ≤ (r:ℝ) + 2*W/e := by
      rcases hcap with h₀ | h₁
      · have hh : (((X x).active s).card : ℝ) < r := by exact_mod_cast h₀
        linarith
      · have hh : (((X x).active s).card : ℝ) ≤ 2*W/e :=
          (le_div_iff₀ he).2 (by linarith)
        have hr0 : 0 ≤ (r:ℝ) := by positivity
        linarith
    exact_mod_cast (show (((X x).active t).card : ℝ) ≤ M by linarith)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hW hA))
      ((measure_biUnion_finset_le _ _).trans ((sum_le_sum htail).trans
        (by simp [nsmul_eq_mul])))))

end ZwartStationary
