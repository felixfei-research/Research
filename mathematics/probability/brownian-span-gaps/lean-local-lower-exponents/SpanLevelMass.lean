import SpanLowerOscillation
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

theorem measurable_level_potential (μ : Measure ℝ) [IsFiniteMeasure μ] (β : ℝ) :
    Measurable (levelPotential μ β) := by
  unfold levelPotential
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

def selectedLevelSet (F : ℝ→ℝ) (μ : Measure ℝ) (β c γ l r : ℝ) (N : ℕ) : Set ℝ :=
  {z | z∈Icc l r ∧ F z=0 ∧ levelPotential μ β z≤(N+1:ℕ) ∧
    ∀ n≥N,∀ pos,oscillatesAt F c γ pos n z}

theorem selectedLevelSet_measurable {F : ℝ→ℝ} (hF : Measurable F) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (β c γ l r : ℝ) (N : ℕ) : MeasurableSet (selectedLevelSet F μ β c γ l r N) := by
  have he : {z | ∀ n≥N,∀ pos,oscillatesAt F c γ pos n z} =
      ⋂ n : ℕ,⋂ (_ : N≤n),⋂ pos : Bool,{z | oscillatesAt F c γ pos n z} := by
    ext z; simp
  unfold selectedLevelSet
  rw [show {z | z∈Icc l r ∧ F z=0 ∧ levelPotential μ β z≤(N+1:ℕ) ∧ ∀ n≥N,∀ pos,oscillatesAt F c γ pos n z} =
      Icc l r ∩ {z|F z=0} ∩ {z|levelPotential μ β z≤(N+1:ℕ)} ∩
      {z|∀ n≥N,∀ pos,oscillatesAt F c γ pos n z} by ext z; simp only [mem_setOf_eq,mem_inter_iff]; tauto,he]
  exact (((measurableSet_Icc.inter (measurableSet_eq_fun hF measurable_const)).inter
    (measurableSet_le (measurable_level_potential μ β) measurable_const)).inter
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun pos =>
        oscillatesAt_measurable hF c γ pos n))

theorem finite_energy_uniform_positive_window {F : ℝ→ℝ} (hF : Measurable F)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {β c γ l r : ℝ}
    (hMass : 0<μ univ)
    (hLevel : ∀ᵐ z ∂μ,z∈Icc l r ∧ F z=0)
    (hEnergy : (∫⁻ z,levelPotential μ β z ∂μ)≠⊤)
    (hOsc : ∀ᵐ z ∂μ, ∀ᶠ n in atTop,∀ pos,oscillatesAt F c γ pos n z) :
    ∃ N, 0<μ (selectedLevelSet F μ β c γ l r N) := by
  have hFin := ae_lt_top (measurable_level_potential μ β) hEnergy
  have hCover : ∀ᵐ z ∂μ, z∈⋃ N,selectedLevelSet F μ β c γ l r N := by
    filter_upwards [hLevel,hFin,hOsc] with z hz hf ho
    obtain ⟨K,hK⟩ := ENNReal.exists_nat_gt hf.ne
    obtain ⟨M,hM⟩ := eventually_atTop.1 ho
    let N := max K M
    refine mem_iUnion.2 ⟨N,hz.1,hz.2,?_,?_⟩
    · exact hK.le.trans (Nat.cast_le.2 ((le_max_left _ _).trans (Nat.le_succ N)))
    · exact fun n hn=>hM _ ((le_max_right _ _).trans hn)
  by_contra! h
  have hZ : μ (⋃ N,selectedLevelSet F μ β c γ l r N)=0 :=
    measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (h n))
  have hO : μ (⋃ N,selectedLevelSet F μ β c γ l r N)ᶜ=0 := ae_iff.1 hCover
  have hh := measure_union_le (μ:=μ) (⋃ N,selectedLevelSet F μ β c γ l r N)
    (⋃ N,selectedLevelSet F μ β c γ l r N)ᶜ
  rw [union_compl_self,hZ,hO,add_zero] at hh
  exact hMass.not_ge hh

end BrownianSpan
