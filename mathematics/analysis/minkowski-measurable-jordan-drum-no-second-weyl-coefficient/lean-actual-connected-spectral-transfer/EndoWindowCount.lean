import EndoWindowMinmax

open scoped ENNReal InnerProductSpace BigOperators
open Set MeasureTheory Filter Topology
noncomputable section
namespace EndoConnected

variable {H E K B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [MeasurableSpace B] {μ : Measure B} [IsFiniteMeasure μ]

theorem admissible_energy_mono (J : H→L[ℝ] E) (G : H→L[ℝ] K) (T : H→L[ℝ] Lp ℝ 2 μ)
    {W : Set B} {r s : ℝ} (hrs : r≤s) (d : ℕ) : Admissible J G T W r d → Admissible J G T W s d := by
  rintro ⟨u,hJ,hT,hG⟩
  exact ⟨u,hJ,hT,fun a=>(hG a).trans (mul_le_mul_of_nonneg_right hrs (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))⟩

theorem mixed_count_stabilizes (J : H→L[ℝ] E) (G : H→L[ℝ] K)
    (T : H→L[ℝ] Lp ℝ 2 μ) (hc : RellichTrace J T)
    (L : ℝ) (hL : 0≤L) (hGraph : ∀ u, ‖u‖≤L*(‖J u‖+‖G u‖))
    (W : ℕ→Set B) (hW : Tendsto (fun n => μ (W n)) atTop (𝓝 0))
    (DCount : ℝ→ℕ) (MCount : ℕ→ℝ→ℕ)
    (hD : ∀ t d, d≤DCount t ↔ Admissible J G T ∅ t d)
    (hM : ∀ n t d, d≤MCount n t ↔ Admissible J G T (W n) t d)
    (v : ℝ) (hv : 0≤v) : ∀ᶠ n in atTop, MCount n v=DCount v := by
  have hlo (n : ℕ) : DCount v≤MCount n v :=
    (hM n v (DCount v)).mpr (admissible_mono J G T (empty_subset _) _ _ ((hD _ _).mp le_rfl))
  by_contra! hn
  have hf : ∃ᶠ n in atTop, MCount n v≠DCount v := by simpa only [Filter.Frequently,not_not] using hn
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hf
  let d := DCount v+1
  have ha (n : ℕ) : Admissible J G T (W (φ n)) v d :=
    (hM (φ n) v d).mp (by have h₁ := hlo (φ n); have h₂ := hφ' n; dsimp [d]; omega)
  have H := shrinking_window_admissible_limit J G T hc L hL hGraph (W ∘ φ)
    (hW.comp hφ.tendsto_atTop) v hv d ha
  have hh := (hD v d).mpr H
  omega

theorem moving_mixed_count_stabilizes (J : H→L[ℝ] E) (G : H→L[ℝ] K)
    (T : H→L[ℝ] Lp ℝ 2 μ) (hc : RellichTrace J T)
    (L : ℝ) (hL : 0≤L) (hGraph : ∀ u, ‖u‖≤L*(‖J u‖+‖G u‖))
    (W : ℕ→Set B) (hW : Tendsto (fun n => μ (W n)) atTop (𝓝 0))
    (DCount : ℝ→ℕ) (MCount : ℕ→ℝ→ℕ)
    (hD : ∀ t d, d≤DCount t ↔ Admissible J G T ∅ t d)
    (hM : ∀ n t d, d≤MCount n t ↔ Admissible J G T (W n) t d)
    (v : ℝ) (hv : 0≤v) (δ : ℝ) (hδ : 0<δ)
    (hDc : ∀ z, |z-v|≤δ → DCount z=DCount v)
    (z : ℕ→ℝ) (hz : Tendsto z atTop (𝓝 v)) :
    ∀ᶠ n in atTop, MCount n (z n)=DCount (z n) := by
  have hhi := mixed_count_stabilizes J G T hc L hL hGraph W hW DCount MCount hD hM (v+δ) (by linarith)
  have hZ := (Metric.tendsto_nhds.mp hz) δ hδ
  filter_upwards [hhi,hZ] with n hn hZ'
  rw [Real.dist_eq] at hZ'
  have he := hDc (z n) hZ'.le
  have he' := hDc (v+δ) (by rw [add_sub_cancel_left,abs_of_pos hδ])
  have hlo : DCount (z n)≤MCount n (z n) := (hM _ _ _).mpr
    (admissible_mono J G T (empty_subset _) _ _ ((hD _ _).mp le_rfl))
  have hmn : MCount n (z n)≤MCount n (v+δ) := (hM _ _ _).mpr
    (admissible_energy_mono J G T (by linarith [le_abs_self (z n-v)]) _ ((hM _ _ _).mp le_rfl))
  omega

#print axioms mixed_count_stabilizes
#print axioms moving_mixed_count_stabilizes
end EndoConnected
