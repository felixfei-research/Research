import EndoPrintedRooms
import EndoMixedRoomCount
open Set Filter MeasureTheory EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
variable {H E K : Fin 3→Type*} {B : Type*}
    [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace ℝ (H s)]
    [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℝ (E s)]
    [∀ s, NormedAddCommGroup (K s)] [∀ s, InnerProductSpace ℝ (K s)] [MeasurableSpace B]
theorem endo_dependent_room_excess_controls
    (μ : Fin 3→Measure B) [FiniteBoundary : ∀ s, IsFiniteMeasure (μ s)]
    (J : ∀ s : Fin 3,H s→L[ℝ] E s) (G : ∀ s : Fin 3,H s→L[ℝ] K s)
    (T : ∀ s, H s→L[ℝ] Lp ℝ 2 (μ s))
    (compactness : ∀ s, RellichTrace (J s) (T s))
    (L : ℝ) (hL : 0≤L) (hGraph : ∀ s u, ‖u‖≤L*(‖J s u‖+‖G s u‖))
    (W : Fin 3→ℕ→Set B) (hW : ∀ s, Tendsto (fun n => μ s (W s n)) atTop (𝓝 0))
    (M : ℕ→Fin 3→ℝ→ℕ)
    (hD : ∀ s t d, d≤roomLower s t ↔ Admissible (J s) (G s) (T s) ∅ t d)
    (hM : ∀ n s t d, d≤M n s t ↔ Admissible (J s) (G s) (T s) (W s n) t d)
    (hN : ∀ n s t, M n s t≤(neumannModes (Real.pi/roomWidth s) Real.pi t).card)
    (p : ℕ) :
    ∃ N : ℕ, (∀ j v, 0≤v → 0≤pairExcess M p j v ∧ pairExcess M p j v≤8*(1+Real.sqrt v)) ∧
    (∀ j≥N, ∀ v, 0≤v → v<1 → pairExcess M p j v=0) ∧
    (∀ (k : ℕ→ℕ) (v : ℕ→ℝ) (w : ℝ), Tendsto k atTop atTop → Tendsto v atTop (𝓝 w) →
      0≤w → w∉badEnergies → ∀ᶠ n in atTop, pairExcess M p (k n) (v n)=0) := by
  have hdM (n : ℕ) (s : Fin 3) (t : ℝ) : roomLower s t≤M n s t :=
    (hM n s t (roomLower s t)).mpr (admissible_mono (J s) (G s) (T s) (empty_subset _) _ _ ((hD s t _).mp le_rfl))
  have hMon (n : ℕ) (s : Fin 3) {a b : ℝ} (hab : a≤b) : M n s a≤M n s b :=
    (hM n s b (M n s a)).mpr (admissible_energy_mono (J s) (G s) (T s) hab _ ((hM n s a _).mp le_rfl))
  have hg : ∀ᶠ n in atTop, ∀ s, M n s 1=0 := by
    apply eventually_all.mpr
    intro s
    have h := mixed_count_stabilizes (J s) (G s) (T s) (compactness s) L hL (hGraph s) (W s)
      (hW s) (roomLower s) (fun n=>M n s) (hD s) (fun n=>hM n s) 1 zero_le_one
    simpa only [room_count_zero_below_one s 1 le_rfl] using h
  obtain ⟨N,hN0⟩ := eventually_atTop.mp hg
  refine ⟨N,?_,?_,?_⟩
  · intro j v hv
    convert pairExcess_bounds p 4 (fun n s t ht=> (show (roomLower s t:ℝ)≤M n s t ∧
       (M n s t:ℝ)-(roomLower s t:ℝ)≤4*(1+Real.sqrt t) from ?_)) j v hv using 2 <;> try norm_num
    refine ⟨by exact_mod_cast hdM n s t,?_⟩
    have hU := hN n s t
    rw [neumann_card ht] at hU
    have hU' : (M n s t:ℝ)≤(roomLower s t:ℝ)+⌊Real.sqrt t/(Real.pi/roomWidth s)⌋₊+
        ⌊Real.sqrt t/Real.pi⌋₊+1 := by exact_mod_cast hU
    have h₁ := Nat.floor_le (show 0≤Real.sqrt t/(Real.pi/roomWidth s) from div_nonneg (Real.sqrt_nonneg t) (div_pos Real.pi_pos (room_width_positive s)).le)
    have h₂ := Nat.floor_le (show 0≤Real.sqrt t/Real.pi by positivity)
    have ha : 1≤Real.pi/roomWidth s := (le_div_iff₀ (room_width_positive s)).2
      (by linarith [room_width_le_two s,Real.pi_gt_three])
    have hb : 1≤Real.pi := by linarith [Real.pi_gt_three]
    have ha' : Real.sqrt t/(Real.pi/roomWidth s)≤Real.sqrt t :=
      div_le_self (Real.sqrt_nonneg t) ha
    have hb' : Real.sqrt t/Real.pi≤Real.sqrt t := div_le_self (Real.sqrt_nonneg t) hb
    linarith [Real.sqrt_nonneg t]
  · intro j hj v hv hv'
    apply pairExcess_late_equal
    intro s
    have h := hMon j s hv'.le
    rw [hN0 j hj s] at h
    rw [Nat.le_zero.mp h,room_count_zero_below_one s v hv'.le]
  · intro k v w hk hv hw hbad
    have hf : ∀ᶠ n in atTop, ∀ s, M (k n) s (v n)=roomLower s (v n) := by
      apply eventually_all.mpr
      intro s
      obtain ⟨δ,hδ,hDc⟩ := room_constant_delta s w hbad
      exact moving_mixed_count_stabilizes (J s) (G s) (T s) (compactness s) L hL (hGraph s)
        (W s ∘ k) ((hW s).comp hk) (roomLower s) (fun n=>M (k n) s)
        (hD s) (fun n=>hM (k n) s) w hw δ hδ hDc v hv
    exact hf.mono fun n hn=>pairExcess_late_equal p hn


#print axioms endo_dependent_room_excess_controls
end EndoConnected
