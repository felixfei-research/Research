import ASEPActualPinSliceFullEnergy
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

theorem pinSlice_card (n:ℕ) (h:Finset Site→ℂ) (z:Site) (hcard:∀ B,B.card≠n+1→h B=0) :
    ∀ A,A.card≠n→pinSlice z h A=0 := by
  intro A hA
  unfold pinSlice
  split_ifs with hz
  · rfl
  · apply hcard
    rw [Finset.card_insert_of_notMem hz]
    omega

theorem pinSlice_l2 (h:Finset Site→ℂ) (z:Site) (hl2:Summable (fun B=>‖h B‖^2)) :
    Summable (fun A=>‖pinSlice z h A‖^2) := by
  classical
  let S:Set (Finset Site):={A|z∉A}
  have hs : Summable ((fun A=>‖h (insert z A)‖^2) ∘ (Subtype.val : S→Finset Site)) :=
    hl2.comp_injective (insert_injective_away z)
  have ht := summable_subtype_iff_indicator.mp hs
  apply (summable_congr (f:=S.indicator (fun A=>‖h (insert z A)‖^2)) (g:=fun A=>‖pinSlice z h A‖^2) ?_).mp ht
  intro A
  by_cases hz:z∈A
  · rw [Set.indicator_of_notMem (show A∉S by simpa [S])]; simp [pinSlice,hz]
  · rw [Set.indicator_of_mem (show A∈S by exact hz)]; simp [pinSlice,hz]

/-- The actual pin slice lies in the parent homogeneous square-summable chaos and obeys the full reference energy estimate. -/
theorem actualPinSliceContr (n:ℕ) (h:Finset Site→ℂ) (z:Site)
    (hcard:∀ B,B.card≠n+1→h B=0) (hl2:Summable (fun B=>‖h B‖^2)) :
    (∀ A,A.card≠n→pinSlice z h A=0) ∧ Summable (fun A=>‖pinSlice z h A‖^2) ∧
    complexExchangeEnergy n (pinSlice z h)≤(1+192*(n:ℝ≥0∞))*complexExchangeEnergy (n+1) h :=
  ⟨pinSlice_card n h z hcard,pinSlice_l2 h z hl2,actualPinSliceEnergy n h z hcard hl2⟩

#print axioms pinSlice_card
#print axioms pinSlice_l2
#print axioms actualPinSliceContr
end
end ASEPTwoPin
