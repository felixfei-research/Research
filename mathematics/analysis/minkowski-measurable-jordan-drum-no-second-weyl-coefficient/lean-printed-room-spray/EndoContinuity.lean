import EndoSpectrum
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace EndoSpray

theorem rectCount_locally_constant {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : v ∉ Set.range (rectEigen a b)) :
    (fun x => (rectCount a b x : ℝ)) =ᶠ[𝓝 v] (fun _ => (rectCount a b v : ℝ)) := by
  classical
  let s := rectModes a b (v+1)
  have hV : ∀ᶠ x in 𝓝 v, x < v+1 := gt_mem_nhds (by linarith)
  have stable (w : ℕ × ℕ) : ∀ᶠ x in 𝓝 v, (rectEigen a b w ≤ x) ↔ (rectEigen a b w ≤ v) := by
    rcases lt_or_gt_of_ne (show rectEigen a b w ≠ v from fun h => hv ⟨w,h⟩) with h|h
    · exact (lt_mem_nhds h).mono fun x hx => iff_of_true hx.le h.le
    · exact (gt_mem_nhds h).mono fun x hx => iff_of_false (not_le.mpr hx) (not_le.mpr h)
  have hS : ∀ᶠ x in 𝓝 v, ∀ w ∈ s, (rectEigen a b w ≤ x) ↔ (rectEigen a b w ≤ v) := by
    exact (Filter.eventually_all_finset (I:=s)).mpr fun w _ => stable w
  filter_upwards [hV,hS] with x hx hS
  congr 1
  rw [← card_modes,← card_modes]
  apply congrArg Finset.card
  ext w
  simp only [mem_rectModes ha hb]
  by_cases h : w ∈ s
  · exact hS w h
  · have H : v+1 < rectEigen a b w := not_le.mp (mt (mem_rectModes ha hb w).mpr h)
    exact iff_of_false (not_le.mpr (hx.trans H)) (not_le.mpr (by linarith))

#print axioms rectCount_locally_constant
