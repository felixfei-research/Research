import GinibreEdgeMaxAiryInput

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical

/-- Generic finite encoding: a highest occupied class, with a good member, is visible
from void events alone. Within a mixed class a chosen maximizing point may differ. -/
def edgeTopBinGood {I : Type*} (bidx : I → ℕ) (good : I → Prop) : Prop :=
  ∃ b : ℕ, (∃ i, bidx i = b ∧ good i) ∧ ∀ i, bidx i ≤ b

def edgeMixedBin {I : Type*} (bidx : I → ℕ) (good : I → Prop) : Prop :=
  ∃ i j, bidx i = bidx j ∧ good i ∧ ¬good j

theorem edgeTopBinGood_sandwich {I : Type*} (bidx : I → ℕ) (good : I → Prop) (j : I)
    (hj : ∀ i, bidx i ≤ bidx j) :
    (good j → edgeTopBinGood bidx good) ∧
      (edgeTopBinGood bidx good → good j ∨ edgeMixedBin bidx good) := by
  constructor
  · intro h
    exact ⟨bidx j,⟨j,rfl,h⟩,hj⟩
  · rintro ⟨b,⟨i,hi,hig⟩,hb⟩
    by_cases hg : good j
    · exact Or.inl hg
    · exact Or.inr ⟨i,j,le_antisymm (hj i) (by rw [hi]; exact hb j),hig,hg⟩

/-- A single class contributes the difference of two void indicators:
no above-class point, minus no above-class or good same-class point. -/
theorem edgeTopBin_indicator_void_difference {I : Type*} (bidx : I → ℕ)
    (good : I → Prop) (b : ℕ) :
    (if ((∃ i, bidx i = b ∧ good i) ∧ ∀ i, bidx i ≤ b) then (1:ℝ) else 0) =
      (if (∀ i, bidx i ≤ b) then 1 else 0) -
      (if (∀ i, bidx i ≤ b ∧ ¬(bidx i = b ∧ good i)) then 1 else 0) := by
  classical
  by_cases ha : ∀ i, bidx i ≤ b
  · by_cases hg : ∃ i, bidx i = b ∧ good i
    · have hz : ¬(∀ i, bidx i ≤ b ∧ ¬(bidx i = b ∧ good i)) := by
        rintro h
        obtain ⟨i,hi⟩ := hg
        exact (h i).2 hi
      rw [if_pos ⟨hg,ha⟩,if_pos ha,if_neg hz,sub_zero]
    · have hh : ∀ i, bidx i ≤ b ∧ ¬(bidx i = b ∧ good i) :=
        fun i => ⟨ha i,fun hi => hg ⟨i,hi⟩⟩
      rw [if_neg (fun h => hg h.1),if_pos ha,if_pos hh,sub_self]
  · have hz : ¬(∀ i, bidx i ≤ b ∧ ¬(bidx i = b ∧ good i)) := fun h => ha (fun i => (h i).1)
    rw [if_neg (fun h => ha h.2),if_neg ha,if_neg hz,sub_zero]

/-- Mixed occupancy of a bin is a four-void inclusion–exclusion identity. -/
theorem edgeMixedBin_indicator_void_difference {I : Type*} (bidx : I → ℕ)
    (good : I → Prop) (b : ℕ) :
    (if ((∃ i, bidx i = b ∧ good i) ∧ (∃ i, bidx i = b ∧ ¬good i)) then (1:ℝ) else 0) =
      1 -
      (if (∀ i, ¬(bidx i = b ∧ good i)) then 1 else 0) -
      (if (∀ i, ¬(bidx i = b ∧ ¬good i)) then 1 else 0) +
      (if (∀ i, bidx i ≠ b) then 1 else 0) := by
  classical
  have h : (∀ i, bidx i ≠ b) ↔
      (∀ i, ¬(bidx i = b ∧ good i)) ∧ (∀ i, ¬(bidx i = b ∧ ¬good i)) := by
    constructor
    · intro hn
      exact ⟨fun i hi => hn i hi.1,fun i hi => hn i hi.1⟩
    · rintro ⟨h₁,h₂⟩ i hi
      by_cases hx : good i
      · exact h₁ i ⟨hi,hx⟩
      · exact h₂ i ⟨hi,hx⟩
  have he : (if (∀ i, bidx i ≠ b) then (1:ℝ) else 0) =
      (if (∀ i, ¬(bidx i = b ∧ good i)) ∧ (∀ i, ¬(bidx i = b ∧ ¬good i)) then 1 else 0) := by
    by_cases H : ∀ i, bidx i ≠ b
    · rw [if_pos H,if_pos (h.1 H)]
    · rw [if_neg H,if_neg (fun h' => H (h.2 h'))]
  rw [he]
  simp only [←not_exists]
  by_cases h₁ : ∃ i, bidx i = b ∧ good i <;>
    by_cases h₂ : ∃ i, bidx i = b ∧ ¬good i <;> norm_num [h₁,h₂]

/-- If bins have small diameter, any fixed finite distinct sample eventually
has no collisions, with no probabilistic regularity assumption. -/
theorem edgeFinite_distinct_eventually_noCollision {I : Type*} [Fintype I]
    (v : I → ℝ) (hv : Function.Injective v) (bidx : ℕ → I → ℕ)
    (hsmall : ∀ m i j, bidx m i = bidx m j → |v i-v j| ≤ (1:ℝ)/(m+1)) :
    ∀ᶠ m in (atTop : Filter ℕ), Function.Injective (bidx m) := by
  classical
  have hlim : Tendsto (fun m : ℕ => (1:ℝ)/(m+1)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h (i j : I) : ∀ᶠ m in (atTop : Filter ℕ), bidx m i = bidx m j → i=j := by
    by_cases hj : i=j
    · exact Eventually.of_forall (fun _ _ => hj)
    have hd : 0 < |v i-v j| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hj (hv h)))
    filter_upwards [hlim.eventually (Iio_mem_nhds hd)] with m hm hbidx
    exact ((not_le_of_gt hm) (hsmall m i j hbidx)).elim
  have hA : ∀ᶠ m in (atTop : Filter ℕ), ∀ i j : I, bidx m i = bidx m j → i=j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    exact h i
  exact hA

#print axioms edgeTopBinGood_sandwich
#print axioms edgeTopBin_indicator_void_difference
#print axioms edgeMixedBin_indicator_void_difference
#print axioms edgeFinite_distinct_eventually_noCollision
end
end GinibreWall
