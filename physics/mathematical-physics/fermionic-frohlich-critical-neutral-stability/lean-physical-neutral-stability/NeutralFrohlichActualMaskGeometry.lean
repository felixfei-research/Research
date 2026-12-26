import NeutralFrohlichActualAllAnchorCounts

/-! Literal finite-mask identification of the physical Voronoi inverse-square
fields with the Bernoulli partition weights. The harmless inverse zero
convention is never used for distinct physical labels: all comparisons
below are made only on collision-free configurations. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def maskedAnchorPositions {n : ℕ} (x : ι → PhysSpace) (σ : Mask ι)
    (e : Fin n ≃ {j // j ∈ anchorSet σ}) : Fin n → PhysSpace :=
  fun j => x (e j).1

omit [DecidableEq ι] in
theorem maskedAnchorPositions_injective {n : ℕ} (x : ι → PhysSpace)
    (hx : Function.Injective x) (σ : Mask ι)
    (e : Fin n ≃ {j // j ∈ anchorSet σ}) :
    Function.Injective (maskedAnchorPositions x σ e) :=
  fun _ _ h => e.injective (Subtype.ext (hx h))

theorem masked_probe_nearest_weight {n : ℕ} (x : ι → PhysSpace)
    (hx : Function.Injective x) (σ : Mask ι)
    (e : Fin n ≃ {j // j ∈ anchorSet σ}) (i : ι) (hi : σ i = false) :
    nearestAnchorWeight (maskedAnchorPositions x σ e) (x i) =
      (nearestPenalty (reciprocalSquareWeights x) (anchorSet σ) i : ℝ) := by
  classical
  let a := maskedAnchorPositions x σ e
  have hiA : i ∉ anchorSet σ := by simp [anchorSet,hi]
  by_cases hn : n=0
  · subst n
    have hA : anchorSet σ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact Fin.elim0 (e.symm ⟨j,hj⟩)
    simp [nearestAnchorWeight,nearestPenalty,hA]
  · letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨k,hk⟩ := actual_voronoi_cover a (x i)
    rw [nearest_anchor_weight_at_cell a k (x i) hk]
    have hki : (e k).1 ≠ i := fun h => hiA (h ▸ (e k).2)
    have hpos : 0 < dist (x i) (a k) := by
      exact dist_pos.mpr (fun h => hki (hx h).symm)
    apply le_antisymm
    · have hmem : (e k).1 ∈ (anchorSet σ).erase i :=
        Finset.mem_erase.mpr ⟨hki,(e k).2⟩
      have h := Finset.le_sup (f := reciprocalSquareWeights x i) hmem
      exact NNReal.coe_le_coe.mpr h
    · have hnn : nearestPenalty (reciprocalSquareWeights x) (anchorSet σ) i ≤
          (⟨(dist (x i) (a k))⁻¹^2,sq_nonneg _⟩ : ℝ≥0) := by
        apply Finset.sup_le
        intro j hj
        let l := e.symm ⟨j,(Finset.mem_erase.mp hj).2⟩
        have hl : a l = x j := by simp [a,maskedAnchorPositions,l]
        have hmin := hk.1 l
        rw [hl] at hmin
        change (dist (x i) (x j))⁻¹^2 ≤ (dist (x i) (a k))⁻¹^2
        exact pow_le_pow_left₀ (inv_nonneg.mpr dist_nonneg)
          (by simpa only [one_div] using one_div_le_one_div_of_le hpos hmin) 2
      exact NNReal.coe_le_coe.mpr hnn

theorem masked_anchor_full_weight {n : ℕ} (x : ι → PhysSpace) (σ : Mask ι)
    (e : Fin n ≃ {j // j ∈ anchorSet σ}) (k : Fin n) :
    nearestPenalty (reciprocalSquareWeights x) (anchorSet σ) (e k).1 =
      fullPenalty (reciprocalSquareWeights (maskedAnchorPositions x σ e)) k := by
  classical
  unfold nearestPenalty fullPenalty nearestPenalty
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    let l := e.symm ⟨j,(Finset.mem_erase.mp hj).2⟩
    have hl : (e l).1=j := by simp [l]
    have hlk : l≠k := fun h => (Finset.mem_erase.mp hj).1 (by rw [h] at hl; exact hl.symm)
    have h := Finset.le_sup (f := reciprocalSquareWeights (maskedAnchorPositions x σ e) k)
      (Finset.mem_erase.mpr ⟨hlk,Finset.mem_univ l⟩)
    have hEq : reciprocalSquareWeights x (e k).1 j =
        reciprocalSquareWeights (maskedAnchorPositions x σ e) k l := by
      apply NNReal.eq
      simp [reciprocalSquareWeights,maskedAnchorPositions,hl]
    rw [hEq]
    exact h
  · apply Finset.sup_le
    intro l hl
    have hlk := (Finset.mem_erase.mp hl).1
    have hne : (e l).1≠(e k).1 := fun h => hlk (e.injective (Subtype.ext h))
    have h := Finset.le_sup (f := reciprocalSquareWeights x (e k).1)
      (Finset.mem_erase.mpr ⟨hne,(e l).2⟩)
    exact h

theorem masked_probePenalty_eq {n : ℕ} (x : ι → PhysSpace) (hx : Function.Injective x)
    (σ : Mask ι) (e : Fin n ≃ {j // j ∈ anchorSet σ}) :
    probePenalty (reciprocalSquareWeights x) σ =
      ∑ i, if σ i=false then nearestAnchorWeight (maskedAnchorPositions x σ e) (x i) else 0 := by
  unfold probePenalty probeContribution
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · exact (masked_probe_nearest_weight x hx σ e i hi).symm
  · rfl

theorem masked_anchorPenalty_eq {n : ℕ} (x : ι → PhysSpace) (hx : Function.Injective x)
    (σ : Mask ι) (e : Fin n ≃ {j // j ∈ anchorSet σ}) :
    anchorPenalty (reciprocalSquareWeights x) σ =
      allAnchorInversePenalty (maskedAnchorPositions x σ e) := by
  classical
  let a := maskedAnchorPositions x σ e
  have hsum : anchorPenalty (reciprocalSquareWeights x) σ =
      ∑ k : Fin n, (fullPenalty (reciprocalSquareWeights a) k : ℝ) := by
    unfold anchorPenalty anchorContribution
    rw [← Finset.sum_filter]
    change (∑ i ∈ anchorSet σ, (nearestPenalty (reciprocalSquareWeights x) (anchorSet σ) i : ℝ)) = _
    let f : ι → ℝ := fun i => nearestPenalty (reciprocalSquareWeights x) (anchorSet σ) i
    calc
      _ = ∑ j : {j // j ∈ anchorSet σ}, f j.1 :=
        (Finset.sum_subtype (anchorSet σ) (fun i => Iff.rfl) f)
      _ = ∑ k : Fin n, f (e k).1 := (e.sum_comp (fun j => f j.1)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun z : ℝ≥0 => (z:ℝ)) (masked_anchor_full_weight x σ e k)
  rw [hsum]
  unfold allAnchorInversePenalty
  split_ifs with hn
  · letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact Finset.sum_congr rfl fun k _ =>
      real_fullPenalty_eq_actual_nearest a (maskedAnchorPositions_injective x hx σ e) k
  · have hh : n=0∨n=1 := by omega
    rcases hh with rfl|rfl
    · simp
    · simp [fullPenalty,nearestPenalty,Finset.univ_unique]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.maskedAnchorPositions_injective
#print axioms NeutralFrohlichGram.masked_probe_nearest_weight
#print axioms NeutralFrohlichGram.masked_anchor_full_weight
#print axioms NeutralFrohlichGram.masked_probePenalty_eq
#print axioms NeutralFrohlichGram.masked_anchorPenalty_eq

