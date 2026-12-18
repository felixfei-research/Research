import CHKFiniteCell
open Finset Set
open scoped ENNReal
namespace CHKClock
variable {V : Type*} [Fintype V]

theorem green_nonnegative (w : V→V→ℝ) (hw : ∀ i j,0≤w i j) (u : V→ℝ) :
    0≤greenEnergy w u u := by
  unfold greenEnergy
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  rw [mul_assoc,←pow_two]
  exact mul_nonneg (hw _ _) (sq_nonneg _)

theorem energy_sum_expansion (w : V→V→ℝ) (u z : V→ℝ) :
    greenEnergy w (u+z) (u+z)= greenEnergy w u u + greenEnergy w z z + 2*greenEnergy w u z := by
  unfold greenEnergy
  have h : (∑ i,∑ j,w i j*((u+z) i-(u+z) j)*((u+z) i-(u+z) j)) =
      (∑ i,∑ j,(w i j*(u i-u j)*(u i-u j)+w i j*(z i-z j)*(z i-z j)
        +2*(w i j*(u i-u j)*(z i-z j)))) := by
    refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>?_))
    rw [Pi.add_apply,Pi.add_apply]
    ring
  rw [h]
  simp_rw [sum_add_distrib,←mul_sum]
  ring

theorem equilibrium_minimizes (w : V→V→ℝ) (hs : ∀ i j,w i j=w j i)
    (hw : ∀ i j,0≤w i j) (boundary : Set V) {u f : V→ℝ}
    (hB : ∀ v∈boundary,f v=u v) (hHar : ∀ v∉boundary,charge w u v=0) :
    greenEnergy w u u≤greenEnergy w f f := by
  let z := f-u
  have hz : greenEnergy w u z=0 := by
    rw [green_eq_charge w hs]
    apply sum_eq_zero
    intro i _
    by_cases hi : i∈boundary
    · simp [z,hB i hi]
    · simp [hHar i hi]
  have hf : u+z=f := by funext i; simp [z]
  rw [←hf,energy_sum_expansion,hz]
  linarith [green_nonnegative w hw z]

theorem capacity_attained_at_equilibrium {d l : ℕ} {R : ℝ} {u : ConeNode d→ℝ}
    (hu : grounded R u) (hHar : ∀ v : CellVertex d l, v.val≠0 → radialSq v.val<R^2 →
      charge unitCellWeight (u ∘ Subtype.val) v=0) :
    cellCapacity d l R=ENNReal.ofReal (greenEnergy (@unitCellWeight d l)
      (u ∘ Subtype.val) (u ∘ Subtype.val)) := by
  unfold cellCapacity
  apply le_antisymm
  · simpa only [cellEnergy_eq_finite] using
      (iInf_le (fun v : {f : ConeNode d→ℝ // grounded R f}=>cellEnergy l v.val) ⟨u,hu⟩)
  · apply le_iInf
    intro f
    rw [cellEnergy_eq_finite]
    apply ENNReal.ofReal_le_ofReal
    refine equilibrium_minimizes _ unitCellWeight_symm (fun i j=>by
      unfold unitCellWeight; split <;> norm_num)
      {v : CellVertex d l | v.val=0 ∨ R^2≤radialSq v.val} ?_ ?_
    · intro v hv
      change v.val=0 ∨ R^2≤radialSq v.val at hv
      rcases hv with h|h
      · simp [h,f.property.1,hu.1]
      · simp [f.property.2 _ h,hu.2 _ h]
    · intro v hv
      exact hHar v (fun h => hv (Or.inl h)) (lt_of_not_ge (fun h => hv (Or.inr h)))

theorem weighted_energy {d l : ℕ} (u : CellVertex d l→ℝ) (c : ℝ) :
    greenEnergy (fun v w=>c*unitCellWeight v w) u u=c*greenEnergy unitCellWeight u u := by
  unfold greenEnergy
  simp_rw [mul_assoc,←Finset.mul_sum]
  ring

end CHKClock
