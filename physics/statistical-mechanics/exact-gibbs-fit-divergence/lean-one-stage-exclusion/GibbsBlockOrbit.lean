import GibbsPhysical
open scoped BigOperators
open Filter Set MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ
def blockOrbit (f : A) : OrbitTerm where
  supp := Finset.range (k+1)
  nonempty := ⟨0,by simp⟩
  value := fun b => f (fun j => b ⟨j.val, Finset.mem_range.mpr j.isLt⟩)

theorem blockOrbit_cap_le (f : A) : (blockOrbit f).cap ≤ ‖f‖ := by
  classical
  unfold OrbitTerm.cap
  apply (Finset.sup'_le_iff _ _).mpr
  intro b _
  exact (by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm f _)

noncomputable def blockInteraction (f : A) : AbsInteraction := by
  classical
  let t := fun j : ℕ => if j=0 then blockOrbit f else blockOrbit (fun _ : Block k => 0)
  have hz : (blockOrbit (fun _ : Block k => (0:ℝ))).cap = 0 := by
    unfold OrbitTerm.cap
    simp [blockOrbit]
  have hn : ∀ j ≠ 0, (t j).normB = 0 := by
    intro j hj
    simp [t,hj,OrbitTerm.normB,hz]
  exact ⟨t, summable_of_ne_finset_zero (s:={0}) (by simpa using hn)⟩

theorem blockInteraction_circle (f : A) (n : ℕ) (u : Fin (n+k+1) → Bool) :
    (blockInteraction f).circle u = cyclicEnergy f u := by
  classical
  unfold AbsInteraction.circle
  rw [tsum_eq_single 0]
  · simp only [blockInteraction,if_pos rfl]
    unfold orbitCircleEnergy cyclicEnergy
    apply Finset.sum_congr rfl
    intro i _
    unfold blockOrbit sampleOrbit cyclicWindow
    apply congrArg f
    funext j
    apply congrArg u
    apply Fin.ext
    simp only [Fin.add_def,Fin.val_ofNat,Fin.val_mk]
    exact Nat.add_mod_mod _ _ _
  · intro j hj
    have ht : (blockInteraction f).term j = blockOrbit (fun _ : Block k => 0) := by
      unfold blockInteraction
      dsimp only
      rw [if_neg hj]
    rw [ht]
    simp [orbitCircleEnergy,blockOrbit]

theorem blockInteraction_norm (f : A) :
    (blockInteraction f).normB = ((k+1:ℕ):ℝ)*(blockOrbit f).cap := by
  classical
  have hz : (blockOrbit (fun _ : Block k => (0:ℝ))).cap = 0 := by
    unfold OrbitTerm.cap
    simp [blockOrbit]
  unfold AbsInteraction.normB
  rw [tsum_eq_single 0]
  · simp [blockInteraction,OrbitTerm.normB,blockOrbit]
  · intro j hj
    simp [blockInteraction,hj,OrbitTerm.normB,hz]
theorem blockInteraction_rare_norm_le :
    (blockInteraction (wholeWordPenalty (k:=k))).normB ≤ 1 := by
  rw [blockInteraction_norm]
  have hp : 0 < ((k+1:ℕ):ℝ) := by positivity
  have hcap : (blockOrbit (wholeWordPenalty (k:=k))).cap ≤ ((k+1:ℕ):ℝ)⁻¹ := by
    unfold OrbitTerm.cap
    apply (Finset.sup'_le_iff _ _).mpr
    intro b _
    dsimp [blockOrbit,wholeWordPenalty]
    split
    · exact (abs_of_nonneg (inv_nonneg.mpr hp.le)).le
    · rw [abs_zero]
      exact inv_nonneg.mpr hp.le
  calc
    _ ≤ ((k+1:ℕ):ℝ) * ((k+1:ℕ):ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hcap hp.le
    _ = _ := mul_inv_cancel₀ hp.ne'
theorem quotient_cyclic_local_flip (f : A) (n : ℕ) (u : Fin (n+k+1) → Bool) (i : Fin (n+k+1)) :
    |cyclicEnergy f (flip i u)-cyclicEnergy f u| ≤ 2*quotientNorm (blockInteraction f) := by
  simpa only [blockInteraction_circle] using
    exact_physical_quotient_controls_periodic_flip (blockInteraction f) u i
end GibbsFit.Binary
