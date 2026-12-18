import GibbsOriginalStageTail
open scoped BigOperators
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

set_option maxHeartbeats 800000 in
noncomputable def AbsInteraction.merge (D E : AbsInteraction) : AbsInteraction where
  term := Sum.elim D.term E.term ∘ Equiv.natSumNatEquivNat.symm
  summable_norm := by
    let f : ℕ⊕ℕ → ℝ := fun i => (Sum.elim D.term E.term i).normB
    have hD : Summable (f ∘ Sum.inl) := D.summable_norm
    have hE : Summable (f ∘ Sum.inr) := E.summable_norm
    change Summable (f ∘ Equiv.natSumNatEquivNat.symm)
    have hh : Summable f := (hD.hasSum.sum hE.hasSum).summable
    exact (Equiv.natSumNatEquivNat.symm.summable_iff).mpr hh

theorem AbsInteraction.merge_norm (D E : AbsInteraction) :
    (D.merge E).normB=D.normB+E.normB := by
  let f : ℕ⊕ℕ → ℝ := fun i => (Sum.elim D.term E.term i).normB
  calc
    _ = ∑' i, f i := Equiv.natSumNatEquivNat.symm.tsum_eq f
    _ = _ := tsum_sum (f:=f) D.summable_norm E.summable_norm

theorem AbsInteraction.merge_density (D E : AbsInteraction) (x : Configuration) :
    (D.merge E).density x=D.density x+E.density x := by
  let f : ℕ⊕ℕ → ℝ := fun i=>orbitLocal (Sum.elim D.term E.term i) x
  calc
    _ = ∑' i,f i := Equiv.natSumNatEquivNat.symm.tsum_eq f
    _ = _ := tsum_sum (f:=f) (D.summable_density x) (E.summable_density x)

theorem AbsInteraction.density_bound (D : AbsInteraction) (x : Configuration) :
    ‖D.density x‖≤D.normB := by
  unfold AbsInteraction.density AbsInteraction.normB
  have hb (i : ℕ) : ‖orbitLocal (D.term i) x‖≤(D.term i).normB := by
    rw [Real.norm_eq_abs]
    exact ((D.term i).le_cap _).trans (D.term i).cap_le_normB
  have h := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hb D.summable_norm
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum hb D.summable_norm)

theorem AbsInteraction.density_integrable (D : AbsInteraction) (ν : Measure Configuration)
    [IsProbabilityMeasure ν] : Integrable D.density ν :=
  Integrable.of_bound D.density_measurable.aestronglyMeasurable D.normB
    (Eventually.of_forall (D.density_bound))

theorem PhysicallyEquivalent.refl (D : AbsInteraction) : PhysicallyEquivalent D D :=
  ⟨0,fun _ _ _=>sub_self _⟩
theorem PhysicallyEquivalent.trans {D E F : AbsInteraction}
    (h₁ : PhysicallyEquivalent D E) (h₂ : PhysicallyEquivalent E F) : PhysicallyEquivalent D F := by
  obtain ⟨c,hc⟩ := h₁
  obtain ⟨d,hd⟩ := h₂
  refine ⟨c+d,?_⟩
  intro ν _ hs
  linarith [hc ν hs,hd ν hs]
theorem PhysicallyEquivalent.merge {D E F G : AbsInteraction}
    (h₁ : PhysicallyEquivalent D F) (h₂ : PhysicallyEquivalent E G) :
    PhysicallyEquivalent (D.merge E) (F.merge G) := by
  obtain ⟨c,hc⟩ := h₁
  obtain ⟨d,hd⟩ := h₂
  refine ⟨c+d,?_⟩
  intro ν _ hs
  simp_rw [AbsInteraction.merge_density]
  rw [integral_add (D.density_integrable _) (E.density_integrable _),
      integral_add (F.density_integrable _) (G.density_integrable _)]
  linarith [hc ν hs,hd ν hs]

theorem quotientNorm_le_normB_of_equivalent (D E : AbsInteraction)
    (h : PhysicallyEquivalent D E) : quotientNorm D≤E.normB := by
  unfold quotientNorm
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    exact tsum_nonneg (fun r => (F.term r).normB_nonneg)
  · exact ⟨E,h,rfl⟩

theorem exact_quotient_norm_triangle_with_merge (Z D E : AbsInteraction)
    (h : PhysicallyEquivalent Z (D.merge E)) : quotientNorm Z ≤ quotientNorm D+quotientNorm E := by
  by_contra! hn
  let δ := (quotientNorm Z-quotientNorm D-quotientNorm E)/4
  have hd : 0<δ := by dsimp [δ]; linarith
  have approx (Y : AbsInteraction) : ∃ F, PhysicallyEquivalent Y F ∧ F.normB<quotientNorm Y+δ := by
    have hY : quotientNorm Y < quotientNorm Y+δ := by linarith
    unfold quotientNorm at hY
    have hS : {b : ℝ | ∃ A, PhysicallyEquivalent Y A ∧ b = A.normB}.Nonempty :=
      ⟨Y.normB,Y,PhysicallyEquivalent.refl Y,rfl⟩
    obtain ⟨_,⟨F,hF,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hS hY
    exact ⟨F,hF,hlt⟩
  obtain ⟨F,hF,hfl⟩ := approx D
  obtain ⟨G,hG,hgl⟩ := approx E
  have hZ := quotientNorm_le_normB_of_equivalent Z (F.merge G) (h.trans (hF.merge hG))
  rw [AbsInteraction.merge_norm] at hZ
  dsimp [δ] at hfl hgl
  linarith
#print axioms exact_quotient_norm_triangle_with_merge
end GibbsFit.Binary

