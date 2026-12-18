import GibbsPairB1Bridge
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Logic.Equiv.Finset
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

def canonicalSupport (S : Finset ℕ) : Finset ℕ := insert 0 (S.image Nat.succ)
theorem canonicalSupport_nonempty (S : Finset ℕ) : (canonicalSupport S).Nonempty := ⟨0,by simp [canonicalSupport]⟩
def recoverSupport (S : Finset ℕ) : Finset ℕ := (S.erase 0).image Nat.pred
theorem recover_canonicalSupport (S : Finset ℕ) : recoverSupport (canonicalSupport S) = S := by
  ext i
  simp only [recoverSupport,canonicalSupport,Finset.mem_image,Finset.mem_erase,Finset.mem_insert]
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨l,hl,rfl⟩ := hj.2.resolve_left hj.1
    simpa using he ▸ hl
  · intro hi
    exact ⟨i+1,⟨by omega,Or.inr ⟨i,hi,rfl⟩⟩,by simp⟩
theorem canonical_recoverSupport (S : Finset ℕ) (h : 0∈S) : canonicalSupport (recoverSupport S) = S := by
  ext i
  simp only [canonicalSupport,recoverSupport,Finset.mem_insert,Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨j,⟨l,⟨hl,hlS⟩,rfl⟩,rfl⟩)
    · exact h
    · have he : l.pred.succ=l := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hl)
      rwa [he]
  · intro hi
    by_cases hi0 : i=0
    · exact Or.inl hi0
    · exact Or.inr ⟨i.pred,⟨i,⟨hi0,hi⟩,rfl⟩,Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hi0)⟩

abbrev B1Table (S : Finset ℕ) := Word (canonicalSupport S) → ℝ
abbrev CanonicalB1 := lp B1Table (1:ℝ≥0∞)

noncomputable def toCanonicalOrbit (D : CanonicalB1) (S : Finset ℕ) : OrbitTerm where
  supp := canonicalSupport S
  nonempty := canonicalSupport_nonempty S
  value := fun b => D S b / (canonicalSupport S).card

theorem canonicalOrbit_norm_eq (D : CanonicalB1) (S : Finset ℕ) :
    (toCanonicalOrbit D S).normB=‖D S‖ := by
  classical
  let K : ℝ := (canonicalSupport S).card
  have hK : 0<K := by dsimp [K]; exact_mod_cast Finset.card_pos.mpr (canonicalSupport_nonempty S)
  unfold OrbitTerm.normB OrbitTerm.cap
  change K*(Finset.univ.sup' Finset.univ_nonempty (fun b : Word (canonicalSupport S)=>|D S b / K|))=‖D S‖
  have he : (Finset.univ.sup' Finset.univ_nonempty (fun b : Word (canonicalSupport S)=>|D S b / K|))=‖D S‖/K := by
    apply le_antisymm
    · apply (Finset.sup'_le_iff _ _).mpr
      intro b _
      rw [abs_div,abs_of_nonneg hK.le]
      exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (D S) b) hK.le
    · apply (div_le_iff₀ hK).mpr
      have hN : 0≤Finset.univ.sup' Finset.univ_nonempty (fun b : Word (canonicalSupport S)=>|D S b/K|) :=
        (abs_nonneg _).trans (Finset.le_sup' (fun b : Word (canonicalSupport S)=>|D S b/K|)
          (Finset.mem_univ (fun _=>false)))
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hN hK.le)).mpr
      intro b
      have hM := Finset.le_sup' (f:=fun b : Word (canonicalSupport S)=>|D S b/K|) (Finset.mem_univ b)
      rw [abs_div,abs_of_nonneg hK.le,div_le_iff₀ hK] at hM
      simpa [Real.norm_eq_abs,mul_comm] using hM
  rw [he]
  field_simp

theorem canonicalB1_norm_summable (D : CanonicalB1) :
    Summable (fun S=>‖D S‖) := by
  have h := (lp.memℓp D).summable (p:=1) (by simp)
  simpa using h

set_option maxHeartbeats 800000 in
noncomputable def canonicalB1_to_interaction (D : CanonicalB1) : AbsInteraction where
  term := fun n=>toCanonicalOrbit D ((Denumerable.eqv (Finset ℕ)).symm n)
  summable_norm := by
    let e := (Denumerable.eqv (Finset ℕ)).symm
    change Summable (fun n=>(toCanonicalOrbit D (e n)).normB)
    simp only [canonicalOrbit_norm_eq]
    exact (e.summable_iff (f:=fun S=>‖D S‖)).mpr (canonicalB1_norm_summable D)

theorem canonicalB1_norm_exact (D : CanonicalB1) :
    (canonicalB1_to_interaction D).normB=‖D‖ := by
  unfold AbsInteraction.normB
  simp only [canonicalB1_to_interaction,canonicalOrbit_norm_eq]
  calc
    _ = ∑' S : Finset ℕ, ‖D S‖ := (Denumerable.eqv (Finset ℕ)).symm.tsum_eq (fun S=>‖D S‖)
    _ = _ := by simpa using (lp.norm_eq_tsum_rpow (p:=1) (by simp) D).symm
#print axioms canonicalB1_norm_exact
end GibbsFit.Binary

