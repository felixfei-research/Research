import ASEPActualVerticalTranslationEnergy
import ASEPActualConveyorFullRowSkew
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def tyInvCloud (B:Finset Site) : Finset Site := B.map tyEquiv.symm.toEmbedding

theorem tyInvCloud_tyCloud (B:Finset Site) : tyInvCloud (tyCloud B)=B := by
  ext p;unfold tyInvCloud tyCloud
  constructor
  · intro h;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp h
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hq
    simpa using hr
  · intro hp;exact Finset.mem_map.mpr ⟨tyEquiv p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,by simp⟩

theorem tyCloud_tyInvCloud (B:Finset Site) : tyCloud (tyInvCloud B)=B:=by
  ext p;unfold tyInvCloud tyCloud
  constructor
  · intro h;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp h
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp hq
    simpa using hr
  · intro hp;exact Finset.mem_map.mpr ⟨tyEquiv.symm p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,by simp⟩

theorem tyCloud_card (B:Finset Site) : (tyCloud B).card=B.card:=by simp [tyCloud]
theorem tyInvCloud_card (B:Finset Site) : (tyInvCloud B).card=B.card:=by simp [tyInvCloud]

def tyCloudEquiv : Finset Site≃Finset Site := ⟨tyCloud,tyInvCloud,tyInvCloud_tyCloud,tyCloud_tyInvCloud⟩

def vInvShiftMass (n:ℕ) (f:Finset Site→ℂ) : ℝ≥0∞ :=
  ∑' B:Finset Site,if B.card=n then ENNReal.ofReal (‖f (tyInvCloud B)-f B‖^2) else 0

theorem vInvShift_mass_eq (n:ℕ) (f:Finset Site→ℂ) : vInvShiftMass n f=vShiftMass n f := by
  unfold vInvShiftMass vShiftMass
  rw [←Equiv.tsum_eq tyCloudEquiv]
  apply tsum_congr;intro B
  change (if (tyCloud B).card=n then ENNReal.ofReal (‖f (tyInvCloud (tyCloud B))-f (tyCloud B)‖^2) else 0)=_
  rw [tyCloud_card,tyInvCloud_tyCloud,norm_sub_rev]

theorem actualInverseVerticalEnergy (n:ℕ) (f:Finset Site→ℂ) : vInvShiftMass n f≤(n:ℝ≥0∞)*complexExchangeEnergy n f :=
  (vInvShift_mass_eq n f).le.trans (actualVerticalTranslationEnergy n f)

def crossForm (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : ℂ := formP f (fun B=>g (tyInvCloud B)-g B) S

theorem actualTranslationConveyorCross (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hc:∀ B∈S,B.card=n) :
    ENNReal.ofReal (‖crossForm f g S‖^2)≤(n:ℝ≥0∞)^2*complexExchangeEnergy n g*conveyorRowsEnergy n f := by
  unfold crossForm formP
  have hh:=norm_sum_le S (fun B=>star (g (tyInvCloud B)-g B)*(f (successorCloud B)-f B))
  simp only [norm_mul,norm_star] at hh
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq S (fun B=>‖g (tyInvCloud B)-g B‖) (fun B=>‖f (successorCloud B)-f B‖)
  have hh':‖∑ B∈S,star (g (tyInvCloud B)-g B)*(f (successorCloud B)-f B)‖^2≤
      (∑ B∈S,‖g (tyInvCloud B)-g B‖^2)*(∑ B∈S,‖f (successorCloud B)-f B‖^2) :=
    ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh).trans hcs
  have he:=ENNReal.ofReal_le_ofReal hh'
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _=>sq_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at he
  have hg : (∑ B∈S,ENNReal.ofReal (‖g (tyInvCloud B)-g B‖^2))≤vInvShiftMass n g:=by
    unfold vInvShiftMass
    apply le_trans _ (ENNReal.sum_le_tsum S)
    apply Finset.sum_le_sum;intro B hB;simp [hc B hB]
  have hf : (∑ B∈S,ENNReal.ofReal (‖f (successorCloud B)-f B‖^2))≤shiftNormSq n f:=by
    unfold shiftNormSq
    apply le_trans _ (ENNReal.sum_le_tsum S)
    apply Finset.sum_le_sum;intro B hB;simp [hc B hB]
  apply he.trans
  calc
    _ ≤ vInvShiftMass n g*shiftNormSq n f := mul_le_mul' hg hf
    _ ≤ ((n:ℝ≥0∞)*complexExchangeEnergy n g)*((n:ℝ≥0∞)*conveyorRowsEnergy n f) :=
      mul_le_mul' (actualInverseVerticalEnergy n g) (actualConveyorRowsShiftEnergy n f)
    _ = _ := by ring

#print axioms vInvShift_mass_eq
#print axioms actualTranslationConveyorCross
end
end ASEPTwoPin
