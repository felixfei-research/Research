import ASEPActualTranslationCrossBound
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def shiftedPForm (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : ℂ :=
  ∑ B∈S,star (g B)*(f (successorCloud (tyCloud B))-f (tyCloud B))

def rForm (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : ℂ :=
  shiftedPForm f g S-star (shiftedPForm g f S)

theorem shiftedPForm_reindex (f g:Finset Site→ℂ) (S T:Finset (Finset Site))
    (hsub:S.image tyCloud⊆T) (hg:∀ B∉S,g B=0) :
    shiftedPForm f g S=formP f (fun B=>g (tyInvCloud B)) T := by
  classical
  unfold shiftedPForm formP
  rw [←Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · simp [tyInvCloud_tyCloud]
    · exact fun _ _ _ _ h=>tyCloudEquiv.injective h
  · intro B _ hB
    have h:tyInvCloud B∉S:=fun h=>hB (Finset.mem_image.mpr ⟨tyInvCloud B,h,tyCloud_tyInvCloud B⟩)
    simp [hg _ h]

theorem rForm_decomp (f g:Finset Site→ℂ) (S T:Finset (Finset Site))
    (hsub:S.image tyCloud⊆T) (hf:∀ B∉S,f B=0) (hg:∀ B∉S,g B=0) :
    rForm f g S=formPSkew f g T+crossForm f g T-star (crossForm g f T) := by
  unfold rForm formPSkew crossForm
  rw [shiftedPForm_reindex f g S T hsub hg,shiftedPForm_reindex g f S T hsub hf]
  have he (a b:Finset Site→ℂ):formP a (fun B=>b (tyInvCloud B)) T =
      formP a b T+formP a (fun B=>b (tyInvCloud B)-b B) T:=by
    unfold formP
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro B _
    rw [star_sub];ring
  rw [he f g,he g f,star_add];ring

theorem actualTranslationConveyorSkew (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀ C∈S,C.card=n) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    ENNReal.ofReal (‖rForm f g S‖^2)≤
      3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)+2*(n:ℝ≥0∞)^2)*complexExchangeEnergy n g*complexExchangeEnergy n f := by
  classical
  let T:=S∪S.image tyCloud
  have hT : ∀ B∈T,B.card=n:=by
    intro B hB
    rcases Finset.mem_union.mp hB with h|h
    · exact hc B h
    · obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp h
      rw [tyCloud_card];exact hc C hC
  have hfT:∀ B∉T,f B=0:=fun B h=>hf B (fun hB=>h (Finset.mem_union_left _ hB))
  have hgT:∀ B∉T,g B=0:=fun B h=>hg B (fun hB=>h (Finset.mem_union_left _ hB))
  have hi:S.image tyCloud⊆T:=Finset.subset_union_right
  rw [rForm_decomp f g S T hi hf hg,sub_eq_add_neg]
  have ha:=actualConveyorRowSkewSector n f g T hT hfT hgT
  have hb:=actualTranslationConveyorCross n f g T hT
  have hd:=actualTranslationConveyorCross n g f T hT
  have hrowF:=rows_le_global_energy n f
  have hrowG:=rows_le_global_energy n g
  have ha':ENNReal.ofReal (‖formPSkew f g T‖^2)≤3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*complexExchangeEnergy n g*complexExchangeEnergy n f:=
    ha.trans (mul_le_mul' (mul_le_mul_left' hrowG _) hrowF)
  have hb':ENNReal.ofReal (‖crossForm f g T‖^2)≤(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f:=
    hb.trans (mul_le_mul_left' hrowF _)
  have hd':ENNReal.ofReal (‖crossForm g f T‖^2)≤(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g:=
    hd.trans (mul_le_mul_left' hrowG _)
  have hh:=ENNReal.ofReal_le_ofReal (threeTermNormSq (formPSkew f g T) (crossForm f g T) (-star (crossForm g f T)))
  simp only [norm_neg,norm_star] at hh
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hh
  have h3:ENNReal.ofReal (3:ℝ)=3:=by norm_num
  rw [h3] at hh
  apply hh.trans
  calc
    _ ≤ 3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*complexExchangeEnergy n g*complexExchangeEnergy n f+(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f+(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g):=mul_le_mul_left' (add_le_add (add_le_add ha' hb') hd') _
    _ = _ := by ring

theorem actualTranslationConveyorSkewLinear (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀ C∈S,C.card=n) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    ENNReal.ofReal (‖rForm f g S‖^2)≤
      (3*(3*(2+(4608:ℝ≥0∞)^2)+2))*(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f := by
  by_cases hn:n=0
  · subst n
    have hh (a b:Finset Site→ℂ):shiftedPForm a b S=0:=by
      unfold shiftedPForm
      apply Finset.sum_eq_zero
      intro B hB
      have h : B=∅:=Finset.card_eq_zero.mp (hc B hB)
      subst B
      simp [tyCloud,successorCloud]
    simp [rForm,hh]
  · have h1 : (1:ℝ≥0∞)≤(n:ℝ≥0∞):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h2:(1:ℝ≥0∞)≤(n:ℝ≥0∞)^2:=by
      simpa only [pow_two,one_mul] using mul_le_mul' h1 h1
    have hC:(4608:ℝ≥0∞)^2≤(4608:ℝ≥0∞)^2*(n:ℝ≥0∞)^2:=by
      simpa only [mul_one] using mul_le_mul_left' h2 ((4608:ℝ≥0∞)^2)
    refine (actualTranslationConveyorSkew n f g S hc hf hg).trans ?_
    apply mul_le_mul' _ le_rfl
    apply mul_le_mul' _ le_rfl
    calc
      _ ≤ 3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2*(n:ℝ≥0∞)^2)+2*(n:ℝ≥0∞)^2) :=
        mul_le_mul_left' (add_le_add (mul_le_mul_left' (add_le_add le_rfl hC) _) le_rfl) _
      _ = _ := by ring

#print axioms actualTranslationConveyorSkewLinear
#print axioms shiftedPForm_reindex
#print axioms rForm_decomp
#print axioms actualTranslationConveyorSkew
end
end ASEPTwoPin
