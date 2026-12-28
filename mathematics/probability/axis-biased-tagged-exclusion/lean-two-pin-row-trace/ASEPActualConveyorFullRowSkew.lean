import ASEPActualPlaquetteTelescoping
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def formP (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : ℂ := ∑ B∈S,star (g B)*(f (successorCloud B)-f B)

def formPSkew (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : ℂ := formP f g S-star (formP g f S)

theorem actualJSkewSector (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀ C∈S,C.card=n) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    ENNReal.ofReal (‖formJ f g S-star (formJ g f S)‖^2)≤(4608:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f := by
  rw [actualJSkewPlaquetteIdentity f g S hf hg]
  exact actualFinitePlaquetteUnionSector n f g _ S hc hf hg

theorem threeTermNormSq (a b c:ℂ) : ‖a+b+c‖^2≤3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  have hn:‖a+b+c‖≤‖a‖+‖b‖+‖c‖:=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  apply ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn).trans
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

/-- Actual unrestricted P−P* row-sector comparison for finite homogeneous cloud coefficients. -/
theorem actualConveyorRowSkewSector (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀ C∈S,C.card=n) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    ENNReal.ofReal (‖formPSkew f g S‖^2)≤3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*conveyorRowsEnergy n g*conveyorRowsEnergy n f := by
  let A:=formP f g S-formJ f g S
  let B:=formP g f S-formJ g f S
  let C:=formJ f g S-star (formJ g f S)
  have he:formPSkew f g S=A+(-star B)+C:=by unfold formPSkew A B C;rw [star_sub];ring
  rw [he]
  have ha:ENNReal.ofReal (‖A‖^2)≤(n:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f:=actualConveyorDirectedFormComparison n f g S hc hg
  have hb:ENNReal.ofReal (‖B‖^2)≤(n:ℝ≥0∞)^2*conveyorRowsEnergy n f*conveyorRowsEnergy n g:=actualConveyorDirectedFormComparison n g f S hc hf
  have hC:ENNReal.ofReal (‖C‖^2)≤(4608:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f:=actualJSkewSector n f g S hc hf hg
  have hh:=ENNReal.ofReal_le_ofReal (threeTermNormSq A (-star B) C)
  simp only [norm_neg,norm_star] at hh
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hh
  have h3 : ENNReal.ofReal (3:ℝ)=3:=by norm_num
  rw [h3] at hh
  apply hh.trans
  calc
    _ ≤ 3*((n:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f+(n:ℝ≥0∞)^2*conveyorRowsEnergy n f*conveyorRowsEnergy n g+(4608:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f):=mul_le_mul_left' (add_le_add (add_le_add ha hb) hC) _
    _ = _ := by ring

/-- Site permutation is the exact explicit two-row conveyor of the existing geometry certificate. -/
theorem actualSuccessorSiteFormula (p:Site) : successorSite p =
    (if p.2=(-1) ∧ 0≤p.1 then if p.1=0 then (0,0) else (p.1-1,-1)
      else if p.2=0 ∧ 0≤p.1 then (p.1+1,0) else p) := by
  rcases p with ⟨x,y⟩
  by_cases hy:y=(-1)
  · subst y
    by_cases hx:0≤x
    · by_cases hz:x=0
      · subst x; norm_num [successorSite,onConveyor,conveyorIndex,conveyorSite]
      · have hn:-x<0:=by omega
        simp [successorSite,onConveyor,hx,hz,conveyorIndex,conveyorSite,hn] <;> omega
    · simp [successorSite,onConveyor,hx]
  · by_cases hy':y=0
    · subst y
      by_cases hx:0≤x
      · have hn:¬x+1<0:=by omega
        simp [successorSite,onConveyor,hx,conveyorIndex,conveyorSite,hn]
      · simp [successorSite,onConveyor,hx]
    · simp [successorSite,onConveyor,hy,hy']

#print axioms actualSuccessorSiteFormula
#print axioms actualJSkewSector
#print axioms actualConveyorRowSkewSector
end
end ASEPTwoPin
