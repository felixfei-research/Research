import ASEPActualProjectionL2
import ASEPActualProjectedLowTranslationCross
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

def finiteTranslationSkewDomain (S:Finset (Finset Site)):Finset (Finset Site):=
  S∪(finiteSkewDomain S).image tyInvCloud
theorem finiteTranslationSkewDomain_cover (S:Finset (Finset Site)):
    finiteSkewDomain S⊆(finiteTranslationSkewDomain S).image tyCloud:=by
  intro B hB
  exact Finset.mem_image.mpr ⟨tyInvCloud B,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B,hB,rfl⟩),tyCloud_tyInvCloud B⟩

theorem actualFiniteTranslationDomainCard (n:ℕ) (S:Finset (Finset Site)) (hc:∀ B∈S,B.card=n):
    ∀ B∈(finiteTranslationSkewDomain S).image tyCloud,B.card=n:=by
  intro B hB
  obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp hB
  rw [tyCloud_card]
  rcases Finset.mem_union.mp hC with h|h
  · exact hc _ h
  · obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp h
    rw [tyInvCloud_card]
    rcases Finset.mem_union.mp hA with h|h
    · exact hc _ h
    · obtain ⟨Z,hZ,rfl⟩:=Finset.mem_image.mp h
      rw [predecessorCloud_card]; exact hc _ hZ

theorem shiftedPForm_exact_image (f g:Finset Site→ℂ) (D:Finset (Finset Site)):
    shiftedPForm f g D=formP f (fun B=>g (tyInvCloud B)) (D.image tyCloud):=by
  classical
  unfold shiftedPForm formP
  rw [Finset.sum_image]
  · simp [tyInvCloud_tyCloud]
  · exact fun _ _ _ _ h=>tyCloudEquiv.injective h

theorem actualTranslationSkewExact (f g:Finset Site→ℂ) (D:Finset (Finset Site)):
    rForm f g D=formPSkew f g (D.image tyCloud)+crossForm f g (D.image tyCloud)-star (crossForm g f (D.image tyCloud)):=by
  unfold rForm formPSkew crossForm
  rw [shiftedPForm_exact_image f g D,shiftedPForm_exact_image g f D]
  have he (a b:Finset Site→ℂ):formP a (fun B=>b (tyInvCloud B)) (D.image tyCloud)=
    formP a b (D.image tyCloud)+formP a (fun B=>b (tyInvCloud B)-b B) (D.image tyCloud):=by
    unfold formP
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro B _;rw [star_sub];ring
  rw [he f g,he g f,star_add];ring

theorem actualLowRPSkewFiniteLeg (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (S:Finset (Finset Site))
    (hc:∀ B∈S,B.card=n) (hg:∀ B∉S,g B=0):
    ENNReal.ofReal (‖rForm (actualCloudMomentumProjection n hn δ f hf) g (finiteTranslationSkewDomain S)‖^2)≤
      3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)+2*(n:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)*
        complexExchangeEnergy n g*complexExchangeEnergy n f :=by
  classical
  let p:=actualCloudMomentumProjection n hn δ f hf
  let D:=finiteTranslationSkewDomain S
  let T:=D.image tyCloud
  rw [actualTranslationSkewExact,sub_eq_add_neg]
  change ENNReal.ofReal (‖formPSkew p g T+crossForm p g T+(-star (crossForm g p T))‖^2)≤_
  have hT:∀ B∈T,B.card=n:=actualFiniteTranslationDomainCard n S hc
  have hS:finiteSkewDomain S⊆T:=finiteTranslationSkewDomain_cover S
  have ha:=actualRowSkewOneL2Leg n p g S hc hg (actualProjection_homogeneous n hn δ f hf) (actualProjection_l2 n hn δ f hf)
  rw [←formPSkew_supported_leg_restrict p g S T hg hS] at ha
  have hrowG:=rows_le_global_energy n g
  have hrowF:=actualProjectedConveyorRowEnergy n hn δ hd0 hd f hf
  let c:=ENNReal.ofReal (2*(δ/Real.pi))
  let E:=complexExchangeEnergy n g
  let F:=complexExchangeEnergy n f
  have ha':ENNReal.ofReal (‖formPSkew p g T‖^2)≤3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*c*E*F:=by
    apply ha.trans
    calc
      _ ≤ 3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*E*(c*F):=
        mul_le_mul' (mul_le_mul_left' hrowG _) hrowF
      _ = _ :=by ring
  have hb':ENNReal.ofReal (‖crossForm p g T‖^2)≤c*(n:ℝ≥0∞)^2*E*F:=actualProjectedConveyorCrossLow n hn δ hd0 hd f g hf T hT
  have hc':ENNReal.ofReal (‖crossForm g p T‖^2)≤c*(n:ℝ≥0∞)^2*(n:ℝ≥0∞)*F*E:=by
    apply (actualProjectedLowTranslationCross n hn δ hd0 hd g f hf T hT).trans
    have hec : ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))=c*(n:ℝ≥0∞):=by
      rw [show 2*(n:ℝ)*(δ/Real.pi)=(2*(δ/Real.pi))*(n:ℝ) by ring,ENNReal.ofReal_mul (by positivity)]
      simp [c]
    rw [hec]
    calc
      _ ≤ c*(n:ℝ≥0∞)*(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g:=mul_le_mul_left' hrowG _
      _ = _ :=by ring
  have hh:=ENNReal.ofReal_le_ofReal (threeTermNormSq (formPSkew p g T) (crossForm p g T) (-star (crossForm g p T)))
  simp only [norm_neg,norm_star] at hh
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hh
  have h3:ENNReal.ofReal (3:ℝ)=3:=by norm_num
  rw [h3] at hh
  apply hh.trans
  calc
    _ ≤ 3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*c*E*F+c*(n:ℝ≥0∞)^2*E*F+c*(n:ℝ≥0∞)^2*(n:ℝ≥0∞)*F*E):=
      mul_le_mul_left' (add_le_add (add_le_add ha' hb') hc') _
    _ ≤ _ :=by
      have hn1:(1:ℝ≥0∞)≤(n:ℝ≥0∞):=by exact_mod_cast hn
      have ha1:3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*c*E*F≤3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*c*E*F*(n:ℝ≥0∞):=by
        simpa only [mul_one] using mul_le_mul_left' hn1 (3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*c*E*F)
      have hb1:c*(n:ℝ≥0∞)^2*E*F≤c*(n:ℝ≥0∞)^2*E*F*(n:ℝ≥0∞):=by
        simpa only [mul_one] using mul_le_mul_left' hn1 (c*(n:ℝ≥0∞)^2*E*F)
      calc
        _ ≤ 3*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)*c*E*F*(n:ℝ≥0∞)+c*(n:ℝ≥0∞)^2*E*F*(n:ℝ≥0∞)+c*(n:ℝ≥0∞)^2*(n:ℝ≥0∞)*F*E):=
          mul_le_mul_left' (add_le_add (add_le_add ha1 hb1) le_rfl) _
        _ = _ :=by ring

#print axioms actualTranslationSkewExact
#print axioms actualLowRPSkewFiniteLeg
end
end ASEPTwoPin
