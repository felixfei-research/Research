import ASEPActualPalmVerticalTranslationDirectedForm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualVCollectiveForm (f g:Finset Site→ℂ) (S:Finset (Finset Site)):ℂ:=
  ∑B∈S,star (g B)*(f (tyCloud B)-f B)

def actualVCollectiveSkew (f g:Finset Site→ℂ) (S:Finset (Finset Site)):ℂ:=
  actualVCollectiveForm f g S-star (actualVCollectiveForm g f S)

def actualVDirectedSkew (f g:Finset Site→ℂ) (S:Finset (Finset Site)):ℂ:=
  actualVFormJ f g S-star (actualVFormJ g f S)

theorem actualVDirectedSkewDiscrepancy (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hcard:∀B∈S,B.card=n) (hf:∀ B∉S,f B=0) (hg:∀B∉S,g B=0):
    ENNReal.ofReal (‖actualVCollectiveSkew f g S-actualVDirectedSkew f g S‖^2)≤
      4*(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g:=by
  let a:=actualVCollectiveForm f g S-actualVFormJ f g S
  let b:=actualVCollectiveForm g f S-actualVFormJ g f S
  have h1:ENNReal.ofReal (‖a‖^2)≤(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f:=
    actualVDirectedFormComparison n f g S hcard hg
  have h2:ENNReal.ofReal (‖b‖^2)≤(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g:=
    actualVDirectedFormComparison n g f S hcard hf
  have he:actualVCollectiveSkew f g S-actualVDirectedSkew f g S=a-star b:=by
    unfold actualVCollectiveSkew actualVDirectedSkew a b
    rw [star_sub];ring
  rw [he]
  calc
    _≤ENNReal.ofReal (2*(‖a‖^2+‖b‖^2)):=by
      apply ENNReal.ofReal_le_ofReal
      have H:=norm_sub_le a (star b)
      rw [norm_star] at H
      exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr H).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
    _=2*(ENNReal.ofReal (‖a‖^2)+ENNReal.ofReal (‖b‖^2)):=by
      rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    _≤2*((n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f+
      (n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g):=mul_le_mul_left' (add_le_add h1 h2) _
    _=_:=by ring

#print axioms actualVDirectedSkewDiscrepancy
end
end ASEPTwoPin
