import CircleDeck

open Real Function
open scoped ContDiff
noncomputable section
namespace VirasoroCircleLift

/-- Conditions on maps of the actual unit circle, with no lifted maps among
the fields.  Smoothness is tested in the standard angular parametrization. -/
def SmoothCircleFamily (f g : ℝ → Circle → Circle) : Prop :=
  (∀ t, LeftInverse (g t) (f t)) ∧
  (∀ t, RightInverse (g t) (f t)) ∧
  ContDiff ℝ ∞ (sphereRe f) ∧ ContDiff ℝ ∞ (sphereIm f) ∧
  ContDiff ℝ ∞ (sphereRe g) ∧ ContDiff ℝ ∞ (sphereIm g) ∧
  ∀ t x, 0 < familySpeed f (t,x)

/-- Conditions on the lifted family obtained from the actual circle family. -/
def SmoothLiftFamily (f g : ℝ → Circle → Circle) (a b : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
  (∀ t, LeftInverse (fun x => b (t,x)) (fun x => a (t,x))) ∧
  (∀ t, RightInverse (fun x => b (t,x)) (fun x => a (t,x))) ∧
  (∀ t x, a (t,x+turn) = a (t,x)+turn) ∧
  (∀ t x, Circle.exp (a (t,x)) = f t (Circle.exp x)) ∧
  (∀ t x, Circle.exp (b (t,x)) = g t (Circle.exp x)) ∧
  ∀ t x, 0 < spacePartial a (t,x)

theorem actual_circle_smooth_family_iff_lifts (f g : ℝ → Circle → Circle) :
    SmoothCircleFamily f g ↔ ∃ a b, SmoothLiftFamily f g a b := by
  constructor
  · rintro ⟨hli,hri,hR,hI,hgR,hgI,hp⟩
    obtain ⟨b,hb,hl,hr⟩ := familyAngle_smooth_inverse hli hri hR hI hgR hgI hp
    let a := familyAngle f
    have ha := familyAngle_smooth hR hI
    refine ⟨a,b,ha,hb,hl,hr,fun t x => familyAngle_degree_one hR hI
      (fun t => (hli t).injective) hp t x,familyAngle_lifts hR hI,?_,?_⟩
    · intro t x
      apply (hli t).injective
      rw [← familyAngle_lifts hR hI,show familyAngle f (t,b (t,x)) = x from hr t x,hri t]
    · intro t x
      have hd := spacePartial_hasDerivAt ha t x
      rw [← hd.deriv,(familyAngle_pos_deriv hR hI t x).deriv]
      exact hp t x
  · rintro ⟨a,b,ha,hb,hl,hr,hp,hf,hg,hd⟩
    have hrF : sphereRe f = fun q => cos (a q) := by
      funext ⟨t,x⟩; unfold sphereRe
      rw [← hf t x,cos_circle_exp]
    have hiF : sphereIm f = fun q => sin (a q) := by
      funext ⟨t,x⟩; unfold sphereIm
      rw [← hf t x,sin_circle_exp]
    have hrG : sphereRe g = fun q => cos (b q) := by
      funext ⟨t,x⟩; unfold sphereRe
      rw [← hg t x,cos_circle_exp]
    have hiG : sphereIm g = fun q => sin (b q) := by
      funext ⟨t,x⟩; unfold sphereIm
      rw [← hg t x,sin_circle_exp]
    have hR : ContDiff ℝ ∞ (sphereRe f) := hrF ▸ contDiff_cos.comp ha
    have hI : ContDiff ℝ ∞ (sphereIm f) := hiF ▸ contDiff_sin.comp ha
    refine ⟨?_,?_,hR,hI,hrG ▸ contDiff_cos.comp hb,hiG ▸ contDiff_sin.comp hb,?_⟩
    · intro t z
      rw [← Circle.exp_arg z, ← hf t, ← hg t]; exact congrArg Circle.exp (hl t _)
    · intro t z
      rw [← Circle.exp_arg z, ← hg t, ← hf t]; exact congrArg Circle.exp (hr t _)
    · intro t x
      rw [familySpeed_eq hR hI,hrF,hiF,angularSpeed]
      have hda := spacePartial_hasDerivAt ha t x
      rw [hda.sin.deriv,hda.cos.deriv]
      have h := cos_sq_add_sin_sq (a (t,x))
      nlinarith only [hd t x, congrArg (fun u : ℝ => u * spacePartial a (t,x)) h]

#print axioms actual_circle_smooth_family_iff_lifts
end VirasoroCircleLift
