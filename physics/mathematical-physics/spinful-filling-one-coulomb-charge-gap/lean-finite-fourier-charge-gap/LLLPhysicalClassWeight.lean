import LLLResidueFin
import LLLFourierControl
namespace LLLCharge
noncomputable section

def physicalRadius (a : ℝ) (q : ℤ × ℤ) : ℝ :=
  Real.sqrt (((q.1:ℝ)*a)^2+((q.2:ℝ)*a)^2)

def physicalClass (M : ℕ) (b c : ZMod M) := intResidueFiber M b × intResidueFiber M c
def physicalClassIndex {M : ℕ} {b c : ZMod M} (z : physicalClass M b c) : ℤ × ℤ :=
  (z.1.val,z.2.val)

def centeredModulusEquiv {M : ℕ} [NeZero M] (b : ZMod M) : ℤ ≃ intResidueFiber M b :=
  (integerDisplacementEquiv (M:ℤ) (centeredResidue b) (by exact_mod_cast NeZero.ne M)).trans
    { toFun := fun z => ⟨z.val, by
        have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr z.property
        rw [Int.cast_sub,centeredResidue_cast] at H
        exact sub_eq_zero.mp H⟩
      invFun := fun z => ⟨z.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        rw [Int.cast_sub,z.property,centeredResidue_cast,sub_self])⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem actual_class_radial_ratio_bound {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ C : ℝ, ∀ (M : ℕ) [NeZero M] (b c : ZMod M) (a L : ℝ),
      0<a → 1≤L → (M:ℝ)*a=L →
      let f := fun z : physicalClass M b c =>
        (gaussianWeight r (physicalRadius a (physicalClassIndex z)))^2 /
          coulombWeight (physicalRadius a (physicalClassIndex z))
      Summable f ∧ (∑' z, f z) ≤ C := by
  obtain ⟨C,HC⟩ := uniform_actual_weighted_alias hr hr'
  refine ⟨C,?_⟩
  intro M _ b c a L ha hL hgrid f
  let E : ℤ × ℤ ≃ physicalClass M b c :=
    (centeredModulusEquiv b).prodCongr (centeredModulusEquiv c)
  have h₁ := centeredWindow_inside ha hgrid (centeredResidue_mem b)
  have h₂ := centeredWindow_inside ha hgrid (centeredResidue_mem c)
  have EQ (z : ℤ × ℤ) : physicalRadius a (physicalClassIndex (E z)) =
      aliasRadius L (a*(centeredResidue b:ℝ)) (a*(centeredResidue c:ℝ)) z := by
    unfold physicalRadius aliasRadius
    have H (v : ZMod M) (k : ℤ) :
        (((centeredModulusEquiv v k).val:ℤ):ℝ)*a =
          a*(centeredResidue v:ℝ)+(k:ℝ)*L := by
      change ((centeredResidue v+k*(M:ℤ):ℤ):ℝ)*a = _
      push_cast
      rw [← hgrid]
      ring
    change Real.sqrt ((((centeredModulusEquiv b z.1).val:ℝ)*a)^2+
      (((centeredModulusEquiv c z.2).val:ℝ)*a)^2) = _
    rw [H,H]
  obtain ⟨HH,HB⟩ := HC L (a*(centeredResidue b:ℝ)) (a*(centeredResidue c:ℝ)) hL h₁ h₂
  have Hf : (fun z => f (E z)) = (fun z =>
      (gaussianWeight r (aliasRadius L (a*(centeredResidue b:ℝ)) (a*(centeredResidue c:ℝ)) z))^2 /
        coulombWeight (aliasRadius L (a*(centeredResidue b:ℝ)) (a*(centeredResidue c:ℝ)) z)) := by
    funext z
    dsimp only [f]
    rw [EQ]
  refine ⟨E.summable_iff.mp ?_,?_⟩
  · change Summable (fun z => f (E z))
    rw [Hf]
    exact HH
  · rw [← E.tsum_eq f,Hf]
    exact HB

#print axioms actual_class_radial_ratio_bound
end
end LLLCharge
