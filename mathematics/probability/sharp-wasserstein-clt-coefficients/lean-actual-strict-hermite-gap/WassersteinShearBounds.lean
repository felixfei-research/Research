import WassersteinShearJet

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1300000

theorem commutator_displacement_bounds (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (L : ℝ≥0) (hfL : LipschitzWith L f) (hgL : LipschitzWith L g) (M : ℝ)
    (hfM : ∀ x, |f x|≤M) (hgM : ∀ x, |g x|≤M) (s x y : ℝ) :
    |(commutator f g hf hg s (x,y)).1-x| ≤ s^2*(L:ℝ)*M ∧
    |(commutator f g hf hg s (x,y)).2-y| ≤ s^2*(L:ℝ)*M := by
  let a := x+s*f y
  let b := y+s*g a
  let c := a-s*f b
  have Hf : |f b-f y| ≤ (L:ℝ)*|b-y| := by
    simpa only [Real.dist_eq] using hfL.dist_le_mul b y
  have Hg : |g a-g c| ≤ (L:ℝ)*|a-c| := by
    simpa only [Real.dist_eq] using hgL.dist_le_mul a c
  rw [commutator_coordinates]
  change |c-x| ≤ _ ∧ |b-s*g c-y| ≤ _
  have hx : c-x = -s*(f b-f y) := by unfold c a; ring
  have hy : b-s*g c-y = s*(g a-g c) := by unfold b; ring
  have Eb : b-y = s*g a := by unfold b; ring
  have Ec : a-c = s*f b := by unfold c; ring
  rw [hx,hy,abs_mul,abs_mul,abs_neg]
  constructor
  · refine (mul_le_mul_of_nonneg_left Hf (abs_nonneg _)).trans ?_
    rw [Eb,abs_mul]
    calc
      _ ≤ |s| * ((L:ℝ) * (|s| *M)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hgM a) (abs_nonneg _)) L.coe_nonneg) (abs_nonneg _)
      _ = _ := by rw [← sq_abs]; ring
  · refine (mul_le_mul_of_nonneg_left Hg (abs_nonneg _)).trans ?_
    rw [Ec,abs_mul]
    calc
      _ ≤ |s| * ((L:ℝ) * (|s| *M)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hfM b) (abs_nonneg _)) L.coe_nonneg) (abs_nonneg _)
      _ = _ := by rw [← sq_abs]; ring

theorem gaussInverse_lipschitz (r : ℝ) (h₁ : 0<r) (h₂ : r ≤ 1/2) :
    ∃ L : ℝ≥0, LipschitzOnWith L gaussInverse (Icc r (1-r)) := by
  have hI : Icc r (1-r) ⊆ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨h₁.trans_le hx.1,hx.2.trans_lt (by linarith)⟩
  let d (y : ℝ) := (gaussianPDFReal 0 1 (gaussInverse y))⁻¹
  have hc : ContinuousOn d (Icc r (1-r)) := by
    apply ContinuousOn.inv₀
    · exact (gauss_pdf_cont 1).continuousOn.comp
        (fun x hx => (gaussInverse_continuousAt (hI hx)).continuousWithinAt)
        (mapsTo_univ _ _)
    · intro x hx
      exact (gaussianPDFReal_pos _ _ _ (by norm_num)).ne'
  obtain ⟨y,hy,hd⟩ := isCompact_Icc.exists_isMaxOn ⟨r,⟨le_rfl,by linarith⟩⟩ hc
  let L : ℝ≥0 := ⟨d y, inv_nonneg.mpr (gaussianPDFReal_nonneg _ _ _)⟩
  refine ⟨L,(convex_Icc r (1-r)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x hx => (gaussInverse_deriv (hI hx)).hasDerivWithinAt) ?_⟩
  intro x hx
  rw [← NNReal.coe_le_coe,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (gaussianPDFReal_nonneg _ _ _))]
  exact hd hx

end HermiteGap
