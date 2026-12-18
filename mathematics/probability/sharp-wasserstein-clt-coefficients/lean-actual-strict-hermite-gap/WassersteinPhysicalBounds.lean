import WassersteinPhysicalJet

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1400000

theorem physical_displacement_uniform (f g : ℝ→ℝ)
    (hf : Measurable f) (hg : Measurable g) (δ M : ℝ) (L : ℝ≥0)
    (hδ : 0<δ) (hδ' : δ<1) (hfL : LipschitzWith L f) (hgL : LipschitzWith L g)
    (hfM : ∀ x, |f x|≤M) (hgM : ∀ x, |g x|≤M)
    (hfs : ∀ x ∉ Ioo δ (1-δ), f x=0) (hgs : ∀ x ∉ Ioo δ (1-δ), g x=0) :
    ∃ B≥0, ∀ s : ℝ, |s| * M≤δ/2 → ∀ z : ℝ×ℝ,
      |(physicalPerturbation f g hf hg s z).1-z.1| ≤ s^2*B ∧
      |(physicalPerturbation f g hf hg s z).2-z.2| ≤ s^2*B := by
  obtain ⟨D,hD⟩ := gaussInverse_lipschitz (δ/2) (by positivity) (by linarith)
  have M0 : 0≤M := (abs_nonneg _).trans (hfM 0)
  refine ⟨(D:ℝ)*L*M,by positivity,fun s hM z => ?_⟩
  let K := Icc (δ/2) (1-δ/2) ×ˢ Icc (δ/2) (1-δ/2)
  let e := commutator f g hf hg s
  let w := gaussianCoordinatePair z
  have hx : gaussInverse w.1 = z.1 := gaussInverse_left z.1
  have hy : gaussInverse w.2 = z.2 := gaussInverse_left z.2
  have hfix (q : ℝ×ℝ) (hq : q∉K) : e q=q :=
    commutator_fixed_outside_inner f g hf hg s δ M hδ hM hfM hgM hfs hgs q hq
  by_cases hw : w∈K
  · have hew : e w∈K := by
      by_contra hW
      have h := e.injective (hfix (e w) hW).symm
      exact hW (h ▸ hw)
    have hr := commutator_displacement_bounds f g hf hg L hfL hgL M hfM hgM s w.1 w.2
    have H₁ := hD.dist_le_mul (e w).1 hew.1 w.1 hw.1
    have H₂ := hD.dist_le_mul (e w).2 hew.2 w.2 hw.2
    simp only [Real.dist_eq,hx,hy] at H₁ H₂
    change |gaussInverse (e w).1-z.1| ≤ _ ∧ |gaussInverse (e w).2-z.2| ≤ _
    constructor
    · exact H₁.trans ((mul_le_mul_of_nonneg_left hr.1 D.coe_nonneg).trans_eq (by ring))
    · exact H₂.trans ((mul_le_mul_of_nonneg_left hr.2 D.coe_nonneg).trans_eq (by ring))
  · change |gaussInverse (e w).1-z.1| ≤ _ ∧ |gaussInverse (e w).2-z.2| ≤ _
    rw [hfix w hw,hx,hy]
    simp only [sub_self,abs_zero]
    exact ⟨by positivity,by positivity⟩

end HermiteGap
