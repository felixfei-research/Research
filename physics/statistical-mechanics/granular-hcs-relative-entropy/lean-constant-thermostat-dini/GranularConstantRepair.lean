import GranularTailBudgets

open Set Metric Filter MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def correctedBackground (g ρ₀ ρ₁ P : Vel→ℝ) : Vel→ℝ :=
  let M := moment 0 P
  let η := M⁻¹ • P
  core g ρ₀ ρ₁ (γ₀ ρ₀ ρ₁ η 1 M) (γ₁ ρ₀ ρ₁ η 1 M)

theorem corrected_background_actual_moments
    {g ρ₀ ρ₁ P : Vel→ℝ} (hg : ThirdMomentProfile g)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁) (hP : ThirdMomentProfile P)
    (hm₀ : moment 0 ρ₀=1) (hm₁ : moment 0 ρ₁=1)
    (hE : moment 2 ρ₀<moment 2 ρ₁) (hP0 : moment 0 P≠0) :
    moment 0 (correctedBackground g ρ₀ ρ₁ P+P)=moment 0 g ∧
    moment 2 (correctedBackground g ρ₀ ρ₁ P+P)=moment 2 g := by
  let M := moment 0 P
  let η := M⁻¹ • P
  have hmη : moment 0 η=1 := by
    dsimp [η,M]; rw [moment_smul,inv_mul_cancel₀ hP0]
  have eq : repairedTrial g ρ₀ ρ₁ η 1 M = correctedBackground g ρ₀ ρ₁ P+P := by
    unfold repairedTrial trial correctedBackground
    congr 1
    have hD : dilate 1 η=η := by ext v; simp [dilate]
    rw [hD]
    dsimp only [η]
    rw [one_pow,div_one,smul_smul,mul_inv_cancel₀ hP0,one_smul]
  rw [←eq]
  exact repairedTrial_moments hg h₀ h₁ (hP.smul _) hm₀ hm₁ hmη hE 1 M one_pos

end GranularLocal
