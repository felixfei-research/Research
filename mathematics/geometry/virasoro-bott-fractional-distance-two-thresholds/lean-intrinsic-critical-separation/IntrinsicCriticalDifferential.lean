import IntrinsicCriticalPeriodicJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Set Filter Topology Function
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt)

theorem commuting_coordinate_partials {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ×ℝ) :
    spacePartial (timePartial f) q = timePartial (spacePartial f) q := by
  have hD := ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) q).hasFDerivAt
  have hf' : ∀ y, HasFDerivAt f (fderiv ℝ f y) y :=
    fun y => (hf.differentiable (by simp) y).hasFDerivAt
  have h₁ := (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ×ℝ)).hasFDerivAt.comp q hD
  have h₂ := (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ×ℝ)).hasFDerivAt.comp q hD
  change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ×ℝ)) ∘ fderiv ℝ f) q (0,1) =
    fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ×ℝ)) ∘ fderiv ℝ f) q (1,0)
  rw [h₁.fderiv,h₂.fderiv]
  exact second_derivative_symmetric hf' hD (0,1) (1,0)

theorem actual_second_jet {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (q : ℝ×ℝ) :
    HasFDerivAt f
      (timePartial f q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        spacePartial f q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hd := (hf.differentiable (by simp) q).hasFDerivAt
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro z
  change timePartial f q*z.1+spacePartial f q*z.2=fderiv ℝ f q z
  have hz : z=z.1 • ((1,0) : ℝ×ℝ)+z.2 • ((0,1) : ℝ×ℝ) := by
    ext <;> simp
  conv_rhs => rw [hz,map_add,map_smul,map_smul]
  simp only [timePartial,spacePartial,smul_eq_mul]
  ring

end VirasoroCritical
