import MZFilteredSobolevCoefficientDraft
import MZVectorLineFourierL2Draft

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 MeasureTheory.volume

theorem p12_weighted_stability_of_transfer
    (G G' : ℂ → Matrix I I ℂ) (a ρ ε s : ℝ)
    (ha : 0<a) (hρ : 0<ρ) (hε : 0≤ε) (hs : 0≤s) (hs' : s≤2)
    (hG : ∀ z, 0<z.re → (G z).det ≠ 0)
    (hG' : ∀ z, 0<z.re → (G' z).det ≠ 0)
    (hh : ∀ z, 0<z.re → ∀ v : E, z.re * ‖(G z).toEuclideanLin v‖^2 ≤ (probe v (G z)).re)
    (hh' : ∀ z, 0<z.re → ∀ v : E, z.re * ‖(G' z).toEuclideanLin v‖^2 ≤ (probe v (G' z)).re)
    (hd : ∀ z, z.re=a → ‖G' z-G z‖≤ε/a)
    (f r r' W : L2)
    (hw : ∀ᵐ ξ : ℝ ∂volume, W ξ = hzWeight s ξ • (MZVectorLine.FourierL2 f) ξ)
    (hr : ∀ᵐ ξ : ℝ ∂volume,
      let z : ℂ := (a:ℂ)+(2*Real.pi*ξ:ℝ)*Complex.I
      (MZVectorLine.FourierL2 (r'-r)) ξ =
        (filteredMatrix (G' z) z ρ-filteredMatrix (G z) z ρ).toEuclideanLin
          ((MZVectorLine.FourierL2 f) ξ)) :
    ‖r'-r‖ ≤ p12Coefficient a ρ ε s * ‖W‖ := by
  have hnonneg : 0≤p12Coefficient a ρ ε s := by
    unfold p12Coefficient lineConstant
    positivity
  calc
    ‖r'-r‖ = ‖MZVectorLine.FourierL2 (r'-r)‖ :=
      (MZVectorLine.FourierL2.norm_map _).symm
    _ ≤ ‖p12Coefficient a ρ ε s • W‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hr, hw, Lp.coeFn_smul (p12Coefficient a ρ ε s) W] with ξ hr' hw' hc
      rw [hr', hc]; change _ ≤ ‖p12Coefficient a ρ ε s • W ξ‖; rw [norm_smul, Real.norm_of_nonneg hnonneg, hw']
      let z : ℂ := (a:ℂ)+(2*Real.pi*ξ:ℝ)*Complex.I
      have hz' : z.re=a := by simp [z,Complex.add_re,Complex.mul_re]
      have hz : 0<z.re := hz'.symm ▸ ha
      exact p12_pointwise_bound (G z) (G' z) a ρ ε s ξ ha hρ hε hs hs'
        (hG z hz) (hG' z hz) (hh z hz) (hh' z hz) (hd z hz')
        ((MZVectorLine.FourierL2 f) ξ)
    _ = p12Coefficient a ρ ε s * ‖W‖ := by
      rw [norm_smul, Real.norm_of_nonneg hnonneg]

#print axioms p12_weighted_stability_of_transfer
end MZResidue
