import RobinThinReflectionMassAE
import RobinThinSmoothWeightReadout
import RobinOddApproxSymmetry
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 800000
theorem thin_odd_smooth_weight_orthogonal (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (u : H1 (thinPhysicalRegion k D ε hD hε)) (heven : thinReflectH1 k D ε hD hε u=u)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) (hodd : ∀ x,f (-x)= -f x)
    (C : ℝ) (hC : 0≤C) (h0 : ∀ x,|f x|≤C) (h1 : ∀ x,|deriv f x|≤C) :
    let K:=thinPhysicalRegion k D ε hD hε
    ⟪H1Mass K u,H1Mass K (mulH1 K (axialMultiplier 0 f hf C hC h0 h1) u)⟫_ℝ=0 := by
  let K:=thinPhysicalRegion k D ε hD hε
  let μ:=BulkMeasure K.carrier
  let ψ:=H1Mass K u
  let R:=thinPhysicalReflection k
  let m:=axialMultiplier (0:Fin (k+3)) f hf C hC h0 h1
  let F:=fun z : Point (k+3)=>f (z 0)*ψ z^2
  change ⟪ψ,H1Mass K (mulH1 K m u)⟫_ℝ=0
  have hI : ⟪ψ,H1Mass K (mulH1 K m u)⟫_ℝ=∫ z,F z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smooth_mul_mass_ae K m u] with z hz
    change H1Mass K (mulH1 K m u) z=f (z 0)*ψ z at hz
    change H1Mass K (mulH1 K m u) z*ψ z=F z
    rw [hz]
    dsimp [F]
    ring
  have hEven : (fun z=>ψ (R z))=ᵐ[μ] ψ := by
    have H:=thin_reflect_H1_mass_ae k hD hε u
    rw [heven] at H
    exact H.symm
  have hOdd : (fun z=>F (R z))=ᵐ[μ] fun z=> -F z := by
    filter_upwards [hEven] with z hz
    change f (R z 0)*ψ (R z)^2= -(f (z 0)*ψ z^2)
    rw [show R z 0= -z 0 from thin_reflection_first k z,hodd,hz]
    ring
  have H := (thin_reflection_bulk k D ε hD hε).integral_comp' F
  change (∫ z,F (R z) ∂μ)=∫ z,F z ∂μ at H
  rw [integral_congr_ae hOdd,integral_neg] at H
  rw [hI]
  linarith
#print axioms thin_odd_smooth_weight_orthogonal
end RobinFull
