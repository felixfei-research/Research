import PoleOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem determinant_order_from_simple_inverse (F B : ℂ→Matrix I I ℂ) (z : ℂ)
    (hF : ∀ i j, AnalyticAt ℂ (fun w => F w i j) z)
    (hB : ∀ i j, AnalyticAt ℂ (fun w => B w i j) z)
    (hProd : ∀ᶠ w in 𝓝 z, F w * B w = (w-z) • (1 : Matrix I I ℂ))
    (hR : LinearMap.range (Matrix.toLin' (B z)) = LinearMap.ker (Matrix.toLin' (F z))) :
    analyticOrderAt (fun w => (F w).det) z =
      (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B z))) : ℕ∞) := by
  let A := analyticOrderAt (fun w => (F w).det) z
  let D := analyticOrderAt (fun w => (B w).det) z
  let n := Fintype.card I
  let a := Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B z)))
  let b := Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (B z)))
  have H : A+D=(n:ℕ∞) := by
    unfold A D
    rw [← analyticOrderAt_mul (analytic_det_entries hF) (analytic_det_entries hB),
      analyticOrderAt_congr (g:=fun w : ℂ => (w-z)^n)]
    · exact analyticOrderAt_centeredMonomial
    · filter_upwards [hProd] with w hw
      change (F w).det * (B w).det = _
      rw [← Matrix.det_mul,hw,Matrix.det_smul, Matrix.det_one,mul_one]
  have H₁ : (a:ℕ∞)≤A := by
    dsimp only [a,A]
    rw [hR]
    exact det_order_ge_kernel_finrank F z hF
  have H₂ : (b:ℕ∞)≤D := det_order_ge_kernel_finrank B z hB
  have E : a+b=n := by
    dsimp only [a,b,n]
    rw [LinearMap.finrank_range_add_finrank_ker]
    simp
  have hA : A ≠ ⊤ := by intro h; simp [h] at H
  have hD : D ≠ ⊤ := by intro h; simp [h] at H
  have hAn := ENat.coe_toNat hA
  have hDn := ENat.coe_toNat hD
  rw [← hAn,← hDn,← Nat.cast_add] at H
  have H' : A.toNat + D.toNat = n := by exact_mod_cast H
  have hx : a ≤ A.toNat := by exact_mod_cast (hAn ▸ H₁)
  have hy : b ≤ D.toNat := by exact_mod_cast (hDn ▸ H₂)
  have j : A.toNat = a := by omega
  exact hAn.symm.trans (congrArg (fun k : ℕ => (k:ℕ∞)) j)

#print axioms determinant_order_from_simple_inverse
end MZPoleCluster
