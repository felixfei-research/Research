import FHSeparatedInput
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace FHActual
noncomputable section

def capShape (a : ℝ) (z : ℂ) := Real.exp (-‖z‖^2) * (max 1 ‖z‖^2)^(-a)

def capDensity {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ) (z : ℂ) :=
  (max 1 ‖z‖^2)^(totalCharge γ/2) / (∏ i, ‖z-b • ξ i‖^(γ i))

def monomialNorm (a : ℝ) (j : ℕ) :=
  (∫ z : ℂ, ‖z‖^(2*j) * capShape a z) / Real.pi

def monomialNormalized (a : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  z^j / (Real.sqrt (monomialNorm a j):ℂ)

def compressedEntry {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ)
    (j k : ℕ) (D : Set ℂ) : ℂ :=
  let a := totalCharge γ/2
  (∫ z in D, (monomialNormalized a j z) *
    star (monomialNormalized a k z) *
      ((capDensity γ ξ b z-1) * capShape a z : ℝ)) / (Real.pi:ℂ)

def cutoffMatrix {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ) (M : ℕ) (D : Set ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  fun i j=>compressedEntry γ ξ b i.val j.val D

def finiteRegDet {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ) (M : ℕ) : ℝ :=
  let T := cutoffMatrix γ ξ b M Set.univ
  ((1+T).det * Complex.exp (-T.trace)).re

def cutoffTrace {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ) (R : ℝ) (M : ℕ) : ℝ :=
  (cutoffMatrix γ ξ b M (Metric.ball 0 R)).trace.re

def actualRegDet {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ) : ℝ :=
  limUnder atTop (fun M=>finiteRegDet γ ξ b M)

def actualSignedTrace {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ) : ℝ :=
  limUnder atTop (fun R : ℝ=>limUnder atTop (cutoffTrace γ ξ b R))

def actualProfile {n : ℕ} (Cα : ℝ) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (b : ℝ) :=
  Cα * Real.exp ((1/2:ℝ)*b^2*(∑ i,γ i*‖ξ i‖^2)+actualSignedTrace γ ξ b) * actualRegDet γ ξ b

def profileLogDifference {n : ℕ} (σ : Measure Point) (Cα : ℝ) (γ : Fin n→ℝ) (ξ : Fin n→ℂ)
    (N : ℕ) (b : ℝ) :=
  physicalLogNormalized σ γ ξ N b - Real.log (actualProfile Cα γ ξ b)

/-- The original independent cap normalization and regularized compression
comparison. No asymptotic value or shape of the profile is assumed. -/
structure MicroscopicComparison {n : ℕ} (σ : Measure Point) (Cα : ℝ) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) where
  capPositive : 0<Cα
  detPositive : ∀ b>0, 0<actualRegDet γ ξ b
  comparison : ∀ ε>0, ∀ᶠ N : ℕ in atTop, ∀ b : ℝ, 1≤b → b≤(Real.log (N:ℝ))^12 →
    |profileLogDifference σ Cα γ ξ N b|≤ε

lemma profile_positive {n : ℕ} {σ : Measure Point} {Cα : ℝ} {γ : Fin n→ℝ} {ξ : Fin n→ℂ}
    (h : MicroscopicComparison σ Cα γ ξ) {b : ℝ} (hb : 0<b) :
    0<actualProfile Cα γ ξ b := mul_pos (mul_pos h.capPositive (Real.exp_pos _)) (h.detPositive b hb)
end
end FHActual
