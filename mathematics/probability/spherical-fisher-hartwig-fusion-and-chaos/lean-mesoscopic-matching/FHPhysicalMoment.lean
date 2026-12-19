import FHLogGeometry
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace FHActual
noncomputable section

abbrev Point := Fin 3→ℝ

def sphericalVandermonde (N : ℕ) (x : Fin N→Point) : ℝ :=
  ∏ ij ∈ pairSet N, (euclidean3 (x ij.1) (x ij.2))^2

def sphereProduct (σ : Measure Point) (N : ℕ) : Measure (Fin N→Point) :=
  Measure.pi (fun _=>σ)

def ensembleWeight (N : ℕ) (x : Fin N→Point) : ℝ≥0∞ :=
  ENNReal.ofReal (sphericalVandermonde N x)

def actualSphereEnsemble (σ : Measure Point) (N : ℕ) : Measure (Fin N→Point) :=
  (∫⁻ x, ensembleWeight N x ∂sphereProduct σ N)⁻¹ •
    (sphereProduct σ N).withDensity (ensembleWeight N)

def green (u v : Point) := -Real.log (euclidean3 u v/2) - (1/2:ℝ)
def centeredField {N : ℕ} (u : Point) (x : Fin N→Point) : ℝ := ∑ j,green u (x j)

def physicalMoment {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (N : ℕ) (b : ℝ) :=
  ∫ x, Real.exp (∑ i,γ i*centeredField (sphere (geoScale N b • ξ i)) x) ∂actualSphereEnsemble σ N

def physicalOneMoment (σ : Measure Point) (g : ℝ) (N : ℕ) :=
  ∫ x, Real.exp (g*centeredField (sphere 0) x) ∂actualSphereEnsemble σ N

def physicalLogNormalized {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (N : ℕ) (b : ℝ) :=
  Real.log (physicalMoment σ γ ξ N b) - (totalCharge γ)^2/8*Real.log (N:ℝ)

def physicalLogScaled {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (N : ℕ) (b : ℝ) :=
  physicalLogNormalized σ γ ξ N b + pairTotal γ * Real.log b

def oneLogCentered {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (N : ℕ) :=
  ∑ i, (Real.log (physicalOneMoment σ (γ i) N) - (γ i)^2/8*Real.log (N:ℝ))

def separatedLogError {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (N : ℕ) (b : ℝ) :=
  Real.log (physicalMoment σ γ ξ N b) -
    (∑ i,Real.log (physicalOneMoment σ (γ i) N)) - separatedKernelLog γ ξ N b

lemma physical_log_normalization {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ)
    (hξ : Function.Injective ξ) {N : ℕ} (hN : 0<N) {b : ℝ} (hb : 0<b) :
    physicalLogScaled σ γ ξ N b =
      oneLogCentered σ γ N+pairLogConst γ ξ+geoLogError γ ξ (geoScale N b)+separatedLogError σ γ ξ N b := by
  unfold physicalLogScaled physicalLogNormalized oneLogCentered separatedLogError totalCharge
  rw [physical_pair_sum γ ξ hξ hN hb,total_polarization]
  simp only [Finset.sum_sub_distrib,←Finset.sum_mul]
  ring
end
end FHActual
