import XuBoxEnergy
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

open MeasureTheory Set
namespace XuLargeN

noncomputable def controlShift (δ a b : ℝ) (t : ℝ) :=
  ∫ s in 0..t, controlForce δ a b s

def SymmetricTube (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ (1:ℝ)/512

def KineticBoxReturn (x v : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, |x t| < 1) ∧
  |x 1| ≤ (1:ℝ)/32 ∧ |v 1| ≤ (1:ℝ)/32

/-- This input is the generic symmetric small-tube form of Cameron–Martin.
It has no kinetic process, parameters, killing or return event in its statement. -/
def SymmetricBrownianShiftBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g →
    ENNReal.ofReal (Real.exp (-(∫ s in (0:ℝ)..1, g s ^ 2)/2)) *
        μ {ω | SymmetricTube (B ω)} ≤
    μ {ω | SymmetricTube (fun t => B ω t - ∫ s in (0:ℝ)..t, g s)}

/-- Entry and exit inequalities for the genuine controlled affine OU chart.
The solve-map equations express superposition about the deterministic force,
and are not a statement about return probabilities. -/
theorem brownian_box_return_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B x v : Ω → ℝ → ℝ)
    (hCM : SymmetricBrownianShiftBound μ B)
    {δ a b : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1)
    (ha : |a| ≤ (1:ℝ)/32) (hb : |b| ≤ (1:ℝ)/32)
    (hx : ∀ ω t, x ω t = controlPosition δ a b t +
      tubePositionError δ (fun s => B ω s - controlShift δ a b s) t)
    (hv : ∀ ω t, v ω t = controlVelocity δ a b t +
      tubeVelocityError δ (fun s => B ω s - controlShift δ a b s) t) :
    ENNReal.ofReal (Real.exp (-(25:ℝ)/2)) * μ {ω | SymmetricTube (B ω)}
      ≤ μ {ω | KineticBoxReturn (x ω) (v ω)} := by
  have hc : Continuous (controlForce δ a b) := by
    unfold controlForce controlSecond controlDerivative controlPosition
    fun_prop
  have hinc : {ω | SymmetricTube (fun s => B ω s-controlShift δ a b s)} ⊆
      {ω | KineticBoxReturn (x ω) (v ω)} := by
    intro ω hω
    have h := scaled_box_return hd ha hb _ hω.1 hω.2
    simpa only [KineticBoxReturn, hx, hv, Set.mem_setOf_eq] using h
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(∫ s in (0:ℝ)..1, controlForce δ a b s^2)/2)) *
         μ {ω | SymmetricTube (B ω)} := by
      gcongr
      exact controlEnergy_le hd ha hb
    _ ≤ μ {ω | SymmetricTube (fun s => B ω s-controlShift δ a b s)} :=
      hCM _ hc
    _ ≤ _ := measure_mono hinc

end XuLargeN
