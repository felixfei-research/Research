import XuBrownianBox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

theorem scalar_variation (a t : ℝ) (f y : ℝ → ℝ) (hf : Continuous f) (hyc : Continuous y)
    (hy : ∀ s, HasDerivAt y (f s - a*y s) s) :
    y t = Real.exp (-a*t)*y 0 + ∫ s in 0..t, Real.exp (-a*(t-s))*f s := by
  let G := fun s => Real.exp (-a*(t-s))*y s
  have hg (s : ℝ) : HasDerivAt G (Real.exp (-a*(t-s))*f s) s := by
    have hlin : HasDerivAt (fun s : ℝ => -a*(t-s)) a s := by
      convert ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-a) using 1
      dsimp; ring
    convert (hlin.exp.mul (hy s)) using 1
    ring
  have hkont : Continuous (fun s : ℝ => Real.exp (-a*(t-s))*f s) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hg s) (hkont.intervalIntegrable 0 t)
  dsimp [G] at hFTC
  rw [sub_self,mul_zero,Real.exp_zero,one_mul, sub_zero] at hFTC
  linarith

theorem forcing_chart (δ a b t : ℝ) :
    controlVelocity δ a b t = Real.exp (-(δ/2)*t)*b +
      ∫ s in 0..t, Real.exp (-(δ/2)*(t-s))*controlForce δ a b s := by
  have hc : Continuous (controlForce δ a b) := by
    unfold controlForce controlSecond controlDerivative controlPosition
    fun_prop
  have hvc : Continuous (controlVelocity δ a b) := by
    unfold controlVelocity controlDerivative controlPosition
    fun_prop
  rw [scalar_variation (δ/2) t _ _ hc hvc
    (fun s => (control_satisfies_kinetic_equations δ a b s).2)]
  rw [(control_phase_jets δ a b).2.1]


theorem controlShift_hasDerivAt (δ a b s : ℝ) :
    HasDerivAt (controlShift δ a b) (controlForce δ a b s) s := by
  have hc : Continuous (controlForce δ a b) := by
    unfold controlForce controlSecond controlDerivative controlPosition
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter)
    hc.continuousAt

theorem controlShift_convolution (δ a b t : ℝ) :
    tubeVelocityError δ (controlShift δ a b) t =
      ∫ s in 0..t, Real.exp (-(δ/2)*(t-s))*controlForce δ a b s := by
  let G := fun s => Real.exp (-(δ/2)*(t-s))*controlShift δ a b s
  have hlin (s : ℝ) :
      HasDerivAt (fun s : ℝ => -(δ/2)*(t-s)) (δ/2) s := by
    convert ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-(δ/2)) using 1
    dsimp; ring
  have hg (s : ℝ) :
      HasDerivAt G
        (Real.exp (-(δ/2)*(t-s))*controlForce δ a b s +
          (δ/2)*(Real.exp (-(δ/2)*(t-s))*controlShift δ a b s)) s := by
    convert (hlin s).exp.mul (controlShift_hasDerivAt δ a b s) using 1
    ring
  have hc : Continuous (controlForce δ a b) := by
    unfold controlForce controlSecond controlDerivative controlPosition
    fun_prop
  have hS : Continuous (controlShift δ a b) :=
    continuous_iff_continuousAt.mpr (fun s => (controlShift_hasDerivAt δ a b s).continuousAt)
  have hA : Continuous (fun s : ℝ => Real.exp (-(δ/2)*(t-s))*controlForce δ a b s) := by fun_prop
  have hB : Continuous (fun s : ℝ => (δ/2)*(Real.exp (-(δ/2)*(t-s))*controlShift δ a b s)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hg s) ((hA.add hB).intervalIntegrable 0 t)
  dsimp [G] at hi
  have h0 : controlShift δ a b 0 = 0 := by simp [controlShift]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable 0 t) (hB.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, sub_self, mul_zero, Real.exp_zero, one_mul,
    h0, mul_zero, sub_zero] at hi
  unfold tubeVelocityError
  linarith


noncomputable def physicalVelocity (δ b : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(δ/2)*t)*b + tubeVelocityError δ w t

noncomputable def physicalPosition (δ a b : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(3*δ/2)*t)*a +
    ∫ s in 0..t, Real.exp (-(3*δ/2)*(t-s))*physicalVelocity δ b w s

theorem tubeVelocity_sub (δ t : ℝ) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    tubeVelocityError δ (fun s => u s - v s) t =
      tubeVelocityError δ u t - tubeVelocityError δ v t := by
  have hc (w : ℝ → ℝ) (hw : Continuous w) :
      Continuous (fun s : ℝ => Real.exp (-(δ/2)*(t-s))*w s) := by fun_prop
  unfold tubeVelocityError
  have hs (s : ℝ) : Real.exp (-(δ/2)*(t-s))*(u s-v s) =
      Real.exp (-(δ/2)*(t-s))*u s - Real.exp (-(δ/2)*(t-s))*v s := mul_sub ..
  simp_rw [hs]
  rw [intervalIntegral.integral_sub ((hc u hu).intervalIntegrable 0 t)
    ((hc v hv).intervalIntegrable 0 t)]
  ring

theorem physicalVelocity_controlled (δ a b t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    physicalVelocity δ b w t = controlVelocity δ a b t +
      tubeVelocityError δ (fun s => w s - controlShift δ a b s) t := by
  have hs : Continuous (controlShift δ a b) :=
    continuous_iff_continuousAt.mpr (fun s => (controlShift_hasDerivAt δ a b s).continuousAt)
  rw [tubeVelocity_sub δ t hw hs, controlShift_convolution, forcing_chart]
  unfold physicalVelocity
  ring

theorem physicalPosition_controlled (δ a b t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    physicalPosition δ a b w t = controlPosition δ a b t +
      tubePositionError δ (fun s => w s-controlShift δ a b s) t := by
  have hs : Continuous (controlShift δ a b) :=
    continuous_iff_continuousAt.mpr (fun s => (controlShift_hasDerivAt δ a b s).continuousAt)
  have hv : Continuous (controlVelocity δ a b) := by
    unfold controlVelocity controlDerivative controlPosition
    fun_prop
  have her := tubeVelocityError_continuous (δ := δ) (hw.sub hs)
  have hc (f : ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun s : ℝ => Real.exp (-(3*δ/2)*(t-s))*f s) := by fun_prop
  unfold physicalPosition tubePositionError
  simp_rw [physicalVelocity_controlled δ a b _ hw, mul_add]
  rw [intervalIntegral.integral_add ((hc _ hv).intervalIntegrable 0 t)
    ((hc _ her).intervalIntegrable 0 t)]
  have hp : Continuous (controlPosition δ a b) := by
    unfold controlPosition
    fun_prop
  rw [scalar_variation (3*δ/2) t _ _ hv hp
    (fun s => (control_satisfies_kinetic_equations δ a b s).1),
    (control_phase_jets δ a b).1]
  ring

theorem physical_brownian_box_return_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ)
    (hB : ∀ ω, Continuous (B ω))
    (hCM : SymmetricBrownianShiftBound μ B)
    {δ a b : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1)
    (ha : |a| ≤ (1:ℝ)/32) (hb : |b| ≤ (1:ℝ)/32) :
    ENNReal.ofReal (Real.exp (-(25:ℝ)/2)) * μ {ω | SymmetricTube (B ω)}
      ≤ μ {ω | KineticBoxReturn (physicalPosition δ a b (B ω)) (physicalVelocity δ b (B ω))} :=
  brownian_box_return_lower μ B _ _ hCM hd ha hb
    (fun ω t => physicalPosition_controlled δ a b t (hB ω))
    (fun ω t => physicalVelocity_controlled δ a b t (hB ω))

end XuLargeN
