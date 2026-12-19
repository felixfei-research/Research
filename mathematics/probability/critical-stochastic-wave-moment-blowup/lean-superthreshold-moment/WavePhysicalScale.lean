import BCCWave
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open BCCCloud MeasureTheory Set
open scoped Topology Interval
namespace CriticalWave

noncomputable def spatialScale (L : ℝ) (x y z : R3) := L • (z-x)+y

noncomputable def potentialScale (V : R3→ℝ) (L : ℝ) (x y z : R3) :=
  L^2 * V (spatialScale L x y z)

theorem scaled_jump (L r : ℝ) (x y z : R3) (p : ℝ×ℝ) :
    spatialScale L x y (jump r z p)=jump (L*r) (spatialScale L x y z) p := by
  unfold spatialScale jump
  rw [add_sub_right_comm,smul_add,mul_smul]
  abel

theorem physical_wave_iterate_scale (V : R3→ℝ) (L : ℝ) (x y : R3) (n : ℕ) (t : ℝ) (z : R3) :
    duhamelIter (potentialScale V L x y) n (t,z)=
    duhamelIter V n (L*t,spatialScale L x y z) := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih =>
    unfold duhamelIter duhamel
    have he (s : ℝ) : integrand (potentialScale V L x y) (duhamelIter (potentialScale V L x y) n) ((t,z),s)=
        L * integrand V (duhamelIter V n) ((L*t,spatialScale L x y z),L*s) := by
      unfold integrand
      dsimp only
      simp_rw [ih]
      unfold potentialScale
      simp_rw [scaled_jump,← mul_sub,mul_assoc (L^2)]
      rw [integral_const_mul]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral.smul_integral_comp_mul_left
      (fun s=>integrand V (duhamelIter V n) ((L*t,spatialScale L x y z),s))
      (a:=0) (b:=t) L
    simpa [smul_eq_mul] using h

theorem physical_wave_displacement_scale (V : R3→ℝ) (L : ℝ) (x y : R3) (t : ℝ) :
    displacement (potentialScale V L x y) (t,x)=displacement V (L*t,y) := by
  unfold displacement
  simp_rw [physical_wave_iterate_scale]
  simp [spatialScale]

noncomputable def noiseEnergy (h : R3→ℝ) := ∫ z,(h z)^2

theorem physical_noise_energy_scale (h : R3→ℝ) {L : ℝ} (hL : 0<L) (x y : R3) :
    noiseEnergy (potentialScale h L x y)=L*noiseEnergy h := by
  unfold noiseEnergy potentialScale spatialScale
  simp only [mul_pow]
  rw [integral_const_mul]
  have hshift : (∫ z : R3,(h (L • (z-x)+y))^2)=∫ z : R3,(h (L • z+y))^2 := by
    simpa only [sub_eq_add_neg] using
      MeasureTheory.integral_add_right_eq_self (μ:=volume) (fun z : R3 => (h (L • z+y))^2) (-x)
  rw [hshift,Measure.integral_comp_smul_of_nonneg volume (fun z : R3 => (h (z+y))^2) L (hR:=hL.le)]
  simp only [smul_eq_mul, finrank_euclideanSpace_fin]
  rw [MeasureTheory.integral_add_right_eq_self (fun z : R3 => (h z)^2) y]
  field_simp [hL.ne']

theorem actual_potential_commutes_with_tilt_scale (theta L : ℝ) (h : R3→ℝ) (x y : R3) :
    (fun z => Real.sqrt theta*potentialScale h L x y z) =
      potentialScale (fun z => Real.sqrt theta*h z) L x y := by
  funext z
  unfold potentialScale
  ring

structure WaveTest where
  val : R3→ℝ
  continuous : Continuous val
  compact : HasCompactSupport val
  nonneg : ∀ x,0≤val x

instance : CoeFun WaveTest (fun _ => R3→ℝ) := ⟨WaveTest.val⟩

theorem noiseEnergy_nonneg (h : WaveTest) : 0≤noiseEnergy h := integral_nonneg fun _ => sq_nonneg _

set_option maxHeartbeats 800000 in
noncomputable def waveTestScale (h : WaveTest) {L : ℝ} (hL : 0<L) (x y : R3) : WaveTest where
  val := potentialScale h L x y
  continuous := by
    unfold potentialScale spatialScale
    exact continuous_const.mul (h.continuous.comp (((continuous_id.sub continuous_const).const_smul L).add continuous_const))
  compact := by
    let e : R3 ≃ₜ R3 := ((Homeomorph.addRight (-x)).trans (Homeomorph.smul (Units.mk0 L hL.ne'))).trans
      (Homeomorph.addRight y)
    have hh := h.compact.comp_homeomorph e
    have he : (fun z=>h (spatialScale L x y z)) = h.val ∘ e := by
      funext z
      simp [e,spatialScale,sub_eq_add_neg]
    change HasCompactSupport ((fun _ => L^2) * (fun z=>h (spatialScale L x y z)))
    rw [he]
    exact hh.mul_left
  nonneg z := mul_nonneg (sq_nonneg _) (h.nonneg _)

theorem waveTestScale_energy (h : WaveTest) {L : ℝ} (hL : 0<L) (x y : R3) :
    noiseEnergy (waveTestScale h hL x y) = L*noiseEnergy h :=
  physical_noise_energy_scale h hL x y

end CriticalWave
