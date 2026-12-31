import VBTravelLeg
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCollapse

theorem vb_norm_shift {f : ℝ→ℂ} (hc : Continuous f) (hp : Periodic f period) (s t : ℝ) :
    normSq s (fun x=>f (x-t))=normSq s f := by
  unfold normSq
  apply tsum_congr
  intro k
  have H := coeff_dvd hc hp (n:=1) (by decide) t k
  have he : faster f 1 t=(fun x=>f (x-t)) := by funext x; simp [faster]
  rw [he] at H
  simp only [Nat.cast_one,one_mul] at H
  rw [H,norm_mul,twist_norm,one_mul]

def vbPulseLeg (N : ℕ) (a : ℝ) (ha : 0≤a) (hb : a<1) (T : ℝ) (hT : 0<T) : BaseLeg :=
  vbTravelLeg (vb_pulse_q_smooth N ha hb) (vb_pulse_q_pos N ha hb) (vb_pulse_q_periodic N a) T hT

theorem vb_pulse_leg_smooth (N : ℕ) (a : ℝ) (ha : 0≤a) (hb : a<1) (T : ℝ) (hT : 0<T) :
    (vbPulseLeg N a ha hb T hT).JointSmooth := vb_travel_leg_smooth ..

theorem vb_pulse_euler (N : ℕ) (a : ℝ) (ha : 0≤a) (hb : a<1) (T : ℝ) (hT : 0<T) (t x : ℝ) :
    (vbPulseLeg N a ha hb T hT).euler t x=(a:ℂ)*(vbPeak (N+1) (x-t):ℂ) := by
  unfold vbPulseLeg
  rw [vb_travel_euler]
  simp [vbPulseQ,vbPulseDenom]

theorem vb_pulse_norm (N : ℕ) (a : ℝ) (ha : 0≤a) (hb : a<1) (T : ℝ) (hT : 0<T) (s t : ℝ) :
    normSq s ((vbPulseLeg N a ha hb T hT).euler t) ≤ normSq s (fun x=>(vbPeak (N+1) x:ℂ)) := by
  rw [show (vbPulseLeg N a ha hb T hT).euler t=(fun x=>(a:ℂ)*(vbPeak (N+1) (x-t):ℂ)) from funext (vb_pulse_euler N a ha hb T hT t)]
  rw [normSq_mul_const, vb_norm_shift (f:=fun x=>(vbPeak (N+1) x:ℂ)) (Complex.continuous_ofReal.comp (vb_peak_smooth _).continuous)
    (fun x=>congrArg Complex.ofReal (vb_peak_periodic (N+1) x))]
  apply mul_le_of_le_one_left' 
  rw [Complex.norm_real,Real.norm_of_nonneg ha]
  simpa using ENNReal.ofReal_le_ofReal (show a^2≤1 by nlinarith only [ha,hb,mul_le_mul_of_nonneg_left hb.le ha])

theorem vb_pulse_length_bound (N : ℕ) (a : ℝ) (ha : 0≤a) (hb : a<1) (T : ℝ) (hT : 0<T) :
    (vbPulseLeg N a ha hb T hT).length (1/2) ≤
    ENNReal.ofReal T * ENNReal.ofReal (Real.sqrt (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)) := by
  let R := 4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹
  have hR : 0≤R := by
    dsimp [R]
    have h := inv_nonneg.mpr (vb_harmonic_pos (Nat.succ_pos N)).le
    positivity
  let p := vbPulseLeg N a ha hb T hT
  have h (t : ℝ) : normSq (1/2) (p.euler t)≤ENNReal.ofReal R :=
    (vb_pulse_norm N a ha hb T hT (1/2) t).trans (vb_critical_norm_bound N)
  have hbnd (t : ℝ) : p.baseSpeed (1/2) t≤ENNReal.ofReal (Real.sqrt R) := by
    have hf : normSq (1/2) (p.euler t)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h t)
    unfold BaseLeg.baseSpeed
    simp only [hf,if_false]
    apply ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt _)
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h t)
    simpa [ENNReal.toReal_ofReal hR] using H
  unfold BaseLeg.length
  apply le_trans (lintegral_mono hbnd)
  change (∫⁻ _ in Icc 0 T, ENNReal.ofReal (Real.sqrt R))≤ _
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm]

#print axioms vb_norm_shift
#print axioms vb_pulse_euler
#print axioms vb_pulse_norm
#print axioms vb_pulse_length_bound
end VirasoroFull
