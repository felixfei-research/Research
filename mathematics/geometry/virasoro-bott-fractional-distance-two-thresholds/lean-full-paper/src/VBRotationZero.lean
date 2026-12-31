import VBPulseLength
import SmoothDistance
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCollapse

def vbRotation (θ : ℝ) : SmoothLift where
  f := fun x=>x+θ
  inv := fun x=>x-θ
  leftInv x := by ring
  rightInv x := by ring
  smooth := contDiff_id.add contDiff_const
  smoothInv := contDiff_id.sub contDiff_const
  jacPos x := by
    have H : HasDerivAt (fun y : ℝ=>y+θ) 1 x := (hasDerivAt_id x).add_const θ
    rw [H.deriv]; norm_num
  equivariant x := by ring

theorem vb_path_cast {a b a' b' : SmoothLift} (p : BasePath a b)
    (ha : a=a') (hb : b=b') (hp : p.JointSmooth) (s : ℝ) :
    (ha ▸ hb ▸ p : BasePath a' b').JointSmooth ∧ (ha ▸ hb ▸ p : BasePath a' b').length s=p.length s := by
  cases ha
  cases hb
  exact ⟨hp,rfl⟩

theorem vb_rotation_length (N : ℕ) {θ : ℝ} (hθ : 0≤θ) :
    ∃ p : BasePath SmoothLift.idLift (vbRotation θ), p.JointSmooth ∧
    p.length (1/2) ≤ ENNReal.ofReal (turn+θ) *
      ENNReal.ofReal (Real.sqrt (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)) := by
  obtain ⟨a,ha,he⟩ := vb_pulse_T_tune N hθ
  have hT : 0<vbPulseT N a := by rw [he]; unfold turn; positivity
  let l := vbPulseLeg N a ha.1 ha.2 (vbPulseT N a) hT
  have hs : l.JointSmooth := vb_pulse_leg_smooth ..
  have h0 : l.lift 0=SmoothLift.idLift := by
    apply SmoothLift.ext_f
    funext x
    exact vb_travel_lift_zero .. 
  have h1 : l.lift l.duration=vbRotation θ := by
    apply SmoothLift.ext_f
    funext x
    change (l.lift (vbPulseT N a)).f x = x+θ
    have H := vb_travel_lift_endpoint (vb_pulse_q_smooth N ha.1 ha.2) (vb_pulse_q_pos N ha.1 ha.2) (vb_pulse_q_periodic N a) hT x
    change (l.lift (vbPulseT N a)).f x=x+(vbPulseT N a-turn) at H
    rw [H,he]
    ring
  let p : BasePath (l.lift 0) (l.lift l.duration) := .step l (.nil _)
  have hp : p.JointSmooth := ⟨hs,trivial⟩
  have hlen : p.length (1/2)≤ ENNReal.ofReal (turn+θ) * ENNReal.ofReal (Real.sqrt (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)) := by
    change l.length (1/2)+0≤_
    rw [add_zero]
    exact (vb_pulse_length_bound N a ha.1 ha.2 _ hT).trans (by rw [he])
  have H := vb_path_cast p h0 h1 hp (1/2)
  exact ⟨h0 ▸ h1 ▸ p,H.1,H.2.le.trans hlen⟩

theorem vb_rotation_zero {θ : ℝ} (hθ : 0≤θ) :
    smoothBaseDistance (1/2) SmoothLift.idLift (vbRotation θ)=0 := by
  have hh : Tendsto (fun N : ℕ => (vbHarmonic (N+1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (vb_harmonic_inf.comp (tendsto_add_atTop_nat 1))
  have hu : Tendsto (fun N : ℕ => 4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul (hh.pow 2)).add (tendsto_const_nhds.mul hh) : Tendsto _ _ _)
  have hsq : Tendsto (fun N : ℕ => Real.sqrt (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)) atTop (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hu
  have he : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.sqrt (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹))) atTop (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq
  have H : Tendsto (fun N : ℕ => ENNReal.ofReal (turn+θ)*ENNReal.ofReal (Real.sqrt (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul he (Or.inr ENNReal.ofReal_ne_top)
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds H
  intro N
  obtain ⟨p,hp,hl⟩ := vb_rotation_length N hθ
  exact (iInf_le _ ⟨p,hp⟩).trans hl

#print axioms vb_rotation_length
#print axioms vb_rotation_zero
end VirasoroFull
