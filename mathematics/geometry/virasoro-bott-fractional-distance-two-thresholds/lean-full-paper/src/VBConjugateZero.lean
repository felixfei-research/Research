import VBConjugateTravel
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCollapse

def vbConjRotation (g : SmoothLift) (θ : ℝ) : SmoothLift :=
  g.rightComp ((vbRotation θ).rightComp (VirasoroCritical.SmoothLift.inverse g))

def vbConjPulseLeg (g : SmoothLift) (N : ℕ) (a : ℝ) (ha : 0≤a) (hb : a<1) (T : ℝ) (hT : 0<T) : BaseLeg :=
  vbConjTravelLeg (vb_pulse_q_smooth N ha hb) (vb_pulse_q_pos N ha hb) (vb_pulse_q_periodic N a) g T hT

theorem vb_conj_pulse_bound (g : SmoothLift) :
    ∃ K : ℝ,0≤K ∧ ∀ N a (ha : 0≤a) (hb : a<1) T (hT : 0<T),
    (vbConjPulseLeg g N a ha hb T hT).length (1/2)≤
      ENNReal.ofReal T*ENNReal.ofReal (Real.sqrt (K*(4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹))) := by
  obtain ⟨K,hK,hpush⟩ := vb_push_critical g
  refine ⟨K,hK,?_⟩
  intro N a ha hb T hT
  let R := 4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹
  have hR : 0≤R := by dsimp [R]; have H := inv_nonneg.mpr (vb_harmonic_pos (Nat.succ_pos N)).le; positivity
  let p := vbConjPulseLeg g N a ha hb T hT
  let l := vbPulseLeg N a ha hb T hT
  have h (t : ℝ) : normSq (1/2) (p.euler t)≤ENNReal.ofReal (K*R) := by
    have he : p.euler t=vbPush g (l.euler t) :=
      funext (vb_conj_travel_euler (vb_pulse_q_smooth N ha hb) (vb_pulse_q_pos N ha hb) (vb_pulse_q_periodic N a) g T hT t)
    have hf : l.euler t=(fun x=>(a:ℂ)*(vbPeak (N+1) (x-t):ℂ)) := funext (vb_pulse_euler N a ha hb T hT t)
    have hs : ContDiff ℝ ∞ (l.euler t) := by
      rw [hf]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((vb_peak_smooth (N+1)).comp (contDiff_id.sub contDiff_const)))
    have hp : Periodic (l.euler t) period := by
      rw [hf]
      intro x
      dsimp only
      rw [show x+period-t=x-t+period by ring,show vbPeak (N+1) (x-t+period)=vbPeak (N+1) (x-t) from vb_peak_periodic _ _]
    rw [he,ENNReal.ofReal_mul hK]
    exact (hpush _ hs hp).trans (mul_le_mul_left' ((vb_pulse_norm N a ha hb T hT (1/2) t).trans (vb_critical_norm_bound N)) _)
  have hbnd (t : ℝ) : p.baseSpeed (1/2) t≤ENNReal.ofReal (Real.sqrt (K*R)) := by
    have hf : normSq (1/2) (p.euler t)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h t)
    unfold BaseLeg.baseSpeed
    simp only [hf,if_false]
    apply ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt _)
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h t)
    simpa [ENNReal.toReal_ofReal (mul_nonneg hK hR)] using H
  unfold BaseLeg.length
  apply le_trans (lintegral_mono hbnd)
  change (∫⁻ _ in Icc 0 T, ENNReal.ofReal (Real.sqrt (K*R)))≤ _
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm]

theorem vb_conj_rotation_zero (g : SmoothLift) {θ : ℝ} (hθ : 0≤θ) :
    smoothBaseDistance (1/2) SmoothLift.idLift (vbConjRotation g θ)=0 := by
  obtain ⟨K,hK,hbound⟩ := vb_conj_pulse_bound g
  have hh : Tendsto (fun N : ℕ => (vbHarmonic (N+1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (vb_harmonic_inf.comp (tendsto_add_atTop_nat 1))
  have hu : Tendsto (fun N : ℕ => 4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul (hh.pow 2)).add (tendsto_const_nhds.mul hh) : Tendsto _ _ _)
  have hk : Tendsto (fun N : ℕ => K*(4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=K)).mul hu
  have hsq : Tendsto (fun N : ℕ => Real.sqrt (K*(4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹))) atTop (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hk
  have he : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.sqrt (K*(4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)))) atTop (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq
  have H : Tendsto (fun N : ℕ => ENNReal.ofReal (turn+θ)*ENNReal.ofReal (Real.sqrt (K*(4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul he (Or.inr ENNReal.ofReal_ne_top)
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds H -- replaced if unknown
  intro N
  obtain ⟨a,ha,hT⟩ := vb_pulse_T_tune N hθ
  have hTp : 0<vbPulseT N a := by rw [hT]; unfold turn; positivity
  let p := vbConjPulseLeg g N a ha.1 ha.2 (vbPulseT N a) hTp
  have hs : p.JointSmooth := vb_conj_travel_leg_smooth ..
  have h0 : p.lift 0=SmoothLift.idLift := by
    apply SmoothLift.ext_f
    funext x
    change g.f (vbTravel _ _ _ (0,g.inv x))=x
    rw [vb_travel_zero,g.rightInv]
  have h1 : p.lift p.duration=vbConjRotation g θ := by
    apply SmoothLift.ext_f
    funext x
    change g.f (vbTravel (vb_pulse_q_smooth N ha.1 ha.2) (vb_pulse_q_pos N ha.1 ha.2) (vb_pulse_q_periodic N a) (vbPulseT N a,g.inv x))=g.f (g.inv x+θ)
    rw [show vbPulseT N a=vbPrimitive (vbPulseQ N a) turn from rfl,vb_travel_endpoint]
    rw [←show vbPulseT N a=vbPrimitive (vbPulseQ N a) turn from rfl,hT]
    ring_nf
  let P : BasePath (p.lift 0) (p.lift p.duration) := .step p (.nil _)
  have hP : P.JointSmooth := ⟨hs,trivial⟩
  have Hcast := vb_path_cast P h0 h1 hP (1/2)
  apply (iInf_le _ ⟨h0 ▸ h1 ▸ P,Hcast.1⟩).trans
  rw [Hcast.2]
  change p.length (1/2)+0≤_
  rw [add_zero]
  exact (hbound N a ha.1 ha.2 _ hTp).trans (by rw [hT])

#print axioms vb_conj_rotation_zero
end VirasoroFull
