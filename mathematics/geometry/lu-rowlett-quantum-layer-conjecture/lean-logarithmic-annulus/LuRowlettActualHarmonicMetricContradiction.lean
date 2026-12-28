import LuRowlettActualMetricPointwise
import LuRowlettHarmonicObstruction
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

abbrev Vector3:=EuclideanSpace ℝ (Fin 3)

def coordinateDerivativeVector (Y:Fin 3→ℂ→ℝ) (e:ℂ) (w:ℂ) : Vector3 :=
  WithLp.toLp 2 (fun i=>fderiv ℝ (Y i) w e)

theorem coordinateDerivativeVectorContinuous (Y:Fin 3→ℂ→ℝ) (e:ℂ)
    (hY:∀ i,ContDiffOn ℝ 2 (Y i) annulus) :
    ContinuousOn (coordinateDerivativeVector Y e) annulus := by
  have ho:IsOpen annulus:=LuRowlettActual.open_annulus
  have hc:ContinuousOn (fun w=>fun i=>fderiv ℝ (Y i) w e) annulus:=
    continuousOn_pi.mpr (fun i=>
      ((hY i).continuousOn_fderiv_of_isOpen ho (by norm_num)).clm_apply continuousOn_const)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp_continuousOn hc

/-- The actual signed annular metric and local strong gradient extraction imply
the previously verified smooth harmonic annulus obstruction. This theorem
leaves the weak-to-smooth harmonic regularity and extraction as explicit inputs,
rather than assuming a global strong limit or a pointwise metric identity. -/
theorem actualHarmonicMetricContradiction (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hlo:-2<γ) (hhi:γ≤ -1)
    {ι:Type*} (l:Filter ι) [l.NeBot] (rad:ι→{r:ℝ // 0<r}) (hrad:Tendsto rad l positiveRadiusFilter)
    (u v:ι→ℂ→Vector3) (Y:Fin 3→ℂ→ℝ)
    (hY:∀ i,ContDiffOn ℝ 2 (Y i) annulus)
    (hLap:∀ i z,z∈annulus →
      fderiv ℝ (fderiv ℝ (Y i)) z 1 1+fderiv ℝ (fderiv ℝ (Y i)) z Complex.I Complex.I=0)
    (hlocal:∀ z∈annulus,∃ U:Set ℂ,z∈U ∧ U⊆annulus ∧ IsOpen U ∧
      (∀ i,MemLp (u i) 2 (volume.restrict U)) ∧
      (∀ i,MemLp (v i) 2 (volume.restrict U)) ∧
      MemLp (coordinateDerivativeVector Y 1) 2 (volume.restrict U) ∧
      MemLp (coordinateDerivativeVector Y Complex.I) 2 (volume.restrict U) ∧
      Tendsto (fun i=>∫ w in U,‖u i w-coordinateDerivativeVector Y 1 w‖^2) l (𝓝 0) ∧
      Tendsto (fun i=>∫ w in U,‖v i w-coordinateDerivativeVector Y Complex.I w‖^2) l (𝓝 0) ∧
      (∀ i,∀ᵐ w∂(volume.restrict U),‖u i w‖^2=unsmoothedNormalizedMetric μ h f γ (rad i).val w) ∧
      (∀ i,∀ᵐ w∂(volume.restrict U),‖v i w‖^2=unsmoothedNormalizedMetric μ h f γ (rad i).val w) ∧
      (∀ i,∀ᵐ w∂(volume.restrict U),⟪u i w,v i w⟫_ℝ=0)) : False := by
  have hp:∀ z∈annulus,
      ⟪coordinateDerivativeVector Y 1 z,coordinateDerivativeVector Y 1 z⟫_ℝ=‖z‖^(2*γ) ∧
      ⟪coordinateDerivativeVector Y Complex.I z,coordinateDerivativeVector Y Complex.I z⟫_ℝ=‖z‖^(2*γ) ∧
      ⟪coordinateDerivativeVector Y 1 z,coordinateDerivativeVector Y Complex.I z⟫_ℝ=0:=by
    intro z hz
    obtain ⟨U,hzU,hU,hUo,hu,hv,hu',hv',hut,hvt,hun,hvn,huv⟩:=hlocal z hz
    have huC:ContinuousOn (coordinateDerivativeVector Y 1) U:=(coordinateDerivativeVectorContinuous Y 1 hY).mono hU
    have hvC:ContinuousOn (coordinateDerivativeVector Y Complex.I) U:=(coordinateDerivativeVectorContinuous Y Complex.I hY).mono hU
    have hx:=actualMetricPairingPointwise μ h0 R hμ h f hm hc fm fc hf0 γ (by linarith) U hU hUo l rad hrad
      u u _ _ hu hu hu' hu' huC huC hut hut 1
      (fun i=>(hun i).mono (fun w hw=>by rw [real_inner_self_eq_norm_sq,hw,one_mul])) hun z hzU
    have hy:=actualMetricPairingPointwise μ h0 R hμ h f hm hc fm fc hf0 γ (by linarith) U hU hUo l rad hrad
      v v _ _ hv hv hv' hv' hvC hvC hvt hvt 1
      (fun i=>(hvn i).mono (fun w hw=>by rw [real_inner_self_eq_norm_sq,hw,one_mul])) hvn z hzU
    have hxy:=actualMetricPairingPointwise μ h0 R hμ h f hm hc fm fc hf0 γ (by linarith) U hU hUo l rad hrad
      u v _ _ hu hv hu' hv' huC hvC hut hvt 0
      (fun i=>(huv i).mono (fun w hw=>by rw [hw,zero_mul])) hvn z hzU
    exact ⟨by simpa using hx,by simpa using hy,by simpa using hxy⟩
  apply LuRowlettActual.actual_harmonic_conformal_annulus_obstruction Y γ hlo hhi hY hLap
  · intro z hz
    have hx:=(hp z hz).1
    rw [real_inner_self_eq_norm_sq,PiLp.norm_sq_eq_of_L2] at hx
    simpa [coordinateDerivativeVector,Real.norm_eq_abs,sq_abs,show 2*γ=γ*2 by ring,
      Real.rpow_mul (norm_nonneg z),Real.rpow_two] using hx
  · intro z hz
    have hy:=(hp z hz).2.1
    rw [real_inner_self_eq_norm_sq,PiLp.norm_sq_eq_of_L2] at hy
    simpa [coordinateDerivativeVector,Real.norm_eq_abs,sq_abs,show 2*γ=γ*2 by ring,
      Real.rpow_mul (norm_nonneg z),Real.rpow_two] using hy
  · intro z hz
    have hxy:=(hp z hz).2.2
    rw [PiLp.inner_apply] at hxy
    simpa [coordinateDerivativeVector,RCLike.inner_apply,mul_comm] using hxy

#print axioms coordinateDerivativeVectorContinuous
#print axioms actualHarmonicMetricContradiction
end
end LuRowlettLogPotential
