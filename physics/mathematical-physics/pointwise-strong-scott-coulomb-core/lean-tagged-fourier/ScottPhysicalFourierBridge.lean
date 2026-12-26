import ScottFourierLaplacian
import ScottSpectrumPhysical
import ScottSpectralRepresentative

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Topology BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def radianScale : ℝ := 2*Real.pi

theorem radianScale_ge_one : 1≤radianScale :=by
  unfold radianScale
  linarith [Real.two_le_pi]

theorem radianScale_pos : 0<radianScale :=lt_of_lt_of_le zero_lt_one radianScale_ge_one

def radianAmplitude (F:Space→H)(k:Space):H :=
  (radianScale^3)⁻¹ • F (radianScale⁻¹ • k)

theorem radianAmplitude_norm (F:Space→H)(k:Space):
    ‖radianAmplitude F k‖=(radianScale^3)⁻¹*‖F (radianScale⁻¹ • k)‖ :=by
  rw [radianAmplitude,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos radianScale_pos 3))]

theorem radianLap_norm (F:Space→H)(k:Space):
    lapAmp (radianAmplitude F) k=(radianScale^3)⁻¹ * (radianScale^2*lapAmp F (radianScale⁻¹ • k)) :=by
  have hP:=radianScale_pos
  unfold lapAmp
  rw [radianAmplitude_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hP)]
  field_simp [hP.ne']

theorem radian_change_volume {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f:Space→V):
    (∫ k:Space,f (radianScale⁻¹ • k))=radianScale^3 • ∫ k:Space,f k :=by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f radianScale_pos.le]
  simp [finrank_euclideanSpace_fin]

theorem radian_fourier_synthesis (F:Space→H)(x:Space):
    fourierSynthesis (radianAmplitude F) x=𝓕⁻ F x :=by
  have hP:=radianScale_pos
  let f:Space→H:=fun w=>(starRingEnd ℂ) (canonicalPhase w x) • F w
  have hE:∀ k:Space,fourierPhase k x • radianAmplitude F k=(radianScale^3)⁻¹ • f (radianScale⁻¹ • k):=by
    intro k
    unfold radianAmplitude f
    rw [smul_comm,canonicalPhase_conj_inv]
    have hp:fourierPhase k x=Complex.exp ((↑(2*Real.pi*⟪radianScale⁻¹ • k,x⟫_ℝ):ℂ)*I):=by
      unfold fourierPhase
      congr 1
      rw [real_inner_smul_left]
      have hh:2*Real.pi*(radianScale⁻¹*⟪k,x⟫_ℝ)=⟪k,x⟫_ℝ:=by
        change radianScale*(radianScale⁻¹*⟪k,x⟫_ℝ)=_
        rw [←mul_assoc,mul_inv_cancel₀ hP.ne',one_mul]
      rw [hh]
    rw [hp]
  unfold fourierSynthesis
  simp_rw [hE]
  rw [integral_smul,radian_change_volume,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hP.ne'),one_smul]
  exact (actual_inverse_phase F x).symm

theorem radian_actual_spectral_data (G T:Space→H)(hG:Integrable G)(hGL:MemLp G 2 volume)
    (hT:Integrable T)(hTL:MemLp T 2 volume)
    (hMult:∀ k,𝓕 T k=lapMultiplier k • 𝓕 G k):
    let A:=radianAmplitude (𝓕 G)
    MemLp A 2 volume ∧ MemLp (lapAmp A) 2 volume ∧
      (∫ k:Space,‖A k‖^2)=(radianScale^3)⁻¹*(∫ x:Space,‖G x‖^2) ∧
      (∫ k:Space,lapAmp A k^2)=(radianScale^3)⁻¹*(∫ x:Space,‖T x‖^2) ∧
      G=ᵐ[volume] fourierSynthesis A :=by
  dsimp
  have hP:=radianScale_pos
  have hc:0<(radianScale^3)⁻¹:=inv_pos.mpr (pow_pos hP _)
  have hFG:=actual_hilbert_plancherel G hG hGL
  have hFT:=actual_hilbert_plancherel T hT hTL
  have hM:∀ k:Space,‖𝓕 T k‖=radianScale^2*lapAmp (𝓕 G) k:=by
    intro k
    rw [hMult,norm_smul,Real.norm_of_nonneg (by unfold lapMultiplier; positivity),lapMultiplier,lapAmp,radianScale]
    ring
  have hFGL:MemLp (lapAmp (𝓕 G)) 2 volume:=by
    convert (hFT.1.norm.const_mul ((radianScale^2)⁻¹)) using 1
    funext k
    rw [hM,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hP.ne'),one_mul]
  have hFGI:Integrable (𝓕 G):=amp_integrable _ hFG.1.1 (weighted_from_two_memLp _ hFG.1 hFGL)
  have hAeq:∀ k:Space,‖radianAmplitude (𝓕 G) k‖=(radianScale^3)⁻¹*‖𝓕 G (radianScale⁻¹ • k)‖:=radianAmplitude_norm _
  have hLeq:∀ k:Space,lapAmp (radianAmplitude (𝓕 G)) k=(radianScale^3)⁻¹*‖𝓕 T (radianScale⁻¹ • k)‖:=by
    intro k
    rw [radianLap_norm,hM]
  have hAc:Continuous (radianAmplitude (𝓕 G)):=by
    unfold radianAmplitude
    apply Continuous.const_smul
    exact (canonicalFourier_continuous G hG).comp (continuous_const.smul continuous_id)
  have hLc:Continuous (lapAmp (radianAmplitude (𝓕 G))):=continuous_norm.pow 2 |>.mul hAc.norm
  have hAi:Integrable (fun k:Space=>‖radianAmplitude (𝓕 G) k‖^2):=by
    simp_rw [hAeq,mul_pow]
    exact (((memLp_two_iff_integrable_sq_norm hFG.1.1).mp hFG.1).comp_smul (inv_ne_zero hP.ne')).const_mul _
  have hLi:Integrable (fun k:Space=>‖lapAmp (radianAmplitude (𝓕 G)) k‖^2):=by
    have hp:∀ k,0≤lapAmp (radianAmplitude (𝓕 G)) k:=fun k=>by unfold lapAmp;positivity
    simp_rw [Real.norm_of_nonneg (hp _),hLeq,mul_pow]
    exact (((memLp_two_iff_integrable_sq_norm hFT.1.1).mp hFT.1).comp_smul (inv_ne_zero hP.ne')).const_mul _
  refine ⟨(memLp_two_iff_integrable_sq_norm hAc.aestronglyMeasurable).mpr hAi,
    (memLp_two_iff_integrable_sq_norm hLc.aestronglyMeasurable).mpr hLi,?_,?_,?_⟩
  · simp_rw [hAeq,mul_pow]
    rw [integral_const_mul,radian_change_volume (fun w=>‖𝓕 G w‖^2),smul_eq_mul,hFG.2]
    field_simp [hP.ne']
  · simp_rw [hLeq,mul_pow]
    rw [integral_const_mul,radian_change_volume (fun w=>‖𝓕 T w‖^2),smul_eq_mul,hFT.2]
    field_simp [hP.ne']
  · have hinv:=actual_hilbert_fourier_inversion_ae G hG hGL hFGI
    filter_upwards [hinv] with x hx
    rw [radian_fourier_synthesis]
    exact hx.symm

end
end ScottFourier
#print axioms ScottFourier.radian_fourier_synthesis
#print axioms ScottFourier.radian_actual_spectral_data
