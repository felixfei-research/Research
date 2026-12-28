import ASEPActualPhysicalBallStripMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem actualOrbitSpectrumFinite (u:OrbitSeq) (s:Finset ℤ) (hs:∀ p,p∉s→u p=0):
    (momentumSpectrum u:MomentumCircle→ℂ)=ᵐ[AddCircle.haarAddCircle] fun z=>∑ p∈s,u p*fourier p z:=by
  classical
  have he:u=∑ p∈s,lp.single 2 p (u p):=by
    apply lp.ext;funext q
    rw [lp.coeFn_sum,Finset.sum_apply]
    simp_rw [lp.single_apply,Pi.single_apply]
    by_cases hq:q∈s
    · rw [Finset.sum_eq_single q (fun p hp hpq=>by simp [Ne.symm hpq]) (fun h=>False.elim (h hq))]
      simp
    · rw [hs q hq]
      symm
      exact Finset.sum_eq_zero (fun p hp=>by have hpq:p≠q:=fun he=>hq (he▸hp);simp [Ne.symm hpq])
  unfold momentumSpectrum
  change ((fourierBasis (T:=2*Real.pi)).repr.symm u:MomentumCircle→ℂ)=ᵐ[AddCircle.haarAddCircle] _
  have hx:(fourierBasis (T:=2*Real.pi)).repr.symm u=∑ p∈s,u p • (fourierBasis (T:=2*Real.pi)) p:=by
    conv_lhs=>rw [he]
    rw [map_sum]
    apply Finset.sum_congr rfl;intro p hp
    rw [←show (u p:ℂ)•(1:ℂ)=u p by simp,lp.single_smul,map_smul,HilbertBasis.repr_symm_single]
    simp
  rw [hx]
  have hsum (t:Finset ℤ): (↑↑(∑ q∈t,u q • (fourierBasis (T:=2*Real.pi)) q):MomentumCircle→ℂ)=ᵐ[AddCircle.haarAddCircle] fun z=>∑ q∈t,u q*fourier q z:=by
    induction t using Finset.induction_on with
    | empty => simpa using (Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle:Measure MomentumCircle))
    | insert i t hit iht =>
      rw [Finset.sum_insert hit]
      have hb: ((fourierBasis (T:=2*Real.pi)) i:MomentumCircle→ℂ)=ᵐ[AddCircle.haarAddCircle] fourier i:=by rw [coe_fourierBasis];exact coeFn_fourierLp 2 i
      filter_upwards [Lp.coeFn_add (u i • (fourierBasis (T:=2*Real.pi)) i) (∑ q∈t,u q • (fourierBasis (T:=2*Real.pi)) q),Lp.coeFn_smul (u i) (fourierBasis i),iht,hb] with z h1 h2 h3 h4
      rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h3,h4,Finset.sum_insert hit]
  exact hsum s

theorem actualFiniteOrbitBandOutput (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi) (u:OrbitSeq) (s:Finset ℤ) (hs:∀ p,p∉s→u p=0):
    (∑' p:ℤ,‖actualOrbitMomentumProjection δ u p‖^2)≤
      (s.card:ℝ)*(δ/Real.pi)*(∑' p:ℤ,‖u p‖^2):=by
  let T:=∑ p∈s,‖u p‖^2
  have hT:T=∑' p:ℤ,‖u p‖^2:=by
    symm
    exact tsum_eq_sum (fun p hp=>by rw [hs p hp];simp)
  have hT0:0≤T:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hU:∀ᵐ z:MomentumCircle ∂AddCircle.haarAddCircle,‖momentumSpectrum u z‖^2≤(s.card:ℝ)*T:=by
    filter_upwards [actualOrbitSpectrumFinite u s hs] with z hz
    rw [hz]
    have h:=norm_sum_le s (fun p=>u p*fourier p z)
    have hf (p:ℤ):‖fourier p z‖=1:=by rw [fourier_apply];exact Circle.norm_coe _
    simp_rw [norm_mul,hf,mul_one] at h
    have h1:(∑ p∈s,‖u p‖)^2≤(s.card:ℝ)*T:=by
      have h:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _=> (1:ℝ)) (fun p=>‖u p‖)
      simpa [T] using h
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).2 h).trans h1
  rw [←actualSpectrumParseval]
  unfold actualOrbitMomentumProjection
  rw [momentumSpectrum_inverse]
  have hL2:Integrable (fun z:MomentumCircle=>‖bandSpectrum δ (momentumSpectrum u) z‖^2) AddCircle.haarAddCircle:=by
    have h:=(Lp.memLp (bandSpectrum δ (momentumSpectrum u))).integrable_norm_rpow (by norm_num) (by norm_num: (2:ℝ≥0∞)≠⊤)
    simpa using h
  have hi:Integrable ((momentumBand δ).indicator (fun _:MomentumCircle=>(s.card:ℝ)*T)) AddCircle.haarAddCircle:=
    (integrable_const _).indicator (momentumBand_measurable δ)
  apply (integral_mono_ae hL2 hi _).trans
  · rw [integral_indicator (momentumBand_measurable δ),integral_const,smul_eq_mul]
    have hvol:(AddCircle.haarAddCircle.restrict (momentumBand δ)).real Set.univ=δ/Real.pi:=by unfold Measure.real;rw [Measure.restrict_apply_univ];exact momentumBand_haar δ hδ0 hδ
    rw [hvol]
    rw [←hT]
    ring_nf
    exact le_rfl
  · filter_upwards [hU,bandSpectrum_ae δ (momentumSpectrum u)] with z hz hb
    rw [hb]
    by_cases h:z∈momentumBand δ
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h];exact hz
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h];simp

#print axioms actualOrbitSpectrumFinite
#print axioms actualFiniteOrbitBandOutput
end
end ASEPTwoPin
