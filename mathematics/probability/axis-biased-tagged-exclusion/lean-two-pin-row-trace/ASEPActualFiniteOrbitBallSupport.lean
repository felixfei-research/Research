import ASEPActualTwoPinTraceCloudIdentification
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualJointSpectrumFinite (u:JointOrbitSeq) (s:Finset (Fin 2→ℤ)) (hs:∀ p,p∉s→u p=0):
    (jointMomentumSpectrum u:UnitTorus2→ℂ)=ᵐ[volume] fun z=>∑ p∈s,u p*mFourier p z:=by
  classical
  have he:u=∑ p∈s,lp.single 2 p (u p):=by
    apply lp.ext;funext q
    rw [lp.coeFn_sum,Finset.sum_apply]
    simp_rw [lp.single_apply,Pi.single_apply]
    by_cases hq:q∈s
    · rw [Finset.sum_eq_single q (fun p hp hpq=>by simp [hpq,Ne.symm hpq]) (fun h=>False.elim (h hq))]
      simp
    · rw [hs q hq]
      symm
      exact Finset.sum_eq_zero (fun p hp=>by have hpq:p≠q:=fun he=>hq (he▸hp);simp [hpq,Ne.symm hpq])
  unfold jointMomentumSpectrum
  change (mFourierBasis.repr.symm u:UnitTorus2→ℂ)=ᵐ[volume] _
  have hx:mFourierBasis.repr.symm u=∑ p∈s,u p • mFourierBasis p:=by
    conv_lhs=>rw [he]
    rw [map_sum]
    apply Finset.sum_congr rfl;intro p hp
    rw [←show (u p:ℂ)•(1:ℂ)=u p by simp,lp.single_smul,map_smul,HilbertBasis.repr_symm_single]
    simp
  rw [hx]
  have hsum (t:Finset (Fin 2→ℤ)): (↑↑(∑ q∈t,u q • mFourierBasis q):UnitTorus2→ℂ)=ᵐ[volume] fun z=>∑ q∈t,u q*mFourier q z:=by
    induction t using Finset.induction_on with
    | empty => simpa using (Lp.coeFn_zero ℂ 2 (volume:Measure UnitTorus2))
    | insert i t hit iht =>
      rw [Finset.sum_insert hit]
      have hb: (mFourierBasis i:UnitTorus2→ℂ)=ᵐ[volume] mFourier i:=by rw [coe_mFourierBasis];exact coeFn_mFourierLp 2 i
      filter_upwards [Lp.coeFn_add (u i • mFourierBasis i) (∑ q∈t,u q • mFourierBasis q),Lp.coeFn_smul (u i) (mFourierBasis i),iht,hb] with z h1 h2 h3 h4
      rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h3,h4,Finset.sum_insert hit]
  exact hsum s

theorem actualFiniteJointOrbitBallBound (δ:ℝ) (u:JointOrbitSeq) (s:Finset (Fin 2→ℤ)) (hs:∀ p,p∉s→u p=0):
    (∑' p:Fin 2→ℤ,ENNReal.ofReal (‖actualJointBallProjection δ u p‖^2))≤
      (s.card:ℝ≥0∞)*volume (actualMomentumBall δ)*(∑' p:Fin 2→ℤ,ENNReal.ofReal (‖u p‖^2)):=by
  let T:=∑ p∈s,‖u p‖^2
  have hT:T=∑' p:Fin 2→ℤ,‖u p‖^2:=by
    symm
    exact tsum_eq_sum (fun p hp=>by rw [hs p hp];simp)
  have hT0:0≤T:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hU:∀ᵐ z:UnitTorus2 ∂volume,‖jointMomentumSpectrum u z‖^2≤(s.card:ℝ)*T:=by
    filter_upwards [actualJointSpectrumFinite u s hs] with z hz
    rw [hz]
    have h:=norm_sum_le s (fun p=>u p*mFourier p z)
    simp_rw [norm_mul,mFourier_point_norm,mul_one] at h
    have h1:(∑ p∈s,‖u p‖)^2≤(s.card:ℝ)*T:=by
      have h:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _=> (1:ℝ)) (fun p=>‖u p‖)
      simpa [T] using h
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).2 h).trans h1
  have hL2:Integrable (fun z:UnitTorus2=>‖jointMomentumSpectrum (actualJointBallProjection δ u) z‖^2) volume:=by
    have h:=(Lp.memLp (jointMomentumSpectrum (actualJointBallProjection δ u))).integrable_norm_rpow (by norm_num) (by norm_num: (2:ℝ≥0∞)≠⊤)
    simpa using h
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable _),←jointSpectrumParseval,ofReal_integral_eq_lintegral_ofReal hL2 (Eventually.of_forall fun _=>sq_nonneg _)]
  unfold actualJointBallProjection
  rw [jointMomentumSpectrum_inverse]
  have he:(∫⁻ z:UnitTorus2,ENNReal.ofReal (‖ballSpectrum δ (jointMomentumSpectrum u) z‖^2))≤
      ∫⁻ z:UnitTorus2,(actualMomentumBall δ).indicator (fun _=>ENNReal.ofReal ((s.card:ℝ)*T)) z:=by
    apply lintegral_mono_ae
    filter_upwards [hU,ballSpectrum_ae δ (jointMomentumSpectrum u)] with z hz hb
    rw [hb]
    by_cases hz':z∈actualMomentumBall δ
    · rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz'];exact ENNReal.ofReal_le_ofReal hz
    · rw [Set.indicator_of_notMem hz',Set.indicator_of_notMem hz'];simp
  apply he.trans
  rw [lintegral_indicator (actualMomentumBall_measurable δ),lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,hT,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable u)]
  rw [mul_assoc, mul_comm (∑' p:Fin 2→ℤ,ENNReal.ofReal (‖u p‖^2)),←mul_assoc]

#print axioms actualJointSpectrumFinite
#print axioms actualFiniteJointOrbitBallBound
end
end ASEPTwoPin
