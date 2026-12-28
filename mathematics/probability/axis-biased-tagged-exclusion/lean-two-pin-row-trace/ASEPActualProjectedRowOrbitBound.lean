import ASEPActualCircleFourierProjection
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualProjectedCoeffSq (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi) (u:OrbitSeq) (k:ℤ) :
    ‖actualOrbitMomentumProjection δ u k‖^2≤(δ/Real.pi)*(∑' j:ℤ,‖u j‖^2) :=by
  let v:=momentumSpectrum u
  let μ:Measure MomentumCircle:=AddCircle.haarAddCircle
  let ν:=μ.restrict (momentumBand δ)
  have huv : MemLp v 2 ν:=(Lp.memLp v).restrict _
  have h:=norm_integral_le_integral_norm (μ:=ν) (fun t=>fourier (-k) t*v t)
  have hn (t:MomentumCircle):‖fourier (-k) t‖=1:=by rw [fourier_apply];exact Circle.norm_coe _
  simp only [norm_mul,hn,one_mul] at h
  have h2 : Real.HolderConjugate (2:ℝ) 2:=by norm_num [Real.holderConjugate_iff]
  have hha : MemLp (fun t=>‖v t‖) (ENNReal.ofReal 2) ν:=by simpa using huv.norm
  have hb : MemLp (fun _:MomentumCircle=>(1:ℝ)) (ENNReal.ofReal 2) ν:=memLp_const 1
  have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ν) h2
    (Filter.Eventually.of_forall fun t=>norm_nonneg (v t)) (Filter.Eventually.of_forall fun _=>zero_le_one) hha hb
  simp only [mul_one,integral_const,smul_eq_mul] at hh
  norm_num at hh
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hh
  have hbnd : ν.real Set.univ = δ/Real.pi:=by
    unfold ν μ Measure.real
    rw [Measure.restrict_apply_univ]
    exact momentumBand_haar δ hd0 hd
  have hspec: (∫ t,‖v t‖^2 ∂ν) ≤ ∑' j:ℤ,‖u j‖^2:=by
    rw [←actualSpectrumParseval u]
    apply integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _=>sq_nonneg _) 
    have hi:Integrable (fun t=>‖v t‖ ^ (2:ℝ≥0∞).toReal) μ:=(Lp.memLp v).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using hi
  rw [actualProjectedCoeff]
  have hs: ‖∫ t,fourier (-k) t*v t ∂ν‖≤√(∫ t,‖v t‖^2 ∂ν)*√(ν.real Set.univ):=h.trans hh
  have hsq:= (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hs
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun t=>sq_nonneg _),hbnd,Real.sq_sqrt (div_nonneg hd0 Real.pi_pos.le)] at hsq
  apply hsq.trans
  calc
    _ ≤ (∑' j:ℤ,‖u j‖^2)*(δ/Real.pi):=mul_le_mul_of_nonneg_right hspec (div_nonneg hd0 Real.pi_pos.le)
    _ = _ := mul_comm _ _

theorem actualProjectedOrbitHitMass (B:Finset Site) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi) (u:OrbitSeq) :
    ∑ k∈rowHitShifts B ({-1,0}:Finset ℤ), ‖actualOrbitMomentumProjection δ u k‖^2≤
       (2*(B.card:ℝ)*(δ/Real.pi)) * (∑' j:ℤ,‖u j‖^2) :=by
  calc
    _ ≤ ∑ _k∈rowHitShifts B ({-1,0}:Finset ℤ), (δ/Real.pi)*(∑' j:ℤ,‖u j‖^2):=
      Finset.sum_le_sum fun k _=>actualProjectedCoeffSq δ hd0 hd u k
    _ = ((rowHitShifts B ({-1,0}:Finset ℤ)).card:ℝ)*((δ/Real.pi)*(∑' j:ℤ,‖u j‖^2)):=by simp
    _ ≤ (2*(B.card:ℝ))*((δ/Real.pi)*(∑' j:ℤ,‖u j‖^2)):=by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast actualConveyorRowOrbitCard B
      · positivity
    _ = _ :=by ring

#print axioms actualProjectedCoeffSq
#print axioms actualProjectedOrbitHitMass
end
end ASEPTwoPin
