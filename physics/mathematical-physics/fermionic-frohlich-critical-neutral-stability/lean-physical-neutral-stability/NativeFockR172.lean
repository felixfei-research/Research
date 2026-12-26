import NativeFockR171
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Metric Function Real
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable (X:Type*)[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable (V:Type*)[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure][μ.Regular]

def physicalMomentumScale:ℝ:=(2*Real.pi)⁻¹

theorem physical_momentum_scale_pos:0<physicalMomentumScale:=by
  unfold physicalMomentumScale
  positivity

/-- Standard physics momentum normalization: k=2π ξ, with the actual
Jacobian factor sqrt((2π)^(-dimension)); this acts on ordinary d k measure,
not a redefined Fourier-frequency measure. -/
def physicalMomentumPartialUnitary:JointComplexL2 X V μ≃ₗᵢ[ℂ]JointComplexL2 X V μ:=
  (physicalPartialLpUnitary X V μ).trans (physicalDilationUnitary μ physical_momentum_scale_pos)

def physicalMomentumIntegral (f:X×V→ℂ)(z:X×V):ℂ:=
  (physicalDilationFactor V physicalMomentumScale:ℂ) •
    ∫y:V,Complex.exp (↑(-inner ℝ y z.2)*Complex.I)•f (z.1,y)

theorem physical_momentum_phase_exact (f:X×V→ℂ)(z:X×V):
    (physicalDilationFactor V physicalMomentumScale:ℂ) • physicalPartialFourier f (physicalJointDilation physicalMomentumScale z)=
      physicalMomentumIntegral X V f z:=by
  unfold physicalMomentumIntegral physicalPartialFourier physicalJointDilation
  rw [Real.fourierIntegral_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  congr 2
  have H:(-2*Real.pi*inner ℝ y (physicalMomentumScale•z.2))= -inner ℝ y z.2:=by
    rw [real_inner_smul_right]
    unfold physicalMomentumScale
    have h:2*Real.pi≠0:=by positivity
    field_simp
  rw [H]

theorem physical_momentum_partial_compact_ae (f:physicalCompactSchwartz X V):
    physicalMomentumPartialUnitary X V μ (physicalCompactToLp X V μ f)=ᵐ[μ.prod (volume:Measure V)]
      physicalMomentumIntegral X V f.1:=by
  let U:=physicalPartialLpUnitary X V μ
  let F:=physicalCompactToLp X V μ f
  let r:=physicalMomentumScale
  have hr:0<r:=physical_momentum_scale_pos
  have h0:=physical_partial_Lp_unitary_compact_ae X V μ f
  have h1:∀ᵐ z ∂μ.prod (volume:Measure V),U F (physicalJointDilation r z)=physicalPartialFourier f.1 (physicalJointDilation r z):=
    (physical_joint_dilation_quasi μ hr).ae_eq_comp h0
  filter_upwards [h1,physical_dilation_ae μ hr (U F)] with z hz hd
  change physicalDilationLp μ hr (U F) z=physicalMomentumIntegral X V f.1 z
  rw [hd]
  unfold physicalDilationRaw
  rw [hz,physical_momentum_phase_exact]

variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem physical_flat_phonon_dimension (n:ℕ):Module.finrank ℝ (FlatPhonon n)=3*n:=by
  simp [FlatPhonon,Nat.mul_comm]

theorem physical_momentum_phonon_factor_sq (n:ℕ):
    (physicalDilationFactor (FlatPhonon n) physicalMomentumScale)^2=(2*Real.pi)^(-(3*n:ℤ)):=by
  rw [physical_dilation_factor_sq physical_momentum_scale_pos,physical_flat_phonon_dimension]
  unfold physicalMomentumScale
  rw [inv_pow,zpow_neg]
  have H:(3*(n:ℤ))=((3*n:ℕ):ℤ):=by norm_cast
  rw [H,zpow_natCast]

local instance:Measure.IsAddHaarMeasure (particleVolume ι):=by rw [particleVolume_eq_volume];infer_instance
local instance:Measure.Regular (particleVolume ι):=Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

def physicalSectorScalarMomentumFourier (n:ℕ):Lp ℂ 2 (physicalSectorMeasure ι n)≃ₗᵢ[ℂ]Lp ℂ 2 (physicalSectorMeasure ι n):=
  ((physicalJointFlatScalarChart (ι:=ι) n).symm.trans
    (physicalMomentumPartialUnitary (ι→PhysSpace) (FlatPhonon n) (particleVolume ι))).trans
      (physicalJointFlatScalarChart (ι:=ι) n)

theorem physical_sector_momentum_flat_ae (n:ℕ)(f:physicalCompactSchwartz (ι→PhysSpace) (FlatPhonon n)):
    physicalSectorScalarMomentumFourier (ι:=ι) n
      (physicalJointFlatScalarChart (ι:=ι) n (physicalCompactToLp _ _ (particleVolume ι) f))=ᵐ[physicalSectorMeasure ι n]
        (fun z=>physicalMomentumIntegral (ι→PhysSpace) (FlatPhonon n) f.1 (physicalJointFlatEquiv ι n z)):=by
  let U:=physicalMomentumPartialUnitary (ι→PhysSpace) (FlatPhonon n) (particleVolume ι)
  let C:=physicalJointFlatScalarChart (ι:=ι) n
  let F:=physicalCompactToLp _ _ (particleVolume ι) f
  change C (U (C.symm (C F)))=ᵐ[physicalSectorMeasure ι n] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have h0:=physical_momentum_partial_compact_ae (ι→PhysSpace) (FlatPhonon n) (particleVolume ι) f
  have h1:∀ᵐ z ∂physicalSectorMeasure ι n,U F (physicalJointFlatEquiv ι n z)=
      physicalMomentumIntegral (ι→PhysSpace) (FlatPhonon n) f.1 (physicalJointFlatEquiv ι n z):=
    (physical_joint_flat_preserving ι n).quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [h1,Lp.coeFn_compMeasurePreserving (U F) (physical_joint_flat_preserving ι n)] with z hz hC
  change C (U F) z=U F (physicalJointFlatEquiv ι n z) at hC
  rw [hC,hz]

end NeutralFrohlichFock
