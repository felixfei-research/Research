import NativeFockR189
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {V W:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
    [NormedAddCommGroup W][InnerProductSpace ℝ W][FiniteDimensional ℝ W][MeasurableSpace W][BorelSpace W]

def physicalFourierPhase (k y:V):ℂ:=Complex.exp (↑(-inner ℝ y k)*Complex.I)

theorem physical_fourier_phase_continuous (k:V):Continuous (physicalFourierPhase k):=by
  unfold physicalFourierPhase
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_id.inner continuous_const).neg)).mul continuous_const)

theorem physical_compact_swap (v:V×W→ℂ)(hc:HasCompactSupport v):HasCompactSupport (fun z:W×V=>v (z.2,z.1)):=by
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_swap)
  intro z hz
  exact ⟨(z.2,z.1),subset_tsupport _ hz,by cases z;rfl⟩

def physicalSpectatorMomentumSchwartz (v:V×W→ℂ)
    (hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v)(k:V):𝓢(W,ℂ):=
  (physicalDilationFactor V physicalMomentumScale:ℂ)•
    physicalCompactContractionSchwartz (μ:=(volume:Measure V)) (physicalFourierPhase k)
      ((physical_fourier_phase_continuous k).locallyIntegrable (μ:=volume)) (fun z:W×V=>v (z.2,z.1))
      (hv.comp (contDiff_snd.prodMk contDiff_fst)) (physical_compact_swap v hc)

theorem physical_spectator_momentum_schwartz_apply (v:V×W→ℂ)
    (hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v)(k:V)(z:W):
    physicalSpectatorMomentumSchwartz v hv hc k z=physicalMomentumTransform (fun y=>v (y,z)) k:=by
  rw [physical_momentum_transform_phase]
  rfl

def physicalOverlapSchwartz (u:𝓢(W,ℂ))(v:V×W→ℂ)
    (hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v):𝓢(V,ℂ):=
  physicalCompactContractionSchwartz (μ:=(volume:Measure W))
    (fun z=>starRingEnd ℂ (u z)) ((Complex.conjCLE.toContinuousLinearMap.integrable_comp u.integrable).locallyIntegrable)
    v hv hc

theorem physical_overlap_schwartz_apply (u:𝓢(W,ℂ))(v:V×W→ℂ)
    (hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v)(y:V):
    physicalOverlapSchwartz u v hv hc y=∫z:W,starRingEnd ℂ (u z)*v (y,z):=rfl

/-- For genuine compact smooth joint tests, Fourier transformation of the
overlap is the inner product of the spectator Fourier transforms (pointwise
in the momentum of the removed particle). -/
theorem physical_overlap_momentum (u:𝓢(W,ℂ))(v:V×W→ℂ)
    (hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v)(k:V):
    physicalMomentumSchwartz (physicalOverlapSchwartz u v hv hc) k =
      ∫p:W,starRingEnd ℂ (physicalMomentumSchwartz u p)*
        physicalMomentumSchwartz (physicalSpectatorMomentumSchwartz v hv hc k) p:=by
  rw [physical_momentum_schwartz_pair]
  rw [physical_momentum_schwartz_apply,physical_momentum_transform_phase]
  simp_rw [physical_overlap_schwartz_apply,physical_spectator_momentum_schwartz_apply,physical_momentum_transform_phase]
  let d:=physicalDilationFactor V physicalMomentumScale
  let G:=fun z:V×W=>physicalFourierPhase k z.1*starRingEnd ℂ (u z.2)*v z
  have hGc:Continuous G:=((physical_fourier_phase_continuous k).comp continuous_fst).mul
    (Complex.continuous_conj.comp (u.continuous.comp continuous_snd)) |>.mul hv.continuous
  have hGs:HasCompactSupport G:=hc.mul_left
  have hGi:Integrable G ((volume:Measure V).prod (volume:Measure W)):=hGc.integrable_of_hasCompactSupport hGs
  -- Fubini is applied only to this genuine absolutely integrable test.
  have hFub:=integral_integral_swap (μ:=(volume:Measure V)) (ν:=(volume:Measure W)) (f:=fun y z=>G (y,z)) hGi
  change (d:ℂ)•(∫y:V,physicalFourierPhase k y*(∫z:W,starRingEnd ℂ (u z)*v (y,z)))=
    ∫z:W,starRingEnd ℂ (u z)*((d:ℂ)•∫y:V,physicalFourierPhase k y*v (y,z))
  have hL:∀y:V,physicalFourierPhase k y*(∫z:W,starRingEnd ℂ (u z)*v (y,z))=∫z:W,G (y,z):=by
    intro y
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold G
    ring
  have hR:∀z:W,starRingEnd ℂ (u z)*((d:ℂ)•∫y:V,physicalFourierPhase k y*v (y,z))=(d:ℂ)•∫y:V,G (y,z):=by
    intro z
    rw [smul_eq_mul,←integral_const_mul,←integral_const_mul,←integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    unfold G
    simp only [smul_eq_mul]
    ring
  simp_rw [hL,hR]
  rw [integral_smul,hFub]

theorem physical_coulomb_actual_adjacent_slice (a:PhysSpace)(u:𝓢(W,ℂ))(v:PhysSpace×W→ℂ)
    (hv:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) v)(hc:HasCompactSupport v):
    (∫y:PhysSpace,physicalCoulombField a y•(∫z:W,starRingEnd ℂ (u z)*v (y,z)))=
      ∫k:PhysSpace,starRingEnd ℂ (physicalMomentumCoulombKernel a k)*
        (∫p:W,starRingEnd ℂ (physicalMomentumSchwartz u p)*
          physicalMomentumSchwartz (physicalSpectatorMomentumSchwartz v hv hc k) p):=by
  simp_rw [←physical_overlap_schwartz_apply u v hv hc,physical_coulomb_schwartz_momentum_pairing,physical_overlap_momentum]

end NeutralFrohlichFock
