import NativeFockR193
noncomputable section
set_option maxHeartbeats 2300000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

theorem physical_flat_slot_pullback_compact {n:ℕ}(g:FlatPhonon (n+1)→ℂ)(hc:HasCompactSupport g):
    HasCompactSupport (g ∘ (physicalFlatSlot n).symm):=by
  let e:=physicalFlatSlot n
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image (physical_flat_slot_smooth n).continuous)
  intro x hx
  exact ⟨e.symm x,subset_tsupport _ hx,e.apply_symm_apply x⟩

/-- The iterated physical Fourier transforms in the removed phonon and
all other phonons are exactly the full sector Fourier transform with the
actual flat chart, phase and normalization. -/
theorem physical_flat_slot_momentum_iterated {n:ℕ}(g:𝓢(FlatPhonon (n+1),ℂ))(hc:HasCompactSupport g)
    (k:PhysSpace)(p:FlatPhonon n):
    physicalMomentumSchwartz
      (physicalSpectatorMomentumSchwartz (g ∘ (physicalFlatSlot n).symm)
        (g.smooth'.comp (physical_flat_slot_inverse_smooth n)) (physical_flat_slot_pullback_compact g hc) k) p=
      physicalMomentumSchwartz g ((physicalFlatSlot n).symm (k,p)):=by
  let e:=physicalFlatSlot n
  let v:=g ∘ e.symm
  let d1:=physicalDilationFactor PhysSpace physicalMomentumScale
  let dn:=physicalDilationFactor (FlatPhonon n) physicalMomentumScale
  rw [physical_momentum_schwartz_apply,physical_momentum_schwartz_apply,physical_momentum_transform_phase,
    physical_momentum_transform_phase]
  simp_rw [physical_spectator_momentum_schwartz_apply,physical_momentum_transform_phase]
  rw [physical_flat_slot_dilation_factor]
  let F:=fun w:FlatPhonon (n+1)=>physicalFourierPhase (e.symm (k,p)) w*g w
  let G:=fun w:PhysSpace×FlatPhonon n=>physicalFourierPhase k w.1*physicalFourierPhase p w.2*v w
  have hFG(w:PhysSpace×FlatPhonon n):F (e.symm w)=G w:=by
    unfold F G physicalFourierPhase
    rw [physical_flat_slot_inner n w.1 k w.2 p]
    rw [neg_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    rfl
  have hEq:(∫w:FlatPhonon (n+1),F w)=
      ∫w:PhysSpace×FlatPhonon n,G w ∂(volume:Measure PhysSpace).prod (volume:Measure (FlatPhonon n)):=by
    rw [←((physical_flat_slot_preserving n).symm e).integral_comp e.symm.measurableEmbedding F]
    apply integral_congr_ae
    filter_upwards with w
    exact hFG w
  have hGc:Continuous G:=(((physical_fourier_phase_continuous k).comp continuous_fst).mul
    ((physical_fourier_phase_continuous p).comp continuous_snd)).mul (g.continuous.comp (physical_flat_slot_inverse_smooth n).continuous)
  have hGs:HasCompactSupport G:=(physical_flat_slot_pullback_compact g hc).mul_left
  have hGi:Integrable G ((volume:Measure PhysSpace).prod (volume:Measure (FlatPhonon n))):=
    hGc.integrable_of_hasCompactSupport hGs
  change (dn:ℂ) • (∫z:FlatPhonon n,physicalFourierPhase p z*((d1:ℂ)•∫y:PhysSpace,physicalFourierPhase k y*v (y,z)))=
    ((d1*dn:ℝ):ℂ)•∫w:FlatPhonon (n+1),F w
  rw [hEq,integral_prod_symm _ hGi]
  have hP(z:FlatPhonon n):physicalFourierPhase p z*((d1:ℂ)•∫y:PhysSpace,physicalFourierPhase k y*v (y,z))=
      (d1:ℂ)•∫y:PhysSpace,G (y,z):=by
    rw [smul_eq_mul,←integral_const_mul,←integral_const_mul,←integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    unfold G
    simp only [smul_eq_mul]
    ring
  simp_rw [hP]
  rw [integral_smul,smul_smul,Complex.ofReal_mul,mul_comm (dn:ℂ)]

end NeutralFrohlichFock
