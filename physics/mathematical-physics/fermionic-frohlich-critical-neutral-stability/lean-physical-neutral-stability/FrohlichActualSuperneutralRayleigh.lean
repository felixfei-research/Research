import FrohlichActualSuperneutralSpectralLower

/-! The physical spectral bottom is exactly the infimum on the actual
finite compact smooth Fock core. This is the variational quantity to
which the separated cluster construction must be applied. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace LinearPMap
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]
variable {q:ℕ}{U α:ℝ}{hα:0≤α}{hU:2*α≤U}

def actualSuperneutralCompactRayleighValues (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(U α:ℝ)(hα:0≤α)(hU:2*α≤U):Set ℝ:=
  {r|∃K:ℕ,∃F:∀n,PhysicalSectorTest ι q n,
    0<physicalFockGraphMass (physicalFockTruncatedGraph K F)∧
    r=actualSuperneutralOriginalQ U α hα (actualFreeFockTrunc K F) /
      physicalFockGraphMass (physicalFockTruncatedGraph K F)}

theorem actual_superneutral_vacuum_nonzero_embedding (hq:0<q):
    ∃u:ActualSuperneutralEnergy ι q U α hα hU,0<‖actualSuperneutralFormEmbedding u‖:=by
  let F:=vacuumPhysicalSectorTest ι q
  let x:ActualFreeFockGraph ι q:=lp.single 2 0 (actualWeightedCoreTest F)
  let u:ActualSuperneutralEnergy ι q U α hα hU:=ActualSuperneutralEnergy.mk x
  refine ⟨u,?_⟩
  change 0<‖actualFreeFockEmbedding x‖
  unfold x
  rw [actual_free_fock_core_single,lp.norm_single (by norm_num:(0:ℝ≥0∞)<2)]
  change 0<‖F.graph.1‖
  exact norm_pos_iff.mpr (vacuum_physical_test_graph_ne_zero hq)

theorem actual_superneutral_form_values_nonempty(hq:0<q):
    (physicalFormValues (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU))).Nonempty:=by
  obtain ⟨u,hu⟩:=actual_superneutral_vacuum_nonzero_embedding (ι:=ι) (U:=U) (α:=α) (hα:=hα) (hU:=hU) hq
  let v:ActualSuperneutralEnergy ι q U α hα hU:=(↑(‖actualSuperneutralFormEmbedding u‖⁻¹):ℂ)•u
  refine ⟨‖v‖^2,v,?_,rfl⟩
  change ‖actualSuperneutralFormEmbedding ((↑(‖actualSuperneutralFormEmbedding u‖⁻¹):ℂ)•u)‖=1
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']

theorem actual_superneutral_core_mass_nonempty(hq:0<q):
    (actualSuperneutralCompactRayleighValues ι q U α hα hU).Nonempty:=by
  let F:∀n,PhysicalSectorTest ι q n:=fun n=>if h:n=0 then h.symm ▸ vacuumPhysicalSectorTest ι q else zeroPhysicalSectorTest ι q n
  have H:physicalFockTruncatedGraph 1 F 0=(vacuumPhysicalSectorTest ι q).graph:=by
    simp [physicalFockTruncatedGraph,F]
  have hp:0<physicalFockGraphMass (physicalFockTruncatedGraph 1 F):=by
    have h0:0<‖(vacuumPhysicalSectorTest ι q).graph.1‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (vacuum_physical_test_graph_ne_zero hq))
    have hs:Summable (fun n=>‖(physicalFockTruncatedGraph 1 F n).1‖^2):=
      Summable.of_nonneg_of_le (fun n=>sq_nonneg _) (fun n=>(sector_graph_mass_bounds (physicalFockTruncatedGraph 1 F n)).2) (physical_truncated_graph_in_domain 1 F).2
    have h1:=hs.le_tsum 0 (fun n _=>sq_nonneg _)
    rw [H] at h1
    exact h0.trans_le h1
  exact ⟨_,1,F,hp,rfl⟩

theorem actual_superneutral_core_rayleigh_identity(K:ℕ)(F:∀n,PhysicalSectorTest ι q n):
    let u:ActualSuperneutralEnergy ι q U α hα hU:=ActualSuperneutralEnergy.mk (actualFreeFockTrunc K F)
    ‖actualSuperneutralFormEmbedding u‖^2=physicalFockGraphMass (physicalFockTruncatedGraph K F)∧
    ‖u‖^2=actualSuperneutralOriginalQ U α hα (actualFreeFockTrunc K F)+
      actualFrohlichShift ι α*physicalFockGraphMass (physicalFockTruncatedGraph K F):=by
  intro u
  have hM:=actual_superneutral_form_norm_mass u
  change ‖actualSuperneutralFormEmbedding u‖^2=physicalFockGraphMass (actualFreeFockRead (actualFreeFockTrunc K F)) at hM
  rw [actual_free_fock_trunc_read] at hM
  refine ⟨hM,?_⟩
  rw [actual_superneutral_energy_norm_sq]
  change actualSuperneutralShiftedQ U α hα (actualFreeFockTrunc K F)=_
  unfold actualSuperneutralOriginalQ
  rw [actual_free_mass_Q_eq,actual_free_fock_trunc_read]
  ring

theorem actual_superneutral_core_rayleigh_lowerBounds (r:ℝ):
    r∈lowerBounds (physicalFormValues (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)))↔
    r-actualFrohlichShift ι α∈lowerBounds (actualSuperneutralCompactRayleighValues ι q U α hα hU):=by
  let J:=actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)
  let k:=actualFrohlichShift ι α
  constructor
  · intro hr z hz
    obtain ⟨K,F,hM,rfl⟩:=hz
    let u:ActualSuperneutralEnergy ι q U α hα hU:=ActualSuperneutralEnergy.mk (actualFreeFockTrunc K F)
    have H:=formLower_unnormalized J r hr u
    have hE:=actual_superneutral_core_rayleigh_identity (U:=U) (α:=α) (hα:=hα) (hU:=hU) K F
    change r*‖actualSuperneutralFormEmbedding u‖^2≤‖u‖^2 at H
    rw [hE.1,hE.2] at H
    apply (le_div_iff₀ hM).2
    change (r-k)*physicalFockGraphMass (physicalFockTruncatedGraph K F)≤_
    linarith only [H,show k=actualFrohlichShift ι α from rfl]
  · intro hr
    have hAll(u:ActualSuperneutralEnergy ι q U α hα hU):r*‖J u‖^2≤‖u‖^2:=by
      let x:=u.free
      let A:=canonicalPhysicalGraphApproximation (actualFreeFockRead x) (actual_free_fock_read_domain x)
      let Z:=fun m=>actualSuperneutralEnergyEncodeCLM (U:=U) (α:=α) (hα:=hα) (hU:=hU) (actualFreeFockTrunc (A.cutoff m) (A.tests m))
      have hZ:Tendsto Z atTop (𝓝 u):=
        (actualSuperneutralEnergyEncodeCLM (U:=U) (α:=α) (hα:=hα) (hU:=hU)).continuous.tendsto _ |>.comp (actual_free_fock_trunc_approx_tendsto x A)
      have hC:IsClosed {w:ActualSuperneutralEnergy ι q U α hα hU|r*‖J w‖^2≤‖w‖^2}:=
        isClosed_le (continuous_const.mul (J.continuous.norm.pow 2)) (continuous_norm.pow 2)
      apply hC.mem_of_tendsto hZ
      apply Filter.Eventually.of_forall
      intro m
      change r*‖J (Z m)‖^2≤‖Z m‖^2
      let K:=A.cutoff m
      let F:=A.tests m
      have hE:=actual_superneutral_core_rayleigh_identity (U:=U) (α:=α) (hα:=hα) (hU:=hU) K F
      have hE':‖J (Z m)‖^2=physicalFockGraphMass (physicalFockTruncatedGraph K F)∧
          ‖Z m‖^2=actualSuperneutralOriginalQ U α hα (actualFreeFockTrunc K F) + k*physicalFockGraphMass (physicalFockTruncatedGraph K F):=hE
      by_cases hz:‖J (Z m)‖=0
      · rw [hz,zero_pow (by norm_num:2≠0),mul_zero]
        exact sq_nonneg _
      · have hp:0<physicalFockGraphMass (physicalFockTruncatedGraph K F):=by
          rw [←hE'.1];exact sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
        have H:=hr (show _∈actualSuperneutralCompactRayleighValues ι q U α hα hU from ⟨K,F,hp,rfl⟩)
        have H':=(le_div_iff₀ hp).1 H
        rw [hE'.1,hE'.2]
        change (r-k)*physicalFockGraphMass (physicalFockTruncatedGraph K F) ≤ _ at H'
        linarith only [H']
    rintro z ⟨u,hu,rfl⟩
    have H:=hAll u
    rwa [hu,one_pow,mul_one] at H

theorem actual_superneutral_core_spectral_bottom (hq:0<q):
    IsGLB (londonRealSpectrum (actualSuperneutralFrohlichHamiltonian ι q U α hα hU))
      (sInf (actualSuperneutralCompactRayleighValues ι q U α hα hU)):=by
  let J:=actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)
  let k:=actualFrohlichShift ι α
  let m:=sInf (physicalFormValues J)
  have hNE:=actual_superneutral_form_values_nonempty (ι:=ι) (U:=U) (α:=α) (hα:=hα) (hU:=hU) hq
  have hG:IsGLB (physicalFormValues J) m:=isGLB_csInf hNE (physicalFormValues_bddBelow J)
  have hC:IsGLB (actualSuperneutralCompactRayleighValues ι q U α hα hU) (m-k):=by
    constructor
    · exact (actual_superneutral_core_rayleigh_lowerBounds m).mp hG.1
    · intro r hr
      have H:=hG.2 ((actual_superneutral_core_rayleigh_lowerBounds (r+k)).mpr (by simpa [k] using hr))
      linarith only [H]
  have hEq:sInf (actualSuperneutralCompactRayleighValues ι q U α hα hU)=m-k:=
    (isGLB_csInf (actual_superneutral_core_mass_nonempty (ι:=ι) (U:=U) (α:=α) (hα:=hα) (hU:=hU) hq) ⟨m-k,hC.1⟩).unique hC
  have H:=formOperator_spectral_bottom J actual_superneutral_form_embedding_dense actual_superneutral_form_embedding_injective hNE
  rw [hEq]
  exact londonShiftedOperator_spectral_bottom _ k m H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_superneutral_core_mass_nonempty
#print axioms NeutralFrohlichFock.actual_superneutral_core_spectral_bottom
