import FrohlichActualVacuumCore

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
variable {q:ℕ}{α:ℝ}{hα:0≤α}

def actualCompactFockRayleighValues (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(α:ℝ)(hα:0≤α):Set ℝ:=
  {r|∃K:ℕ,∃F:∀n,PhysicalSectorTest ι q n,
    0<physicalFockGraphMass (physicalFockTruncatedGraph K F)∧
    r=physicalClosedOriginalForm (physicalFockTruncatedGraph K F)
      (physical_truncated_graph_in_domain K F) α hα /
      physicalFockGraphMass (physicalFockTruncatedGraph K F)}

theorem actual_frohlich_vacuum_nonzero_embedding (hq:0<q):
    ∃u:ActualFockEnergy ι q α hα,0<‖actualFrohlichFormEmbedding u‖:=by
  let F:=vacuumPhysicalSectorTest ι q
  let x:ActualFreeFockGraph ι q:=lp.single 2 0 (actualWeightedCoreTest F)
  let u:ActualFockEnergy ι q α hα:=ActualFockEnergy.mk x
  refine ⟨u,?_⟩
  change 0<‖actualFreeFockEmbedding x‖
  unfold x
  rw [actual_free_fock_core_single,lp.norm_single (by norm_num:(0:ℝ≥0∞)<2)]
  change 0<‖F.graph.1‖
  exact norm_pos_iff.mpr (vacuum_physical_test_graph_ne_zero hq)

theorem actual_frohlich_form_values_nonempty(hq:0<q):
    (physicalFormValues (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα))).Nonempty:=by
  obtain ⟨u,hu⟩:=actual_frohlich_vacuum_nonzero_embedding (ι:=ι) (α:=α) (hα:=hα) hq
  let v:ActualFockEnergy ι q α hα:=(↑(‖actualFrohlichFormEmbedding u‖⁻¹):ℂ)•u
  refine ⟨‖v‖^2,v,?_,rfl⟩
  change ‖actualFrohlichFormEmbedding ((↑(‖actualFrohlichFormEmbedding u‖⁻¹):ℂ)•u)‖=1
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']

theorem actual_frohlich_core_mass_nonempty(hq:0<q):
    (actualCompactFockRayleighValues ι q α hα).Nonempty:=by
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

theorem actual_frohlich_core_energy_identity(K:ℕ)(F:∀n,PhysicalSectorTest ι q n):
    let u:ActualFockEnergy ι q α hα:=ActualFockEnergy.mk (actualFreeFockTrunc K F)
    ‖actualFrohlichFormEmbedding u‖^2=physicalFockGraphMass (physicalFockTruncatedGraph K F)∧
    ‖u‖^2=physicalClosedOriginalForm (physicalFockTruncatedGraph K F)
      (physical_truncated_graph_in_domain K F) α hα +
      actualFrohlichShift ι α * physicalFockGraphMass (physicalFockTruncatedGraph K F):=by
  intro u
  have hM:=actual_frohlich_form_norm_mass u
  change ‖actualFrohlichFormEmbedding u‖^2=physicalFockGraphMass (actualFreeFockRead (actualFreeFockTrunc K F)) at hM
  rw [actual_free_fock_trunc_read] at hM
  refine ⟨hM,?_⟩
  rw [actual_energy_norm_sq]
  change physicalClosedShiftedForm (actualFreeFockRead (actualFreeFockTrunc K F)) _ α hα=_
  unfold physicalClosedOriginalForm
  rw [physical_closed_shifted_congr (actual_free_fock_trunc_read K F) _ (physical_truncated_graph_in_domain K F) α hα]
  unfold actualFrohlichShift
  ring

theorem actual_frohlich_core_rayleigh_lowerBounds (r:ℝ):
    r∈lowerBounds (physicalFormValues (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)))↔
    r-actualFrohlichShift ι α∈lowerBounds (actualCompactFockRayleighValues ι q α hα):=by
  let J:=actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)
  let k:=actualFrohlichShift ι α
  constructor
  · intro hr z hz
    obtain ⟨K,F,hM,rfl⟩:=hz
    let u:ActualFockEnergy ι q α hα:=ActualFockEnergy.mk (actualFreeFockTrunc K F)
    have H:=formLower_unnormalized J r hr u
    have hE:=actual_frohlich_core_energy_identity (α:=α) (hα:=hα) K F
    change r*‖actualFrohlichFormEmbedding u‖^2≤‖u‖^2 at H
    rw [hE.1,hE.2] at H
    apply (le_div_iff₀ hM).2
    change (r-k)*physicalFockGraphMass (physicalFockTruncatedGraph K F)≤_
    linarith only [H,show k=actualFrohlichShift ι α from rfl]
  · intro hr
    have hAll(u:ActualFockEnergy ι q α hα):r*‖J u‖^2≤‖u‖^2:=by
      let x:=u.free
      let A:=canonicalPhysicalGraphApproximation (actualFreeFockRead x) (actual_free_fock_read_domain x)
      let U:=fun m=>actualEnergyEncodeCLM (α:=α) (hα:=hα) (actualFreeFockTrunc (A.cutoff m) (A.tests m))
      have hU:Tendsto U atTop (𝓝 u):=
        (actualEnergyEncodeCLM (α:=α) (hα:=hα)).continuous.tendsto _ |>.comp (actual_free_fock_trunc_approx_tendsto x A)
      have hC:IsClosed {w:ActualFockEnergy ι q α hα|r*‖J w‖^2≤‖w‖^2}:=
        isClosed_le (continuous_const.mul (J.continuous.norm.pow 2)) (continuous_norm.pow 2)
      apply hC.mem_of_tendsto hU
      apply Filter.Eventually.of_forall
      intro m
      change r*‖J (U m)‖^2≤‖U m‖^2
      let K:=A.cutoff m
      let F:=A.tests m
      have hE:=actual_frohlich_core_energy_identity (α:=α) (hα:=hα) K F
      have hE':‖J (U m)‖^2=physicalFockGraphMass (physicalFockTruncatedGraph K F)∧
          ‖U m‖^2=physicalClosedOriginalForm (physicalFockTruncatedGraph K F)
          (physical_truncated_graph_in_domain K F) α hα + k*physicalFockGraphMass (physicalFockTruncatedGraph K F):=hE
      by_cases hz:‖J (U m)‖=0
      · rw [hz,zero_pow (by norm_num:2≠0),mul_zero]
        exact sq_nonneg _
      · have hp:0<physicalFockGraphMass (physicalFockTruncatedGraph K F):=by
          rw [←hE'.1];exact sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
        have H:=hr (show _∈actualCompactFockRayleighValues ι q α hα from ⟨K,F,hp,rfl⟩)
        have H':=(le_div_iff₀ hp).1 H
        rw [hE'.1,hE'.2]
        change (r-k)*physicalFockGraphMass (physicalFockTruncatedGraph K F) ≤ _ at H'
        linarith only [H']
    rintro z ⟨u,hu,rfl⟩
    have H:=hAll u
    rwa [hu,one_pow,mul_one] at H

theorem actual_neutral_frohlich_core_spectral_bottom (hq:0<q):
    IsGLB (londonRealSpectrum (actualNeutralFrohlichHamiltonian ι q α hα))
      (sInf (actualCompactFockRayleighValues ι q α hα)):=by
  let J:=actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)
  let k:=actualFrohlichShift ι α
  let m:=sInf (physicalFormValues J)
  have hNE:=actual_frohlich_form_values_nonempty (ι:=ι) (α:=α) (hα:=hα) hq
  have hG:IsGLB (physicalFormValues J) m:=isGLB_csInf hNE (physicalFormValues_bddBelow J)
  have hC:IsGLB (actualCompactFockRayleighValues ι q α hα) (m-k):=by
    constructor
    · exact (actual_frohlich_core_rayleigh_lowerBounds m).mp hG.1
    · intro r hr
      have H:=hG.2 ((actual_frohlich_core_rayleigh_lowerBounds (r+k)).mpr (by simpa [k] using hr))
      linarith only [H]
  have hEq:sInf (actualCompactFockRayleighValues ι q α hα)=m-k:=
    (isGLB_csInf (actual_frohlich_core_mass_nonempty (ι:=ι) (α:=α) (hα:=hα) hq) ⟨m-k,hC.1⟩).unique hC
  have H:=formOperator_spectral_bottom J actual_frohlich_form_embedding_dense actual_frohlich_form_embedding_injective hNE
  rw [hEq]
  exact londonShiftedOperator_spectral_bottom _ k m H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_frohlich_core_mass_nonempty
#print axioms NeutralFrohlichFock.actual_neutral_frohlich_core_spectral_bottom
