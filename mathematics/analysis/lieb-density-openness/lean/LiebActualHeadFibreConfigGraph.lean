import LiebActualHeadFibreJet

/-! Reuse the actual configuration Hilbert-norm Dirichlet theorem for
one retained particle. Evaluation on the singleton particle set is
a genuine measure-preserving equivalence, not a normalization
assumption, and the retained L² tail fibres form its physical graph. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "Y" => (Fin N→E)
local notation "X1" => (Fin 1→E)
local notation "I1" => (Fin 1×Fin (d+1))
local notation "L" => (Lp H 2 (volume : Measure Y))

def actualSingletonParticleEquiv (d : ℕ) : (Fin 1→Fin (d+1)→ℝ)≃ᵐ (Fin (d+1)→ℝ) :=
  MeasurableEquiv.piUnique (fun _ : Fin 1=>Fin (d+1)→ℝ)

theorem actual_singleton_particle_apply (x : X1) : actualSingletonParticleEquiv d x=x 0 := rfl

theorem actual_singleton_particle_symm_apply (x : E) : (actualSingletonParticleEquiv d).symm x=(fun _=>x) := by
  funext i
  exact Subsingleton.elim i 0 ▸ rfl

theorem actual_singleton_particle_measure :
    MeasurePreserving (actualSingletonParticleEquiv d) (volume : Measure X1) (volume : Measure E) :=
  volume_preserving_piUnique (fun _ : Fin 1=>E)

theorem actual_singleton_particle_continuous : Continuous (actualSingletonParticleEquiv d) :=
  continuous_apply 0

theorem actual_singleton_particle_symm_continuous : Continuous (actualSingletonParticleEquiv d).symm := by
  have he : (⇑(actualSingletonParticleEquiv d).symm)=(fun x : E=>fun _ : Fin 1=>x) :=
    funext actual_singleton_particle_symm_apply
  rw [he]
  exact continuous_pi (fun _=>continuous_id)

theorem actual_head_fibre_strong (F : ActualFullSobolevField (volume : Measure Y) d H) :
    (MemLp F.fibre 2 ∧ ∀ n,MemLp (actualHilbertFibreL2 volume (F.approx n)) 2) ∧
    Tendsto (fun n=>∫ x,‖actualHilbertFibreL2 volume (F.approx n) x-F.fibre x‖^2) atTop (𝓝 0) := by
  have h := actual_Hilbert_fibre_L2_strong_approximation volume volume F.approx F.value
    (fun n=>(F.approxContinuous n).memLp_of_hasCompactSupport (F.approxCompact n))
    F.valueMem (fun n=>(actual_head_fibre_value_continuous F n).aestronglyMeasurable) F.approxStrong
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem actual_head_fibre_jet_strong (F : ActualFullSobolevField (volume : Measure Y) d H) (j : Fin (d+1)) :
    (MemLp (F.fibreJet j) 2 ∧ ∀ n,MemLp (actualHilbertFibreL2 volume (F.approxJet j n)) 2) ∧
    Tendsto (fun n=>∫ x,‖actualHilbertFibreL2 volume (F.approxJet j n) x-F.fibreJet j x‖^2) atTop (𝓝 0) := by
  have h := actual_Hilbert_fibre_L2_strong_approximation volume volume (F.approxJet j) (F.jet j)
    (fun n=>(F.approxJetContinuous j n).memLp_of_hasCompactSupport (F.approxJetCompact j n))
    (F.jetMem j) (fun n=>(actual_head_fibre_jet_continuous F n j).aestronglyMeasurable) (F.approxJetStrong j)
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

def actualHeadFibreConfigApprox (Ω : Set E) (F : ActualFullSobolevField (volume : Measure Y) d H)
    (hs : ∀ n,∃ S : Set E,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,∀ y : Y,
      F.approx n (x,y)=0 ∧ ∀ j,F.approxJet j n (x,y)=0) :
    ActualPhysicalConfigApprox 0 d L := by
  let e := actualSingletonParticleEquiv d
  have hp := actual_singleton_particle_measure (d:=d)
  have hS := actual_head_fibre_strong F
  have hD j := actual_head_fibre_jet_strong F j
  have hC n : ∃ Q : Set X1,IsCompact Q ∧ ∀ x∉Q,
      actualHilbertFibreL2 volume (F.approx n) (e x)=0 ∧
      ∀ i : I1,actualHilbertFibreL2 volume (F.approxJet i.2 n) (e x)=0 := by
    obtain ⟨S,hS,_,hz⟩ := actual_head_fibre_domain_support F hs n
    refine ⟨e.symm '' S,hS.image actual_singleton_particle_symm_continuous,fun x hx=>?_⟩
    have h : e x∉S := fun h=>hx ⟨e x,h,e.symm_apply_apply x⟩
    exact ⟨(hz _ h).1,fun i=>(hz _ h).2 i.2⟩
  refine {
    value := fun x=>F.fibre (e x)
    jet := fun i x=>F.fibreJet i.2 (e x)
    approx := fun n x=>actualHilbertFibreL2 volume (F.approx n) (e x)
    approxJet := fun n i x=>actualHilbertFibreL2 volume (F.approxJet i.2 n) (e x)
    valueMem := hS.1.1.comp_measurePreserving hp
    jetMem := fun i=>(hD i.2).1.1.comp_measurePreserving hp
    approxContinuous := fun n=>(actual_head_fibre_value_continuous F n).comp actual_singleton_particle_continuous
    approxJetContinuous := fun n i=>(actual_head_fibre_jet_continuous F n i.2).comp actual_singleton_particle_continuous
    approxCompact := fun n=>?_
    approxJetCompact := fun n i=>?_
    approxDerivative := ?_
    approxStrong := ?_
    approxJetStrong := ?_ }
  · obtain ⟨Q,hQ,hz⟩ := hC n
    exact HasCompactSupport.intro hQ (fun x hx=>(hz x hx).1)
  · obtain ⟨Q,hQ,hz⟩ := hC n
    exact HasCompactSupport.intro hQ (fun x hx=>(hz x hx).2 i)
  · intro n i ys z t
    have hi : i.1=0 := by omega
    simpa only [e,actual_singleton_particle_apply,←hi,Fin.insertNth_apply_same] using actual_head_fibre_cartesian_derivative F n i.2 z t
  · apply hS.2.congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.measurableEmbedding (fun x=>‖actualHilbertFibreL2 volume (F.approx n) x-F.fibre x‖^2)).symm
  · intro i
    apply (hD i.2).2.congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.measurableEmbedding (fun x=>‖actualHilbertFibreL2 volume (F.approxJet i.2 n) x-F.fibreJet i.2 x‖^2)).symm

theorem actual_head_fibre_config_supported (Ω : Set E) (F : ActualFullSobolevField (volume : Measure Y) d H)
    (hs : ∀ n,∃ S : Set E,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,∀ y : Y,
      F.approx n (x,y)=0 ∧ ∀ j,F.approxJet j n (x,y)=0) :
    ActualConfigDirichletSupported (actualPhysicalProductDomain 0 Ω) (actualHeadFibreConfigApprox Ω F hs) := by
  intro n
  let e := actualSingletonParticleEquiv d
  obtain ⟨S,hS,hSub,hz⟩ := actual_head_fibre_domain_support F hs n
  refine ⟨e.symm '' S,hS.image actual_singleton_particle_symm_continuous,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩ i _
    change (e.symm y) i∈Ω
    simpa only [e,actual_singleton_particle_symm_apply] using hSub hy
  · intro x hx
    have hx' : e x∉S := fun h=>hx ⟨e x,h,e.symm_apply_apply x⟩
    change actualHilbertFibreL2 volume (F.approx n) (e x)=0 ∧
      ∀ i : I1,actualHilbertFibreL2 volume (F.approxJet i.2 n) (e x)=0
    exact ⟨(hz _ hx').1,fun i=>(hz _ hx').2 i.2⟩

#print axioms actual_singleton_particle_apply
#print axioms actual_singleton_particle_symm_apply
#print axioms actual_singleton_particle_measure
#print axioms actual_singleton_particle_continuous
#print axioms actual_singleton_particle_symm_continuous
#print axioms actual_head_fibre_strong
#print axioms actual_head_fibre_jet_strong
#print axioms actualHeadFibreConfigApprox
#print axioms actual_head_fibre_config_supported
end LiebFiniteSpinSewing
