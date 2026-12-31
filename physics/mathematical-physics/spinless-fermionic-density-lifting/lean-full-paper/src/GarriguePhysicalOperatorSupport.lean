import GarriguePhysicalStateSupport
import GarrigueEnsembleOperatorSupport

set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal Topology InnerProductSpace
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {κ:Type*} [Countable κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=N) (d:=d))

def euclideanAntisymmetric : Submodule ℂ L where
  carrier:={u|complexSpinlessAntisymmetric u}
  zero_mem':=by
    intro σ
    have h:=Lp.coeFn_zero ℂ 2 (volume:Measure Y)
    filter_upwards [h,(euclidean_value_perm_preserving (d:=d) σ).quasiMeasurePreserving.ae h] with x hx hy
    change (0:L) (x∘σ)=((Equiv.Perm.sign σ:ℤ):ℂ)*(0:L) x
    rw [hy,hx]
    simp
  add_mem':=by
    intro f g hf hg σ
    have h:=Lp.coeFn_add f g
    filter_upwards [h,(euclidean_value_perm_preserving (d:=d) σ).quasiMeasurePreserving.ae h,hf σ,hg σ] with x hx hy ha hb
    change (f+g) (x∘σ)=((Equiv.Perm.sign σ:ℤ):ℂ)*(f+g) x
    rw [hy,hx]
    simp only [Pi.add_apply,ha,hb,mul_add]
  smul_mem':=by
    intro c f hf σ
    have h:=Lp.coeFn_smul c f
    filter_upwards [h,(euclidean_value_perm_preserving (d:=d) σ).quasiMeasurePreserving.ae h,hf σ] with x hx hy hF
    change (c•f) (x∘σ)=((Equiv.Perm.sign σ:ℤ):ℂ)*(c•f) x
    rw [hy,hx]
    simp only [Pi.smul_apply,hF,smul_eq_mul]
    ring

theorem euclideanAntisymmetric_closed : IsClosed (euclideanAntisymmetric (N:=N) (d:=d):Set L) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨u,hu,hT⟩:=mem_closure_iff_seq_limit.mp hz
  obtain ⟨φ,hφ,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  change complexSpinlessAntisymmetric z
  intro σ
  have hComp:=(euclidean_value_perm_preserving (d:=d) σ).quasiMeasurePreserving.ae hAE
  have he:∀ᵐ x:Y ∂volume,∀ n,u (φ n) (x∘σ)=((Equiv.Perm.sign σ:ℤ):ℂ)*u (φ n) x :=
    ae_all_iff.mpr fun n=>(hu (φ n)) σ
  filter_upwards [hAE,hComp,he] with x hx hy hE
  exact tendsto_nhds_unique hy ((hx.const_mul ((Equiv.Perm.sign σ:ℤ):ℂ)).congr fun n=>(hE n).symm)

def euclideanSupportedAntisymmetric {Ω:Set X} (hΩ:MeasurableSet Ω) : Submodule ℂ L :=
  euclideanAntisymmetric ⊓ LinearMap.ker (restrictValueCLM (μ:=volume) (euclideanPhysicalDomain Ω)ᶜ
    (hΩ.preimage physicalEuclideanCLE.symm.continuous.measurable).compl).toLinearMap

theorem euclideanSupportedAntisymmetric_closed {Ω:Set X} (hΩ:MeasurableSet Ω) :
    IsClosed (euclideanSupportedAntisymmetric (N:=N) (d:=d) hΩ:Set L) :=
  euclideanAntisymmetric_closed.inter (ContinuousLinearMap.isClosed_ker (restrictValueCLM (μ:=volume) (euclideanPhysicalDomain Ω)ᶜ (hΩ.preimage physicalEuclideanCLE.symm.continuous.measurable).compl))

theorem euclideanFermion_mem_supportedAntisymmetric {Ω:Set X} (hΩ:MeasurableSet Ω) (z:V Ω) :
    euclideanFermionValueCLM Ω z∈euclideanSupportedAntisymmetric hΩ := by
  refine ⟨euclideanFermionCLM_alternating z,?_⟩
  change restrictValueCLM (μ:=volume) (euclideanPhysicalDomain Ω)ᶜ _ (euclideanFermionValueCLM Ω z)=0
  apply Lp.ext
  have he:∀ᵐ y:Y ∂volume,y∈(euclideanPhysicalDomain Ω)ᶜ→euclideanFermionValueCLM Ω z y=0 :=
    (ae_restrict_iff' (hΩ.preimage physicalEuclideanCLE.symm.continuous.measurable).compl).mp (euclideanFermion_zero_on_complement hΩ z)
  filter_upwards [he,restrictValue_ae (euclideanPhysicalDomain Ω)ᶜ (hΩ.preimage physicalEuclideanCLE.symm.continuous.measurable).compl (euclideanFermionValueCLM Ω z),Lp.coeFn_zero ℂ 2 (volume:Measure Y)] with y hy h1 h2
  change restrictValue (euclideanPhysicalDomain Ω)ᶜ (hΩ.preimage physicalEuclideanCLE.symm.continuous.measurable).compl (euclideanFermionValueCLM Ω z) y=(0:L) y
  rw [h1,h2]
  by_cases h:y∈(euclideanPhysicalDomain Ω)ᶜ
  · simp [Set.indicator_of_mem h,hy h]
  · simp [Set.indicator_of_notMem h]

theorem physicalMixedOperator_supported {Ω:Set X} (hΩ:MeasurableSet Ω) (p:lp (fun _:κ=>V Ω) 2) :
    (∀ x,ensembleOperator (physicalGraphColumns (N:=N) (d:=d) p) x∈euclideanSupportedAntisymmetric hΩ) ∧
    (∀ x∈(euclideanSupportedAntisymmetric hΩ)ᗮ,ensembleOperator (physicalGraphColumns (N:=N) (d:=d) p) x=0) := by
  let a:=physicalGraphColumns (N:=N) (d:=d) p
  have hA:∀ j,a j∈euclideanSupportedAntisymmetric hΩ:=fun j=>euclideanFermion_mem_supportedAntisymmetric hΩ (p j)
  exact ⟨ensembleOperator_range_closedSubspace a (hilbertColumn_summable a) _ (euclideanSupportedAntisymmetric_closed hΩ) hA,
    fun x hx=>ensembleOperator_zero_orthogonal a (hilbertColumn_summable a) _ hA hx⟩

#print axioms euclideanSupportedAntisymmetric_closed
#print axioms physicalMixedOperator_supported
end GarrigueFull
