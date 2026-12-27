import FrohlichActualSuperneutralHilbert
import FrohlichActualFreeFockDense
import LondonActualSelfAdjointRealShift
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace LinearPMap
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]
variable {q:ℕ}{U α:ℝ}{hα:0≤α}{hU:2*α≤U}

def actualSuperneutralFormEmbedding:ActualSuperneutralEnergy ι q U α hα hU→L[ℂ]ActualPhysicalFock ι q:=
  (actualFreeFockEmbedding (ι:=ι) (q:=q)).comp (actualSuperneutralEnergyReadCLM (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU))

theorem actual_superneutral_form_embedding_injective:
    Function.Injective (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)):=by
  intro x y h
  apply actualSuperneutralEnergyEquiv.injective
  exact actual_free_fock_embedding_injective h

theorem actual_superneutral_form_embedding_dense:
    DenseRange (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)):=by
  have hS:Set.range (actualFreeFockEmbedding (ι:=ι) (q:=q))⊆
      Set.range (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)):=by
    rintro y ⟨x,rfl⟩
    exact ⟨ActualSuperneutralEnergy.mk x,rfl⟩
  exact Dense.mono hS (actual_free_fock_embedding_dense (ι:=ι) (q:=q))

def actualSuperneutralShiftedHamiltonian (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(U α:ℝ)(hα:0≤α)(hU:2*α≤U):
    ActualPhysicalFock ι q→ₗ.[ℂ]ActualPhysicalFock ι q:=
  formOperator (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)) actual_superneutral_form_embedding_dense

/-- The canonical self-adjoint operator on the actual infinite physical
fermionic-electron / bosonic-phonon Fock Hilbert space, representing
the UV-free form at U≥2α with its construction shift removed. -/
def actualSuperneutralFrohlichHamiltonian (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(U α:ℝ)(hα:0≤α)(hU:2*α≤U):
    ActualPhysicalFock ι q→ₗ.[ℂ]ActualPhysicalFock ι q:=
  londonShiftedOperator (actualSuperneutralShiftedHamiltonian ι q U α hα hU) (actualFrohlichShift ι α)

theorem actual_superneutral_Frohlich_selfadjoint:
    IsSelfAdjoint (actualSuperneutralFrohlichHamiltonian ι q U α hα hU):=
  londonShiftedOperator_selfadjoint _ (formOperator_selfadjoint (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)) _) _

theorem actual_superneutral_form_norm_mass (u:ActualSuperneutralEnergy ι q U α hα hU):
    ‖actualSuperneutralFormEmbedding u‖^2=physicalFockGraphMass (actualFreeFockRead u.free):=
  actual_free_fock_wave_normSq u.free

theorem actual_superneutral_Frohlich_operator_graph (x z:ActualPhysicalFock ι q):
    (x,z)∈(actualSuperneutralFrohlichHamiltonian ι q U α hα hU).graph↔
    ∃u:ActualSuperneutralEnergy ι q U α hα hU,actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU) u=x∧∀v:ActualSuperneutralEnergy ι q U α hα hU,
      actualSuperneutralEnergyInner U α hα u.free v.free-(actualFrohlichShift ι α:ℂ)*⟪x,actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU) v⟫_ℂ=
        ⟪z,actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU) v⟫_ℂ:=by
  exact actual_shifted_formOperator_graph_generic (actualSuperneutralFormEmbedding (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU))
    (actual_superneutral_form_embedding_dense (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)) (actualFrohlichShift ι α) x z


end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_superneutral_Frohlich_selfadjoint
#print axioms NeutralFrohlichFock.actual_superneutral_Frohlich_operator_graph
