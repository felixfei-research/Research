import FrohlichActualEnergyHilbert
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
variable {q:ℕ}{α:ℝ}{hα:0≤α}

def actualFrohlichFormEmbedding:ActualFockEnergy ι q α hα→L[ℂ]ActualPhysicalFock ι q:=
  (actualFreeFockEmbedding (ι:=ι) (q:=q)).comp (actualEnergyReadCLM (ι:=ι) (q:=q) (α:=α) (hα:=hα))

theorem actual_frohlich_form_embedding_injective:
    Function.Injective (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)):=by
  intro x y h
  apply actualEnergyEquiv.injective
  exact actual_free_fock_embedding_injective h

theorem actual_frohlich_form_embedding_dense:
    DenseRange (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)):=by
  have hS:Set.range (actualFreeFockEmbedding (ι:=ι) (q:=q))⊆
      Set.range (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)):=by
    rintro y ⟨x,rfl⟩
    exact ⟨ActualFockEnergy.mk x,rfl⟩
  exact Dense.mono hS (actual_free_fock_embedding_dense (ι:=ι) (q:=q))

def actualFrohlichShift (ι:Type*)[Fintype ι](α:ℝ):ℝ:=
  actualInteractionMassBound α (1/2) (Fintype.card ι)+1

def actualFrohlichShiftedHamiltonian (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(α:ℝ)(hα:0≤α):
    ActualPhysicalFock ι q→ₗ.[ℂ]ActualPhysicalFock ι q:=
  formOperator (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)) actual_frohlich_form_embedding_dense

/-- The canonical self-adjoint operator on the actual infinite physical
fermionic-electron / bosonic-phonon Fock Hilbert space, representing
the UV-free form at U=2α with its construction shift removed. -/
def actualNeutralFrohlichHamiltonian (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(α:ℝ)(hα:0≤α):
    ActualPhysicalFock ι q→ₗ.[ℂ]ActualPhysicalFock ι q:=
  londonShiftedOperator (actualFrohlichShiftedHamiltonian ι q α hα) (actualFrohlichShift ι α)

theorem actual_neutral_Frohlich_selfadjoint:
    IsSelfAdjoint (actualNeutralFrohlichHamiltonian ι q α hα):=
  londonShiftedOperator_selfadjoint _ (formOperator_selfadjoint (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα)) _) _

theorem actual_frohlich_form_norm_mass (u:ActualFockEnergy ι q α hα):
    ‖actualFrohlichFormEmbedding u‖^2=physicalFockGraphMass (actualFreeFockRead u.free):=
  actual_free_fock_wave_normSq u.free

theorem actual_shifted_formOperator_graph_generic {V H:Type*}
    [NormedAddCommGroup V][InnerProductSpace ℂ V][CompleteSpace V]
    [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (J:V→L[ℂ]H)(hD:DenseRange J)(k:ℝ)(x z:H):
    (x,z)∈(londonShiftedOperator (formOperator J hD) k).graph↔
      ∃u:V,J u=x∧∀v:V,⟪u,v⟫_ℂ-(k:ℂ)*⟪x,J v⟫_ℂ=⟪z,J v⟫_ℂ:=by
  rw [londonShiftedOperator_graph,formOperator_graph_iff]
  constructor
  · rintro ⟨u,hu,H⟩
    refine ⟨u,hu,fun v=>?_⟩
    rw [H v,inner_add_left,inner_smul_left,Complex.conj_ofReal,add_sub_cancel_right]
  · rintro ⟨u,hu,H⟩
    refine ⟨u,hu,fun v=>?_⟩
    rw [inner_add_left,inner_smul_left,Complex.conj_ofReal]
    exact sub_eq_iff_eq_add.mp (H v)

theorem actual_neutral_Frohlich_operator_graph (x z:ActualPhysicalFock ι q):
    (x,z)∈(actualNeutralFrohlichHamiltonian ι q α hα).graph↔
    ∃u:ActualFockEnergy ι q α hα,actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα) u=x∧∀v:ActualFockEnergy ι q α hα,
      actualEnergyInner α hα u.free v.free-(actualFrohlichShift ι α:ℂ)*⟪x,actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα) v⟫_ℂ=
        ⟪z,actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα) v⟫_ℂ:=by
  exact actual_shifted_formOperator_graph_generic (actualFrohlichFormEmbedding (ι:=ι) (q:=q) (α:=α) (hα:=hα))
    (actual_frohlich_form_embedding_dense (ι:=ι) (q:=q) (α:=α) (hα:=hα)) (actualFrohlichShift ι α) x z


end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_neutral_Frohlich_selfadjoint
#print axioms NeutralFrohlichFock.actual_neutral_Frohlich_operator_graph
