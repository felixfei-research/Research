import NativeFockR172
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _
def physicalSectorSpinMomentumFourierMap {q n:ℕ}:PhysicalSectorL2 ι q n→L[ℂ]PhysicalSectorL2 ι q n:=
  ∑s:ι→Fin q, (physicalSpinIncludeLp s).comp
    ((physicalSectorScalarMomentumFourier (ι:=ι) n).toLinearIsometry.toContinuousLinearMap.comp (physicalSpinLp s))

theorem physical_sector_spin_momentum_fourier_readout {q n:ℕ}(g:PhysicalSectorL2 ι q n)(s:ι→Fin q):
    physicalSpinLp s (physicalSectorSpinMomentumFourierMap g)=physicalSectorScalarMomentumFourier (ι:=ι) n (physicalSpinLp s g):=by
  have H:physicalSectorSpinMomentumFourierMap g=physicalSpinAssemble (fun t=>physicalSectorScalarMomentumFourier (ι:=ι) n (physicalSpinLp t g)):=by
    unfold physicalSectorSpinMomentumFourierMap physicalSpinAssemble
    rw [ContinuousLinearMap.sum_apply]
    rfl
  rw [H,physical_spin_assemble_readout]

theorem physical_sector_spin_momentum_fourier_norm {q n:ℕ}(g:PhysicalSectorL2 ι q n):
    ‖physicalSectorSpinMomentumFourierMap g‖=‖g‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [physical_spin_readouts_norm,physical_spin_readouts_norm]
  simp_rw [physical_sector_spin_momentum_fourier_readout,LinearIsometryEquiv.norm_map]

def physicalSectorSpinMomentumFourierIsometry {q n:ℕ}:PhysicalSectorL2 ι q n→ₗᵢ[ℂ]PhysicalSectorL2 ι q n:=
  ⟨physicalSectorSpinMomentumFourierMap.toLinearMap,physical_sector_spin_momentum_fourier_norm⟩

theorem physical_sector_spin_momentum_fourier_surjective {q n:ℕ}:
    Function.Surjective (physicalSectorSpinMomentumFourierIsometry (ι:=ι) (q:=q) (n:=n)):=by
  intro y
  let a:=fun s:ι→Fin q=>(physicalSectorScalarMomentumFourier (ι:=ι) n).symm (physicalSpinLp s y)
  refine ⟨physicalSpinAssemble a,?_⟩
  apply physical_spin_readouts_injective
  intro s
  change physicalSpinLp s (physicalSectorSpinMomentumFourierMap (physicalSpinAssemble a))=_
  rw [physical_sector_spin_momentum_fourier_readout,physical_spin_assemble_readout]
  exact LinearIsometryEquiv.apply_symm_apply (physicalSectorScalarMomentumFourier (ι:=ι) n) _

/-- Actual complex-spin sector L² unitary, applying the ordinary partial
phonon Fourier transform separately to all finite spin components. -/
def physicalSectorSpinMomentumFourier {q n:ℕ}:PhysicalSectorL2 ι q n≃ₗᵢ[ℂ]PhysicalSectorL2 ι q n:=
  LinearIsometryEquiv.ofSurjective physicalSectorSpinMomentumFourierIsometry physical_sector_spin_momentum_fourier_surjective

theorem physical_sector_spin_momentum_fourier_unitary_readout {q n:ℕ}(g:PhysicalSectorL2 ι q n)(s:ι→Fin q):
    physicalSpinLp s (physicalSectorSpinMomentumFourier g)=physicalSectorScalarMomentumFourier (ι:=ι) n (physicalSpinLp s g):=
  physical_sector_spin_momentum_fourier_readout g s

end NeutralFrohlichFock
