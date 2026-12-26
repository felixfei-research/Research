import NativeFockR126

/-! Infinite phonon sectors with actual convergent sector series:
finite physical truncations converge to the expressly defined
physical mass, kinetic and interaction form, with uniform stability.
General nonsmooth form-domain approximation and the ordinary
finite-spin kinetic LT theorem remain external analytic inputs. -/
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def integratedInfiniteMass (ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=∑' n,integratedSectorMass ψ n
def integratedInfiniteKinetic (ψ:∀ n,(ι→PhysSpace)×Sector n→E):ℝ:=∑' n,integratedSectorKinetic ψ n
def integratedInfinitePhysicalForm (ψ:∀ n,(ι→PhysSpace)×Sector n→E)(α:ℝ):ℝ:=
  (∑' n,(integratedSectorKinetic ψ n+(n:ℝ)*integratedSectorMass ψ n+α*integratedSectorRepulsion ψ n))+
  Real.sqrt α*(∑' n,integratedSectorCrossField ψ n)

theorem fock_infinite_mass_limit (ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n,ContDiff ℝ 1 (ψ n))(hc:∀ n,HasCompactSupport (ψ n))
    (hM:Summable (integratedSectorMass ψ)):
    Tendsto (fun K=>∫ X,jointFockMass K ψ X ∂particleVolume ι) atTop (𝓝 (integratedInfiniteMass ψ)) := by
  simp_rw [fun K=>fock_integrated_mass_sum K ψ (fun n _=>hs n) (fun n _=>hc n)]
  unfold integratedInfiniteMass
  exact (tendsto_add_atTop_iff_nat 1).mpr hM.hasSum.tendsto_sum_nat

theorem fock_infinite_kinetic_limit (ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n,ContDiff ℝ 1 (ψ n))(hc:∀ n,HasCompactSupport (ψ n))
    (hT:Summable (integratedSectorKinetic ψ)):
    Tendsto (fun K=>∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι) atTop (𝓝 (integratedInfiniteKinetic ψ)) := by
  simp_rw [fun K=>fock_integrated_kinetic_sum K ψ (fun n _=>hs n) (fun n _=>hc n)]
  unfold integratedInfiniteKinetic
  exact (tendsto_add_atTop_iff_nat 1).mpr hT.hasSum.tendsto_sum_nat

theorem fock_infinite_physical_form_limit (ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n,ContDiff ℝ 1 (ψ n))(hc:∀ n,HasCompactSupport (ψ n))(α:ℝ)
    (hD:Summable (fun n:ℕ=>integratedSectorKinetic ψ n+(n:ℝ)*integratedSectorMass ψ n+α*integratedSectorRepulsion ψ n))
    (hF:Summable (integratedSectorCrossField ψ)):
    Tendsto (fun K=>∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι) atTop (𝓝 (integratedInfinitePhysicalForm ψ α)) := by
  simp_rw [fun K=>fock_integrated_original_sum K ψ (fun n _=>hs n) (fun n _=>hc n) α]
  unfold integratedInfinitePhysicalForm
  exact ((tendsto_add_atTop_iff_nat 1).mpr hD.hasSum.tendsto_sum_nat).add
    (hF.hasSum.tendsto_sum_nat.const_mul (Real.sqrt α))

local instance (q:ℕ) : InnerProductSpace ℝ (ComplexSpinTensor ι q) := InnerProductSpace.rclikeToReal ℂ _

theorem actual_complex_spin_neutral_frohlich_infinite_smooth_sector_form {q:ℕ}
    (ψ:∀ n,(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (hs:∀ n,ContDiff ℝ 1 (ψ n))(hc:∀ n,HasCompactSupport (ψ n))
    (hP:∀ n,ComplexFermionic (ψ n))(hB:∀ n X,Bosonic (fun z=>ψ n (X,z)))
    (KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀ n:ℕ,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL)
    (hM:Summable (integratedSectorMass ψ))(hT:Summable (integratedSectorKinetic ψ))
    (hD:Summable (fun n:ℕ=>integratedSectorKinetic ψ n+(n:ℝ)*integratedSectorMass ψ n+α*integratedSectorRepulsion ψ n))
    (hF:Summable (integratedSectorCrossField ψ)):
    (1/2:ℝ)*integratedInfiniteKinetic ψ-canonicalPhysicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*integratedInfiniteMass ψ
      ≤ integratedInfinitePhysicalForm ψ α :=
  physical_form_limit_stability KL α hKL hq hα hLT id (fun _=>ψ)
    (fun _ n _=>hs n) (fun _ n _=>hc n) (fun _ n _=>hP n) (fun _ n _=>hB n)
    _ _ _ (fock_infinite_mass_limit ψ hs hc hM) (fock_infinite_kinetic_limit ψ hs hc hT)
    (fock_infinite_physical_form_limit ψ hs hc α hD hF)

end NeutralFrohlichFock
