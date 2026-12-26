import NativeFockR124

/-! Explicit N-independent and alpha-independent coefficient, with
no auxiliary constants left to choose. Stability is closed under
actual finite-Fock form-observable convergence with arbitrary
increasing sector cutoffs. This is not an assertion of a separately
defined physical H¹/Fock form-domain core-density theorem. -/
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]

def canonicalProfileConstant:ℝ:=max 1 (max (16*shortHUnitTrace fixedRadialH) (4*shortRUnitTrace fixedRadialD+correctedScalarConstant))
def canonicalRadiusCoefficient:ℝ:=1/(4*canonicalProfileConstant)
def canonicalPhysicalStability (KL:ℝ)(q:ℕ):ℝ:=
  uniformStabilityConstant canonicalProfileConstant canonicalRadiusCoefficient
    (hardyConstant (conditionalCapConstant KL 516*physicalCapConstant) q (1/64))

theorem canonical_profile_constant_pos:0<canonicalProfileConstant:=
  (by norm_num: (0:ℝ)<1).trans_le (le_max_left _ _)

theorem canonical_radius_coefficient_pos:0<canonicalRadiusCoefficient:=
  div_pos (by norm_num) (mul_pos (by norm_num) canonical_profile_constant_pos)

theorem canonical_profile_cap:canonicalProfileConstant*canonicalRadiusCoefficient≤1/4:=by
  unfold canonicalRadiusCoefficient
  have h:=canonical_profile_constant_pos
  apply le_of_eq
  field_simp [h.ne']

local instance (q:ℕ) : InnerProductSpace ℝ (ComplexSpinTensor ι q) := InnerProductSpace.rclikeToReal ℂ _

theorem actual_complex_spin_neutral_frohlich_canonical_core {q:ℕ}(K:ℕ)
    (ψ:∀ n,(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (hPauli:∀ n≤K,ComplexFermionic (ψ n))
    (hB:∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))
    (KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀ n≤K,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL):
    (1/2:ℝ)*(∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι)-
      canonicalPhysicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*(∫ X,jointFockMass K ψ X ∂particleVolume ι)≤
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι :=
  actual_complex_spin_neutral_frohlich_all_smooth_homogeneous K ψ hs hc hPauli hB KL canonicalRadiusCoefficient α canonicalProfileConstant
    hKL hq canonical_radius_coefficient_pos hα ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) canonical_profile_cap hLT

/-- The literal integrated mass, kinetic and original Hamiltonian of
each finite smooth Fock vector (three observables, not invented
surrogate energies). The support may meet electronic collisions. -/
def physicalSmoothFormGraph (ι:Type*)[Fintype ι][DecidableEq ι][Nontrivial ι](q:ℕ)(α:ℝ):
    Set (ℝ×ℝ×ℝ):=
  {a|∃ K:ℕ,∃ ψ:∀ n,(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q,
    (∀ n≤K,ContDiff ℝ 1 (ψ n))∧(∀ n≤K,HasCompactSupport (ψ n))∧
    (∀ n≤K,ComplexFermionic (ψ n))∧(∀ n≤K,∀ X,Bosonic (fun z=>ψ n (X,z)))∧
    a=(∫ X,jointFockMass K ψ X ∂particleVolume ι,
      ∫ X,physicalLocalKinetic K (coreElectronicPartial ψ X) ∂particleVolume ι,
      ∫ X,originalPhysicalForm K ψ X α ∂particleVolume ι)}

def physicalClosedObservableGraph (ι:Type*)[Fintype ι][DecidableEq ι][Nontrivial ι](q:ℕ)(α:ℝ):Set (ℝ×ℝ×ℝ):=
  closure (physicalSmoothFormGraph ι q α)

/-- Closure of the actual finite-form observables. Any normalized
physical state whose form-core approximation converges in mass,
kinetic and Hamiltonian values belongs to this graph. This theorem
does not supply that separate approximation property for an
independently defined infinite-sector form domain. -/
theorem physical_form_observable_closure_stability {q:ℕ}(KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀ n:ℕ,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL)
    (a:ℝ×ℝ×ℝ)(ha:a∈physicalClosedObservableGraph ι q α):
    (1/2:ℝ)*a.2.1-canonicalPhysicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*a.1≤a.2.2 := by
  let A:=canonicalPhysicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)
  let T:Set (ℝ×ℝ×ℝ):={x| (1/2:ℝ)*x.2.1-A*x.1≤x.2.2}
  have hc:IsClosed T:=isClosed_le (by fun_prop) (by fun_prop)
  have hs:physicalSmoothFormGraph ι q α⊆T:=by
    intro x hx
    obtain ⟨K,ψ,hS,hC,hP,hB,hEq⟩:=hx
    subst x
    exact actual_complex_spin_neutral_frohlich_canonical_core K ψ hS hC hP hB KL α hKL hq hα (fun n _=>hLT n)
  exact closure_minimal hs hc ha

theorem physical_form_limit_stability {q:ℕ}(KL α:ℝ)(hKL:0<KL)(hq:0<q)(hα:0<α)
    (hLT:∀ n:ℕ,∀ σ:Mask ι,OrdinaryMixedStateSpinLT (ProbeIndex σ) (ι→Fin q) n q KL)
    (K:ℕ→ℕ)(ψ:∀ j n,(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q)
    (hs:∀ j n,n≤K j→ContDiff ℝ 1 (ψ j n))(hc:∀ j n,n≤K j→HasCompactSupport (ψ j n))
    (hP:∀ j n,n≤K j→ComplexFermionic (ψ j n))(hB:∀ j n,n≤K j→∀ X,Bosonic (fun z=>ψ j n (X,z)))
    (M T H:ℝ)
    (hM:Tendsto (fun j=>∫ X,jointFockMass (K j) (ψ j) X ∂particleVolume ι) atTop (𝓝 M))
    (hT:Tendsto (fun j=>∫ X,physicalLocalKinetic (K j) (coreElectronicPartial (ψ j) X) ∂particleVolume ι) atTop (𝓝 T))
    (hH:Tendsto (fun j=>∫ X,originalPhysicalForm (K j) (ψ j) X α ∂particleVolume ι) atTop (𝓝 H)):
    (1/2:ℝ)*T-canonicalPhysicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)*M≤H := by
  let A:=canonicalPhysicalStability KL q*(α+α^2)*(Fintype.card ι:ℝ)
  exact le_of_tendsto_of_tendsto ((hT.const_mul (1/2:ℝ)).sub (hM.const_mul A)) hH
    (Eventually.of_forall (fun j=>actual_complex_spin_neutral_frohlich_canonical_core (K j) (ψ j)
      (hs j) (hc j) (hP j) (hB j) KL α hKL hq hα (fun n _=>hLT n)))

end NeutralFrohlichFock
