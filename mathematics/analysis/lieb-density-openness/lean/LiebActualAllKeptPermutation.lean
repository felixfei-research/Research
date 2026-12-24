import LiebActualInitialResidualEEndpoint

/-! The all-kept component is the literal symmetric product of theta
in all particle variables. It preserves the fermionic simultaneous
configuration-spin exchange relation and actual norm permutation symmetry. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "V" => ActualSpinFibre N s K
local notation "J" => Fin (N+1)

theorem actual_physical_all_kept_product (δ : ℝ) (r a : E→ℝ) (v : X→V) (x : X) :
    actualPhysicalHeadKeptComponent δ r a v (fun _=>0) x =
      (∏ j : J,slackTheta δ (r (x j)) (a (x j))) • v x := by
  simp [actualPhysicalHeadKeptComponent,actualPhysicalSlackFactor,Fin.prod_univ_succ]

theorem actual_physical_all_kept_multiplier_perm (δ : ℝ) (r a : E→ℝ)
    (σ : Equiv.Perm J) (x : X) :
    (∏ j : J,slackTheta δ (r (actualPhysicalPermute σ x j)) (a (actualPhysicalPermute σ x j)))=
      ∏ j : J,slackTheta δ (r (x j)) (a (x j)) := by
  simp_rw [actual_physical_permute_apply]
  exact Equiv.prod_comp σ (fun j=>slackTheta δ (r (x j)) (a (x j)))

theorem actual_all_kept_simultaneous_exchange (δ : ℝ) (r a : E→ℝ) (v : X→V)
    (σ : Equiv.Perm J) (sgn : ℝ)
    (h : ∀ᵐ x ∂volume,∀ τ : ActualSpinString N s,
      v (actualPhysicalPermute σ x) (fun j=>τ (σ j))=sgn • v x τ) :
    ∀ᵐ x ∂volume,∀ τ : ActualSpinString N s,
      actualPhysicalHeadKeptComponent δ r a v (fun _=>0) (actualPhysicalPermute σ x) (fun j=>τ (σ j))=
        sgn • actualPhysicalHeadKeptComponent δ r a v (fun _=>0) x τ := by
  filter_upwards [h] with x hx τ
  rw [actual_physical_all_kept_product,actual_physical_all_kept_product,actual_physical_all_kept_multiplier_perm]
  simp only [PiLp.smul_apply,hx,smul_smul,mul_comm]
#print axioms actual_physical_all_kept_product
#print axioms actual_physical_all_kept_multiplier_perm
#print axioms actual_all_kept_simultaneous_exchange
end LiebFiniteSpinSewing
