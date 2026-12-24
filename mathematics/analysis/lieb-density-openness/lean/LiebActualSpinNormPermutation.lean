import LiebActualAllKeptPermutation

/-! Simultaneous spin relabeling is a permutation of the finite
PiLp-2 fibre; an exchange sign of unit absolute value therefore
implies the actual norm permutation invariance used in the mass bound. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "V" => ActualSpinFibre N s K
local notation "J" => Fin (N+1)
local notation "A" => ActualSpinString N s

def actualSpinStringPermutation (σ : Equiv.Perm J) : A≃A where
  toFun a j := a (σ j)
  invFun a j := a (σ.symm j)
  left_inv a := by funext j; simp
  right_inv a := by funext j; simp

theorem actual_spin_norm_unit_relabel (σ : Equiv.Perm J) (v w : V) (sgn : ℝ) (hs : |sgn|=1)
    (h : ∀ a : A,w (fun j=>a (σ j))=sgn • v a) : ‖w‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  let e := actualSpinStringPermutation (s:=s) σ
  have he := e.sum_comp (fun a=>‖w a‖^2)
  rw [←he]
  apply Finset.sum_congr rfl
  intro a _
  change ‖w (fun j=>a (σ j))‖^2=‖v a‖^2
  rw [h,norm_smul,Real.norm_eq_abs,hs,one_mul]

theorem actual_spin_norm_permutation_from_law (v : X→V) (sgn : Equiv.Perm J→ℝ)
    (hs : ∀ σ,|sgn σ|=1)
    (h : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ a : A,
      v (actualPhysicalPermute σ x) (fun j=>a (σ j))=sgn σ • v x a) :
    ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖v (actualPhysicalPermute σ x)‖=‖v x‖ := by
  intro σ
  filter_upwards [h σ] with x hx
  exact actual_spin_norm_unit_relabel σ (v x) _ (sgn σ) (hs σ) hx

#print axioms actual_spin_norm_unit_relabel
#print axioms actual_spin_norm_permutation_from_law
end LiebFiniteSpinSewing
