import LiebActualDiagonalSewingEndpoint

/-! The actual canonical sewn wave satisfies full simultaneous
particle-spin fermionic exchange, not just the first swap needed
for the shrinking Poincare estimate. -/
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s

theorem actual_allone_spin_permute_iff (σ : Equiv.Perm J) (a:A) :
    (fun j=>a (σ j))=actualAllOneSpin N s ↔ a=actualAllOneSpin N s := by
  constructor
  · intro h
    funext i
    have hj := congrFun h (σ.symm i)
    simpa [actualAllOneSpin] using hj
  · rintro rfl; rfl

theorem actual_retained_simultaneous_exchange (ell : ℝ) (v : X→V)
    (σ : Equiv.Perm J) (sgn : ℝ)
    (h : ∀ᵐ x ∂volume,∀ a:A,v (actualPhysicalPermute σ x) (fun j=>a (σ j))=sgn • v x a) :
    ∀ᵐ x ∂volume,∀ a:A,actualPhysicalSpinRetained ell v (actualPhysicalPermute σ x) (fun j=>a (σ j))=
      sgn • actualPhysicalSpinRetained ell v x a := by
  filter_upwards [h] with x hx a
  have h1 : actualPhysicalTubeAngle ell (actualPhysicalPermute σ x)=actualPhysicalTubeAngle ell x :=
    actual_physical_tube_angle_perm ell σ x
  change actualSpinTubeRetained (actualPhysicalTubeAngle ell (actualPhysicalPermute σ x))
    (v (actualPhysicalPermute σ x)) (fun j=>a (σ j))=
    sgn • actualSpinTubeRetained (actualPhysicalTubeAngle ell x) (v x) a
  rw [h1,actual_spin_tube_retained_apply,actual_spin_tube_retained_apply]
  by_cases ha : a=actualAllOneSpin N s
  · rw [if_pos ((actual_allone_spin_permute_iff σ a).2 ha),if_pos ha,hx,smul_smul,smul_smul,mul_comm]
  · rw [if_neg (fun h=>ha ((actual_allone_spin_permute_iff σ a).1 h)),if_neg ha,hx]

theorem actual_canonical_sewn_full_exchange (ell : ℝ) (hℓ : 0<ell) (R : ActualPhysicalRootApprox d)
    (v : X→V) (u : K) (σ : Equiv.Perm J)
    (h : ∀ᵐ x ∂volume,∀ a:A,v (actualPhysicalPermute σ x) (fun j=>a (σ j))=actualRealPermutationSign σ • v x a) :
    let T (x:X) : V := actualPhysicalSpinRetained ell v x+actualSpinFillerInjection u (actualCanonicalLatticeFiller N R ell hℓ x)
    ∀ᵐ x ∂volume,∀ a:A,T (actualPhysicalPermute σ x) (fun j=>a (σ j))=actualRealPermutationSign σ • T x a := by
  filter_upwards [actual_retained_simultaneous_exchange ell v σ (actualRealPermutationSign σ) h] with x hx a
  rw [PiLp.add_apply,PiLp.add_apply,smul_add,hx]
  exact congrArg (fun z=>actualRealPermutationSign σ • actualPhysicalSpinRetained ell v x a+z)
    (actual_spin_embedded_filler_alternates R ell hℓ u σ x a)

theorem actual_real_sign_abs (σ : Equiv.Perm J) : |actualRealPermutationSign σ|=1 := by
  rcases actual_real_permutation_sign_cases σ with h|h <;> simp [h]

theorem actual_first_swap_sign {m : ℕ} : actualRealPermutationSign (Equiv.swap (0:Fin (m+2)) 1)= -1 := by
  unfold actualRealPermutationSign
  rw [Equiv.Perm.sign_swap (by intro h; have he := congrArg Fin.val h; simp at he : (0:Fin (m+2))≠1)]
  norm_num

#print axioms actual_allone_spin_permute_iff
#print axioms actual_retained_simultaneous_exchange
#print axioms actual_canonical_sewn_full_exchange
#print axioms actual_real_sign_abs
#print axioms actual_first_swap_sign
end LiebFiniteSpinSewing
