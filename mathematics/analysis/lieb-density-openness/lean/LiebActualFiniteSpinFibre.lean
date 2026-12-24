import LiebActualDirichletLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual finite spin fibre (all spin strings, not a fictitious
orthogonal vector). Its distinguished all-1 string is invariant under
particle permutations. The scalar filler embeds isometrically into
that string using any fixed unit auxiliary direction. -/
noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap WithLp
open scoped ENNReal BigOperators RealInnerProductSpace ContDiff
namespace LiebFiniteSpinSewing
variable {N s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
abbrev ActualSpinString (N s : ℕ) := Fin (N+1)→Fin (s+1)
abbrev ActualSpinFibre (N s : ℕ) (K : Type*) := PiLp 2 (fun _ : ActualSpinString N s=>K)

def actualAllOneSpin (N s : ℕ) : ActualSpinString N s := fun _=>0

def actualSpinSingle (a : ActualSpinString N s) : K→L[ℝ] ActualSpinFibre N s K :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ActualSpinString N s=>K)).symm.toLinearEquiv.toLinearMap).comp
    (LinearMap.single ℝ (fun _ : ActualSpinString N s=>K) a)).mkContinuous 1 (fun v=>by
    change ‖WithLp.toLp 2 (Pi.single (M:=fun _ : ActualSpinString N s=>K) a v)‖≤1*‖v‖
    rw [PiLp.norm_toLp_single,one_mul])

theorem actual_spin_single_apply (a b : ActualSpinString N s) (v : K) :
    actualSpinSingle a v b=if b=a then v else 0 := by
  classical
  change Pi.single (M:=fun _ : ActualSpinString N s=>K) a v b=_
  exact Pi.single_apply _ _ _

theorem actual_spin_single_norm (a : ActualSpinString N s) (v : K) :
    ‖actualSpinSingle a v‖=‖v‖ := PiLp.norm_toLp_single 2 _ _ _

def actualSpinAllOneProjection : ActualSpinFibre N s K→L[ℝ] ActualSpinFibre N s K :=
  (actualSpinSingle (actualAllOneSpin N s)).comp (PiLp.proj 2 (fun _ : ActualSpinString N s=>K) (actualAllOneSpin N s))

theorem actual_spin_projection_apply (v : ActualSpinFibre N s K) (a : ActualSpinString N s) :
    actualSpinAllOneProjection v a=if a=actualAllOneSpin N s then v a else 0 := by
  classical
  change actualSpinSingle (actualAllOneSpin N s) (v (actualAllOneSpin N s)) a=_
  rw [actual_spin_single_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem actual_spin_projection_idempotent (v : ActualSpinFibre N s K) :
    actualSpinAllOneProjection (actualSpinAllOneProjection v)=actualSpinAllOneProjection v := by
  apply PiLp.ext
  intro a
  rw [actual_spin_projection_apply]
  split_ifs with h
  · rfl
  · rw [actual_spin_projection_apply,if_neg h]

theorem actual_spin_projection_contractive (v : ActualSpinFibre N s K) :
    ‖actualSpinAllOneProjection v‖≤‖v‖ := by
  change ‖actualSpinSingle (actualAllOneSpin N s) (v (actualAllOneSpin N s))‖≤‖v‖
  rw [actual_spin_single_norm]
  exact PiLp.norm_apply_le v _

def actualSpinFillerInjection (u : K) : ℝ→L[ℝ] ActualSpinFibre N s K :=
  (actualSpinSingle (actualAllOneSpin N s)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight u)

theorem actual_spin_filler_norm (u : K) (hu : ‖u‖=1) (f : ℝ) :
    ‖actualSpinFillerInjection (N:=N) (s:=s) u f‖=|f| := by
  change ‖actualSpinSingle (actualAllOneSpin N s) (f • u)‖=_
  rw [actual_spin_single_norm,norm_smul,hu,Real.norm_eq_abs,mul_one]

theorem actual_spin_filler_projected (u : K) (f : ℝ) :
    actualSpinAllOneProjection (actualSpinFillerInjection (N:=N) (s:=s) u f)=actualSpinFillerInjection u f := by
  apply PiLp.ext
  intro a
  rw [actual_spin_projection_apply]
  change _=actualSpinSingle (actualAllOneSpin N s) (f • u) a
  split_ifs with h
  · rfl
  · rw [actual_spin_single_apply,if_neg h]

theorem actual_spin_allone_permutation (σ : Equiv.Perm (Fin (N+1))) :
    (fun j=>actualAllOneSpin N s (σ j))=actualAllOneSpin N s := rfl

theorem actual_spin_projection_equivariance
    (σ : Equiv.Perm (Fin (N+1))) (v w : ActualSpinFibre N s K) (aSign : ℝ)
    (h : ∀ a : ActualSpinString N s,w (fun j=>a (σ j))=aSign • v a) :
    ∀ a : ActualSpinString N s,actualSpinAllOneProjection w (fun j=>a (σ j))=
      aSign • actualSpinAllOneProjection v a := by
  intro a
  rw [actual_spin_projection_apply,actual_spin_projection_apply]
  have he : (fun j=>a (σ j))=actualAllOneSpin N s ↔ a=actualAllOneSpin N s := by
    constructor
    · intro h'
      funext i
      have hi := congrFun h' (σ.symm i)
      simpa [actualAllOneSpin] using hi
    · rintro rfl
      rfl
  by_cases ha : a=actualAllOneSpin N s
  · rw [if_pos ha,if_pos (he.mpr ha)]
    exact h a
  · rw [if_neg ha,if_neg (fun h'=>ha (he.mp h')),smul_zero]

#print axioms actual_spin_single_apply
#print axioms actual_spin_single_norm
#print axioms actual_spin_projection_apply
#print axioms actual_spin_projection_idempotent
#print axioms actual_spin_projection_contractive
#print axioms actual_spin_filler_norm
#print axioms actual_spin_filler_projected
#print axioms actual_spin_allone_permutation
#print axioms actual_spin_projection_equivariance
end LiebFiniteSpinSewing
