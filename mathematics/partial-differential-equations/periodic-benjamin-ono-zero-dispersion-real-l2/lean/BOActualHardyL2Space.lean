import BOActualFourierRelativeBound
import Mathlib.Analysis.Fourier.AddCircle

/-! The literal periodic Hardy space inside normalized Haar L² of
the circle, the actual nonnegative Fourier monomials, and the genuine
unilateral shift as multiplication by the first Fourier character.
No assumption of a complete Hardy basis or a formal shift operator. -/
set_option maxHeartbeats 2800000
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

def actualHardyRawSpan : Submodule ℂ L:=Submodule.span ℂ (Set.range (fun n:ℕ=>@fourierLp T _ 2 _ (n:ℤ)))
def actualHardySpace : Submodule ℂ L:=(actualHardyRawSpan T).topologicalClosure
instance actualHardySpace_complete : CompleteSpace (actualHardySpace T):=isClosed_closure.completeSpace_coe

def actualHardyBasis (n:ℕ):actualHardySpace T:=
  ⟨fourierLp 2 (n:ℤ),(Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨n,rfl⟩)⟩

theorem actual_hardy_basis_inner (i j:ℕ):
    inner ℂ (actualHardyBasis T i) (actualHardyBasis T j)=if i=j then 1 else 0 := by
  change inner ℂ (@fourierLp T _ 2 _ (i:ℤ)) (@fourierLp T _ 2 _ (j:ℤ))=_
  have h:=(@orthonormal_iff_ite ℂ _ _ _ _ _ _ _).mp (@orthonormal_fourier T _)
  simpa only [Int.natCast_inj] using h (i:ℤ) (j:ℤ)

theorem actual_hardy_basis_norm (n:ℕ):‖actualHardyBasis T n‖=1:=by
  change ‖@fourierLp T _ 2 _ (n:ℤ)‖=1
  exact (@orthonormal_fourier T _).norm_eq_one (n:ℤ)

theorem actual_hardy_basis_total (y:actualHardySpace T)
    (hy:∀ n,inner ℂ (actualHardyBasis T n) y=0):y=0 := by
  let F:L→L[ℂ]ℂ:=innerSL ℂ (y:L)
  have hSpan:actualHardyRawSpan T≤LinearMap.ker F.toLinearMap:=by
    apply Submodule.span_le.mpr
    rintro x ⟨n,rfl⟩
    change inner ℂ (y:L) (fourierLp 2 (n:ℤ))=0
    have h0:inner ℂ (fourierLp 2 (n:ℤ):L) (y:L)=0:=hy n
    exact inner_eq_zero_symm.mp h0
  have hClosed:IsClosed ((LinearMap.ker F.toLinearMap):Set L):=isClosed_eq F.continuous continuous_const
  have hyK:(y:L)∈LinearMap.ker F.toLinearMap :=
    (closure_minimal (show (actualHardyRawSpan T:Set L)⊆LinearMap.ker F.toLinearMap from hSpan) hClosed) y.property
  have h0:inner ℂ (y:L) (y:L)=0:=hyK
  apply Subtype.ext
  exact inner_self_eq_zero.mp h0

theorem actual_fourier_character_norm (n:ℤ) (x:X):‖fourier n x‖=1:=Circle.norm_coe _

def actualCircleShiftAmbient :L→L[ℂ]L:=
  actualBoundedCoreMultiplier μ (fourier 1) (fourier 1).continuous.measurable.aestronglyMeasurable 1 zero_le_one
    (ae_of_all _ fun x=>(actual_fourier_character_norm T 1 x).le)

theorem actual_circle_shift_ambient_ae (f:L):
    actualCircleShiftAmbient T f=ᵐ[μ](fun x=>f x*fourier 1 x) := by
  have h:=actual_core_multiplier_apply μ (fourier 1) (fourier 1).continuous.measurable.aestronglyMeasurable 1 zero_le_one
    (ae_of_all _ fun x=>(actual_fourier_character_norm T 1 x).le) (fun x=>f x) (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  change actualCircleShiftAmbient T f=_ at h
  rw [h]
  exact MemLp.coeFn_toLp _

theorem actual_circle_shift_ambient_norm (f:L):‖actualCircleShiftAmbient T f‖=‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [actual_circle_shift_ambient_ae T f] with x hx
  rw [hx,norm_mul,actual_fourier_character_norm T 1 x,mul_one]

theorem actual_circle_shift_basis (n:ℕ):
    actualCircleShiftAmbient T (fourierLp 2 (n:ℤ))=fourierLp 2 ((n+1:ℕ):ℤ) := by
  apply Lp.ext
  filter_upwards [actual_circle_shift_ambient_ae T (fourierLp 2 (n:ℤ)),
    coeFn_fourierLp 2 (n:ℤ),coeFn_fourierLp 2 ((n+1:ℕ):ℤ)] with x h1 h2 h3
  rw [h1,h2,h3,Int.natCast_succ,fourier_add]

theorem actual_circle_shift_preserves_Hardy (f:actualHardySpace T):
    actualCircleShiftAmbient T (f:L)∈actualHardySpace T := by
  let S:=actualCircleShiftAmbient T
  have hSpan:actualHardyRawSpan T≤(actualHardySpace T).comap S.toLinearMap:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change S (fourierLp 2 (n:ℤ))∈actualHardySpace T
    change actualCircleShiftAmbient T (fourierLp 2 (n:ℤ))∈actualHardySpace T
    rw [actual_circle_shift_basis T n]
    exact (actualHardyBasis T (n+1)).property
  have hC:IsClosed (S⁻¹' (actualHardySpace T:Set L)):=isClosed_closure.preimage S.continuous
  exact (closure_minimal (show (actualHardyRawSpan T:Set L)⊆S⁻¹' (actualHardySpace T:Set L) from hSpan) hC) f.property

def actualHardyShift :actualHardySpace T→L[ℂ]actualHardySpace T:=
  ((actualCircleShiftAmbient T).comp (actualHardySpace T).subtypeL).codRestrict (actualHardySpace T)
    (actual_circle_shift_preserves_Hardy T)

theorem actual_hardy_shift_basis (n:ℕ):actualHardyShift T (actualHardyBasis T n)=actualHardyBasis T (n+1) := by
  apply Subtype.ext
  exact actual_circle_shift_basis T n

theorem actual_hardy_shift_isometry (f:actualHardySpace T):‖actualHardyShift T f‖=‖f‖ :=
  actual_circle_shift_ambient_norm T f

theorem actual_hardy_shift_vacuum : (actualHardyShift T).adjoint (actualHardyBasis T 0)=0 := by
  apply actual_hardy_basis_total T
  intro n
  rw [ContinuousLinearMap.adjoint_inner_right,actual_hardy_shift_basis T n,actual_hardy_basis_inner T (n+1) 0]
  simp

#print axioms BOActual.actual_hardy_basis_inner
#print axioms BOActual.actual_hardy_basis_norm
#print axioms BOActual.actual_hardy_basis_total
#print axioms BOActual.actual_fourier_character_norm
#print axioms BOActual.actual_circle_shift_ambient_ae
#print axioms BOActual.actual_circle_shift_ambient_norm
#print axioms BOActual.actual_circle_shift_basis
#print axioms BOActual.actual_circle_shift_preserves_Hardy
#print axioms BOActual.actual_hardy_shift_basis
#print axioms BOActual.actual_hardy_shift_isometry
#print axioms BOActual.actual_hardy_shift_vacuum
end BOActual
