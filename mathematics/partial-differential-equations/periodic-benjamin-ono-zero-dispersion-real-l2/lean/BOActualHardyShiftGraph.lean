import BOActualPhysicalBlaschkeMultiplier

/-! The actual Fourier derivative graph and its shift and backward
shift commutators. Membership is proved via the real ℓ² coefficient
domain, not a formal differentiation rule for arbitrary L² vectors. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local notation "S" => actualHardyShift T
local notation "c" => actualHardyCoefficient T

theorem actual_hardy_derivative_from_coeff (f g:H)
    (h:∀ n,c g n=(n:ℂ)*c f n):
    ∃ hf:f∈D,actualHardyDerivative T ⟨f,hf⟩=g := by
  have hf:f∈D:=by
    change Memℓp (fun n:ℕ=>(n:ℂ)*c f n) 2
    have he:(fun n:ℕ=>(n:ℂ)*c f n)=(fun n=>(actualHardyHilbertBasis T).repr g n):=by
      funext n
      rw [actual_hardy_repr_coefficient T,h n]
    rw [he]
    exact ((actualHardyHilbertBasis T).repr g).property
  refine ⟨hf,?_⟩
  apply actual_hardy_coeff_ext T
  intro n
  rw [actual_hardy_derivative_coefficient T,h]

theorem actual_hardy_derivative_graph_closed (f g:ℕ→H) (F G:H)
    (hf:Tendsto f atTop (𝓝 F)) (hg:Tendsto g atTop (𝓝 G))
    (hG:∀ k n,c (g k) n=(n:ℂ)*c (f k) n):
    ∃ hF:F∈D,actualHardyDerivative T ⟨F,hF⟩=G := by
  apply actual_hardy_derivative_from_coeff T
  intro n
  have h1:Tendsto (fun k=>c (g k) n) atTop (𝓝 (c G n)):=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hg
  have h2:Tendsto (fun k=>(n:ℂ)*c (f k) n) atTop (𝓝 ((n:ℂ)*c F n)):=
    tendsto_const_nhds.mul ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hf)
  apply tendsto_nhds_unique h1
  convert h2 using 1
  funext k
  exact hG k n

theorem actual_hardy_shift_adjoint_left_inverse (f:H):(actualHardyShift T).adjoint (S f)=f := by
  have h:=(ContinuousLinearMap.norm_map_iff_adjoint_comp_self S).mp (actual_hardy_shift_isometry T)
  exact congrArg (fun A:H→L[ℂ]H=>A f) h

theorem actual_hardy_shift_coeff_zero (f:H):c (S f) 0=0 := by
  unfold actualHardyCoefficient
  rw [←(actualHardyShift T).adjoint_inner_left,actual_hardy_shift_vacuum T,inner_zero_left]

theorem actual_hardy_shift_coeff_succ (f:H) (n:ℕ):c (S f) (n+1)=c f n := by
  unfold actualHardyCoefficient
  rw [←actual_hardy_shift_basis T n,←(actualHardyShift T).adjoint_inner_left,actual_hardy_shift_adjoint_left_inverse T]

theorem actual_hardy_backward_shift_coeff (f:H) (n:ℕ):c ((actualHardyShift T).adjoint f) n=c f (n+1) := by
  unfold actualHardyCoefficient
  rw [(actualHardyShift T).adjoint_inner_right,actual_hardy_shift_basis T]

theorem actual_hardy_shift_graph (f:D):
    ∃ hf:S f∈D,actualHardyDerivative T ⟨S f,hf⟩=S (actualHardyDerivative T f)+S f := by
  apply actual_hardy_derivative_from_coeff T
  intro n
  change inner ℂ (actualHardyBasis T n) (S (actualHardyDerivative T f)+S f)=_
  rw [inner_add_right]
  change c (S (actualHardyDerivative T f)) n+c (S f) n=_
  cases n with
  | zero=>simp [actual_hardy_shift_coeff_zero T]
  | succ n=>
    rw [actual_hardy_shift_coeff_succ T,actual_hardy_shift_coeff_succ T,actual_hardy_derivative_coefficient T,Nat.cast_succ]
    ring

theorem actual_hardy_backward_shift_graph (f:D):
    ∃ hf:(actualHardyShift T).adjoint f∈D,actualHardyDerivative T ⟨(actualHardyShift T).adjoint f,hf⟩=(actualHardyShift T).adjoint (actualHardyDerivative T f)-(actualHardyShift T).adjoint f := by
  apply actual_hardy_derivative_from_coeff T
  intro n
  change inner ℂ (actualHardyBasis T n) ((actualHardyShift T).adjoint (actualHardyDerivative T f)-(actualHardyShift T).adjoint f)=_
  rw [inner_sub_right]
  change c ((actualHardyShift T).adjoint (actualHardyDerivative T f)) n-c ((actualHardyShift T).adjoint f) n=_
  rw [actual_hardy_backward_shift_coeff T,actual_hardy_backward_shift_coeff T,actual_hardy_derivative_coefficient T,Nat.cast_succ]
  ring

#print axioms BOActual.actual_hardy_derivative_from_coeff
#print axioms BOActual.actual_hardy_derivative_graph_closed
#print axioms BOActual.actual_hardy_shift_adjoint_left_inverse
#print axioms BOActual.actual_hardy_shift_coeff_zero
#print axioms BOActual.actual_hardy_shift_coeff_succ
#print axioms BOActual.actual_hardy_backward_shift_coeff
#print axioms BOActual.actual_hardy_shift_graph
#print axioms BOActual.actual_hardy_backward_shift_graph
end BOActual
