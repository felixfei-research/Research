import MakVisibleAssembly
import MakWiredWindowLimit

open MeasureTheory Finset Filter
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E I : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E] [Fintype I]

noncomputable def incidentProjectionLoss (N : Network V E) (ε : ℝ) (v : V) : ℝ≥0∞ :=
  ∑' e, if N.head e=v ∨ N.tail e=v then
    ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) else 0

theorem projection_error_kernel (N : Network V E) (ε : ℝ) (e f : E) :
    projectionError N ε (vertexDelta e) (vertexDelta f) =
      wiredKernel N e f-regularizedKernel N ε e f := by
  simp only [projectionError,edge_basis_pairing,wiredKernel,regularizedKernel]

theorem actual_projection_visibility (μ : Measure Ω) (N : Ω→Network V E)
    (B B₂ : Ω→V→Finset V) (root : Ω→V)
    (slot : Ω→I→E) (ep : Ω→I→V) {ε : ℝ} (hε : 0<ε)
    (hSym : ∀ ω x y,y∈B ω x→x∈B ω y)
    (hVia : ∀ ω x y,y∈B ω x→B ω y⊆B₂ ω x)
    (hB : ∀ ω i,ep ω i∈B ω (root ω))
    (hEp : ∀ ω i,(N ω).head (slot ω i)=ep ω i ∨ (N ω).tail (slot ω i)=ep ω i)
    (hM : Measurable (fun ω => incidentProjectionLoss (N ω) ε (root ω)))
    (hWM : ∀ (t : ℝ) (M : ℕ),MeasurableSet
      {ω | (B₂ ω (root ω)).card≤M ∧ ∃ y∈B ω (root ω),
        ENNReal.ofReal t ≤ incidentProjectionLoss (N ω) ε y})
    (hMTP : ∀ (t : ℝ) (M : ℕ),
      (∫⁻ ω, ∑' j, windowBadMass B B₂
        (fun ω v => ENNReal.ofReal t ≤ incidentProjectionLoss (N ω) ε v) M ω (root ω) j ∂μ) =
      ∫⁻ ω, ∑' i, windowBadMass B B₂
        (fun ω v => ENNReal.ofReal t ≤ incidentProjectionLoss (N ω) ε v) M ω i (root ω) ∂μ) :
    WindowVisibility μ
      (fun ω i j => wiredKernel (N ω) (slot ω i) (slot ω j))
      (fun ω i j => regularizedKernel (N ω) ε (slot ω i) (slot ω j))
      B B₂ root ep (fun ω => incidentProjectionLoss (N ω) ε) := by
  refine ⟨hSym,hVia,hB,?_,?_,?_,hM,hWM,hMTP⟩
  · intro ω i j
    simpa only [projection_error_kernel] using
      projectionError_cs (N ω) hε (vertexDelta (slot ω i)) (vertexDelta (slot ω j))
  · intro ω i
    simp only [← projection_error_kernel,projectionError]
    exact sub_nonneg.mpr (regularized_under_wired _ hε _)
  · intro ω i
    unfold incidentProjectionLoss
    have h := ENNReal.le_tsum (f := fun e => if (N ω).head e=ep ω i ∨ (N ω).tail e=ep ω i then
      ENNReal.ofReal (wiredKernel (N ω) e e-regularizedKernel (N ω) ε e e) else 0) (slot ω i)
    simpa only [if_pos (hEp ω i)] using h

theorem finite_projection_incident_sum [Fintype V] [Fintype E]
    (N : Network V E) (ε : ℝ) (hLoop : ∀ e,N.head e≠N.tail e) :
    ∑ v, incidentProjectionLoss N ε v =
      2*∑ e, ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) := by
  classical
  unfold incidentProjectionLoss
  simp_rw [tsum_fintype]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  have he (v : V) :
      (if N.head e=v ∨ N.tail e=v then
        ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) else 0) =
      (if N.head e=v then ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) else 0) +
      (if N.tail e=v then ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) else 0) := by
    by_cases hh : N.head e=v <;> by_cases ht : N.tail e=v <;> simp [hh,ht]
    exact (hLoop e (hh.trans ht.symm)).elim
  simp_rw [he]
  rw [sum_add_distrib]
  simp [sum_ite_eq, two_mul]

end MakWindow
