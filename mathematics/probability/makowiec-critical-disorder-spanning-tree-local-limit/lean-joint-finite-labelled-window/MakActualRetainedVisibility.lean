import MakActualEq3
import MakMissingEdges
open MeasureTheory Finset
open scoped ENNReal InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E I : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E] [Fintype I]

noncomputable def retainedCutMatrix (N : Network V E) (P : E→Prop) (ε : ℝ) (s : I→E) :
    I→I→ℝ := by
  classical
  exact fun i j => if h : P (s i) ∧ P (s j) then
    regularizedKernel (subNetwork N P) ε ⟨s i,h.1⟩ ⟨s j,h.2⟩ else 0

theorem cut_kernel_contrast (N : Network V E) (P : E→Prop) {ε : ℝ} (hε : 0<ε)
    (s : I→E) (h : ∀ i,P (s i)) (i j : I) :
    retainedCutMatrix N P ε s i j - regularizedKernel N ε (s i) (s j) =
      deleteBilin (subNetwork N P) (subNetwork N fun e => ¬P e) ε
         (incidence N (s i)) (incidence N (s j)) := by
  classical
  have hh : P (s i) ∧ P (s j) := ⟨h i,h j⟩
  simp only [retainedCutMatrix, dif_pos hh, regularized_kernel_is_transfer_current _ hε]
  unfold deleteBilin
  rw [vertex_resolvent_split N P hε]
  rfl

theorem retained_incident_controls_diagonal (N : Network V E) (P : E→Prop)
    {ε : ℝ} (hε : 0<ε) (s : I→E) (h : ∀ i,P (s i)) (i : I) (v : V)
    (hv : N.head (s i)=v ∨ N.tail (s i)=v) :
    ENNReal.ofReal (retainedCutMatrix N P ε s i i - regularizedKernel N ε (s i) (s i)) ≤
      2*actualIncidentRetainedLoss N P ε v := by
  classical
  rw [cut_kernel_contrast N P hε s h,deleteBilin,vertex_resolvent_split N P hε]
  let d := ENNReal.ofReal (
    ⟪incidence N (s i), vertexResolvent (subNetwork N P) ε (incidence N (s i))⟫_ℝ -
    ⟪incidence N (s i), vertexResolvent N ε (incidence N (s i))⟫_ℝ)
  change d ≤ 2*actualIncidentRetainedLoss N P ε v
  have hshare : (1/2:ℝ≥0∞) ≤ endpointShare (N.head (s i)) (N.tail (s i)) v := by
    unfold endpointShare
    rcases hv with hv|hv
    · rw [if_pos hv.symm]
      exact le_self_add
    · rw [if_pos hv.symm]
      exact le_add_self
  have hp : endpointShare (N.head (s i)) (N.tail (s i)) v * d ≤ actualIncidentRetainedLoss N P ε v :=
    ENNReal.le_tsum (⟨s i,h i⟩ : {e // P e})
  calc
    d = 2*((1/2:ℝ≥0∞)*d) := by rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num),one_mul]
    _ ≤ _ := mul_le_mul_left' ((mul_le_mul_right' hshare d).trans hp) _

open Classical in
/-- Actual finite-observation deletion visibility, with no assumption that
the degree cutoff preserves every chosen edge. The mass-transport estimate
is used only after putting the fallback actual kernel at missing slots. -/
theorem retained_visibility (μ : Measure Ω)
    (N : Ω→Network V E) (P : Ω→E→Prop) (slot : Ω→I→E)
    (B B₂ : Ω→V→Finset V) (root : Ω→V) (ep : Ω→I→V) {ε : ℝ} (hε : 0<ε)
    (hSym : ∀ ω x y,y∈B ω x→x∈B ω y)
    (hVia : ∀ ω x y,y∈B ω x→B ω y⊆B₂ ω x)
    (hB : ∀ ω i,ep ω i∈B ω (root ω))
    (hEp : ∀ ω i,(N ω).head (slot ω i)=ep ω i ∨ (N ω).tail (slot ω i)=ep ω i)
    (hM : Measurable (fun ω => 2*actualIncidentRetainedLoss (N ω) (P ω) ε (root ω)))
    (hWM : ∀ (t : ℝ) (M : ℕ), MeasurableSet
      {ω | (B₂ ω (root ω)).card≤M ∧ ∃ y∈B ω (root ω),
        ENNReal.ofReal t ≤ 2*actualIncidentRetainedLoss (N ω) (P ω) ε y})
    (hMTP : ∀ (t : ℝ) (M : ℕ),
      (∫⁻ ω, ∑' j, windowBadMass B B₂
        (fun ω v => ENNReal.ofReal t ≤ 2*actualIncidentRetainedLoss (N ω) (P ω) ε v) M ω (root ω) j ∂μ) =
      ∫⁻ ω, ∑' i, windowBadMass B B₂
        (fun ω v => ENNReal.ofReal t ≤ 2*actualIncidentRetainedLoss (N ω) (P ω) ε v) M ω i (root ω) ∂μ) :
    WindowVisibility μ
      (fun ω => if ∀ i,P ω (slot ω i) then retainedCutMatrix (N ω) (P ω) ε (slot ω)
        else fun i j => regularizedKernel (N ω) ε (slot ω i) (slot ω j))
      (fun ω i j => regularizedKernel (N ω) ε (slot ω i) (slot ω j))
      B B₂ root ep (fun ω v => 2*actualIncidentRetainedLoss (N ω) (P ω) ε v) := by
  classical
  refine ⟨hSym,hVia,hB,?_,?_,?_,hM,hWM,hMTP⟩
  · intro ω i j
    by_cases h : ∀ i,P ω (slot ω i)
    · simp only [if_pos h,cut_kernel_contrast (N ω) (P ω) hε (slot ω) h]
      exact deleteBilin_cs _ _ hε _ _
    · simp [h]
  · intro ω i
    by_cases h : ∀ i,P ω (slot ω i)
    · simp only [if_pos h,cut_kernel_contrast (N ω) (P ω) hε (slot ω) h,deleteBilin]
      exact (physical_resolvent_deletion (subNetwork (N ω) (P ω))
        (subNetwork (N ω) fun e => ¬P ω e) hε _).1
    · simp [h]
  · intro ω i
    by_cases h : ∀ i,P ω (slot ω i)
    · simp only [if_pos h]
      exact retained_incident_controls_diagonal (N ω) (P ω) hε (slot ω) h i _ (hEp ω i)
    · simp [h]

end MakWindow
