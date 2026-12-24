import LiebActualWeakSobolevClosed
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Sequences

/-! Exact final topological gluing of the positive-error construction
and the diagonal identity. Strong diagonal limits proved in earlier
modules may be supplied by the physical Sobolev interfaces. This
module is not an assertion that these interfaces are already realized. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_joint_repair_from_positive_and_diagonal
    {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [FirstCountableTopology X] [FirstCountableTopology S]
    (p : X→S) (E : X×S→ℝ) (Epos : Continuous E)
    (hE : ∀ z,0≤E z) (hZero : ∀ z,E z=0↔z.2=p z.1)
    (P : X×S→X)
    (hPos : ContinuousOn P {z | 0<E z})
    (hPosDensity : ∀ z,0<E z→p (P z)=z.2)
    (hDiagonal : ∀ z,E z=0→∀ u : ℕ→X×S,Tendsto u atTop (𝓝 z)→
      (∀ᶠ n in atTop,0<E (u n))→Tendsto (P ∘ u) atTop (𝓝 z.1)) :
    ∃ T : X×S→X,Continuous T ∧ (∀ z,p (T z)=z.2) ∧ (∀ x,T (x,p x)=x) := by
  classical
  let Q : X×S→X := fun z=>if 0<E z then P z else z.1
  have hopen : IsOpen {z : X×S | 0<E z} := isOpen_lt continuous_const Epos
  have hFront (z : X×S) (hz : z∈frontier {z | 0<E z}) : E z=0 := by
    have hn : ¬0<E z := by
      intro h
      exact hz.2 (by rwa [hopen.interior_eq])
    exact le_antisymm (le_of_not_gt hn) (hE z)
  have hC : Continuous Q := by
    unfold Q
    apply continuous_if'
    · intro z hz
      have h0 := hFront z hz
      rw [h0,if_neg (lt_irrefl _)]
      rw [Filter.tendsto_iff_seq_tendsto]
      intro u hu
      have hh := tendsto_nhdsWithin_iff.mp hu
      exact hDiagonal z h0 u hh.1 hh.2
    · intro z hz
      have h0 := hFront z hz
      rw [h0,if_neg (lt_irrefl _)]
      exact continuous_fst.continuousAt.continuousWithinAt
    · exact hPos
    · exact continuous_fst.continuousOn
  refine ⟨Q,hC,?_,?_⟩
  · intro z
    by_cases hz : 0<E z
    · simp [Q,hz,hPosDensity z hz]
    · have h0 := le_antisymm (le_of_not_gt hz) (hE z)
      simp [Q,hz,((hZero z).1 h0).symm]
  · intro x
    have h0 : E (x,p x)=0 := (hZero (x,p x)).2 rfl
    simp [Q,h0]

theorem actual_repair_fiber_retraction
    {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (p : X→S) (T : X×S→X) (hT : Continuous T)
    (hP : ∀ z,p (T z)=z.2) (hFix : ∀ x,T (x,p x)=x)
    (s : S) :
    ∃ r : X→{x : X // p x=s},Continuous r ∧ ∀ x : {x : X // p x=s},r x=x := by
  refine ⟨fun x=>⟨T (x,s),hP (x,s)⟩,?_ ,?_⟩
  · exact (hT.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  · intro ⟨x,hx⟩
    apply Subtype.ext
    change T (x,s)=x
    rw [←hx,hFix]

theorem actual_repair_fiber_contraction
    {X S I : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace I]
    (p : X→S) (T : X×S→X) (hT : Continuous T)
    (hP : ∀ z,p (T z)=z.2) (hFix : ∀ x,T (x,p x)=x)
    (s : S) (zero one : I) (x0 : X)
    (H : X×I→X) (hH : Continuous H) (hStart : ∀ x,H (x,zero)=x) (hEnd : ∀ x,H (x,one)=x0) :
    ∃ c : {x : X // p x=s},∃ K : ({x : X // p x=s}×I)→{x : X // p x=s},
      Continuous K ∧ (∀ x,K (x,zero)=x) ∧ ∀ x,K (x,one)=c := by
  obtain ⟨r,hr,hId⟩ := actual_repair_fiber_retraction p T hT hP hFix s
  let f (z : {x : X // p x=s}×I) := r (H (z.1.val,z.2))
  refine ⟨r x0,f,hr.comp (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)),?_,?_⟩
  · intro x
    change r (H (x.val,zero))=x
    rw [hStart,hId]
  · intro x
    change r (H (x.val,one))=r x0
    rw [hEnd]

#print axioms actual_joint_repair_from_positive_and_diagonal
#print axioms actual_repair_fiber_retraction
#print axioms actual_repair_fiber_contraction
end
end LiebFiniteSpinSewing
