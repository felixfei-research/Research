import CDChartPPTPolys
import CDMixedAffineOpen

namespace ChenDokovic
open Filter Set
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

theorem chartMoment_open_nearReference {Q₀ : QMat24 X}
    (h₀ : Q₀∈normalizedProductRays24 X) (E : CDBipartite.V25 →ₗ[ℝ] QMat24 X)
    (hE : ∀ m : CDBipartite.V25, m 0=1 → (E m).IsHermitian ∧ realTrace24 (E m)=1)
    (hS : ∀ m : CDBipartite.V25, m 0=1 → (E m∈traceOneSeparableOpen24 X ↔ m∈CDBipartite.moments))
    {U : Set (ChartVec24 X)} (hU : IsOpen U)
    (hUL : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht (E CDBipartite.momentL)∈U)
    {K : Type*} [Fintype K] (p : K→MvPolynomial (DensityChartIdx24 X) ℝ)
    (hp : ∀ j, ∃ x, MvPolynomial.eval x (p j)≠0)
    (hT : ∀ x∈U∩interior (chartSeparableOpen24 Q₀), ∀ j,0≤MvPolynomial.eval x (p j)) :
    ∃ O : Set (ChartVec24 X), IsOpen O ∧ O.Nonempty ∧ O⊆U ∧
      ∀ x∈O, x∉chartSeparableOpen24 Q₀ ∧
        (∀ j,0<MvPolynomial.eval x (p j)) ∧
        ∀ S, (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  classical
  have hH := normalizedProductRays_herm24 h₀
  have ht : realTrace24 Q₀=1 := h₀.choose_spec.choose_spec.2.2.2
  let L := (densityChartCoordinates24 Q₀ hH ht).comp E
  have hA (m : CDBipartite.V25) (hm : m 0=1) :
      (0+L m∈chartSeparableOpen24 Q₀ ↔ m∈CDBipartite.moments) := by
    rw [zero_add]
    have hEm : E m∈Set.range (densityChartPoint24 Q₀) := by
      rw [densityChartPoint_image24 hH ht]; exact hE m hm
    obtain ⟨x,hx⟩ := hEm
    change densityChartPoint24 Q₀ (densityChartCoordinates24 Q₀ hH ht (E m))∈traceOneSeparableOpen24 X ↔ _
    rw [←hx,densityChartPoint_leftInverse24 hH ht,hx]
    exact hS m hm
  let J := K ⊕ (Finset P × Fin (Fintype.card (FullIdx24 X)))
  let q : J → MvPolynomial (DensityChartIdx24 X) ℝ :=
    Sum.elim p (fun j=>chartPTTest Q₀ j.1 j.2)
  have hq (j : J) : ∃ x, MvPolynomial.eval x (q j)≠0 := by
    cases j with
    | inl j => exact hp j
    | inr j => exact chartPTTest_nonzero Q₀ hH ht j.1 j.2 j.2.isLt
  have hqT (x : ChartVec24 X) (hx : x∈U∩interior (chartSeparableOpen24 Q₀)) (j : J) :
      0≤MvPolynomial.eval x (q j) := by
    cases j with
    | inl j => exact hT x hx j
    | inr j => exact chartPTTest_nonneg Q₀ j.1 j.2 j.2.isLt x (interior_subset hx.2)
  obtain ⟨R,hR,hRp⟩ := chartSeparable_chooseGenericOpen24 h₀ q hq
  obtain ⟨z,hzU,hzS,hzP⟩ := CDBipartite.mixedMoment_affine_open L 0 (chartSeparableOpen24 Q₀) U
    (chartSeparable_closedOpen24 h₀) (chartSeparable_convexOpen24 Q₀) hU
    (by simpa [L] using hUL hH ht) hA R hR q hRp hqT
  let O : Set (ChartVec24 X) := U∩(chartSeparableOpen24 Q₀)ᶜ∩{x | ∀ j,0<MvPolynomial.eval x (q j)}
  have hOpen : IsOpen O := by
    have hqOpen : IsOpen {x : ChartVec24 X | ∀ j,0<MvPolynomial.eval x (q j)} := by
      rw [show {x : ChartVec24 X | ∀ j,0<MvPolynomial.eval x (q j)} =
        ⋂ j, {x | 0<MvPolynomial.eval x (q j)} by ext x; simp]
      apply isOpen_iInter_of_finite
      intro j
      exact isOpen_lt continuous_const (continuous_qPolynomial24 (q j))
    exact (hU.inter (chartSeparable_closedOpen24 h₀).isOpen_compl).inter hqOpen
  refine ⟨O,hOpen,⟨z,⟨⟨hzU,hzS⟩,hzP⟩⟩,fun _ hx=>hx.1.1,?_⟩
  intro x hx
  refine ⟨hx.1.2,fun j=>hx.2 (Sum.inl j),?_⟩
  apply chartPTTest_strict Q₀ hH ht x
  intro S j hj
  exact hx.2 (Sum.inr (S,⟨j,hj⟩))

#print axioms chartMoment_open_nearReference
end
end ChenDokovic
