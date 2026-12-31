import CDMomentAnyPure
import CDActualLowDimBridge
import OpenBallMultipartite24

namespace ChenDokovic
open CDBipartite Filter Set
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

theorem normalizedPureVector_actual {π : QMat24 X} (hπ : π∈normalizedProductRays24 X) :
    ∃ v : ∀ i, EuclideanSpace ℂ (X i), (∀ i, ‖v i‖=1) ∧
      π=multiProductRankOne24 (fun i x=>v i x) := by
  rw [normalizedProductRays_eq_unitOpen24] at hπ
  obtain ⟨u,hu,rfl⟩ := hπ
  let v (i : P) : EuclideanSpace ℂ (X i) := WithLp.toLp 2 (u i)
  refine ⟨v,?_,rfl⟩
  intro i
  rw [EuclideanSpace.norm_eq]
  have he : (∑ j : X i, ‖v i j‖^2)=1 := by
    change (∑ j : X i, ‖u i j‖^2)=1
    simp_rw [Complex.sq_norm]
    exact hu i
  rw [he,Real.sqrt_one]

theorem multiPT_empty_actual (M : QMat24 X) : multiPartialTranspose24 ∅ M=M := by
  have hs (i j : FullIdx24 X) : multiCutSwap24 (∅ : Finset P) i j = i := by
    funext k
    change (if k∈(∅ : Finset P) then j k else i k)=i k
    simp
  ext i j
  change M (multiCutSwap24 ∅ i j) (multiCutSwap24 ∅ j i)=M i j
  rw [hs,hs]

theorem CD_open_all_negative {Q₀ π : QMat24 X}
    (h₀ : Q₀∈normalizedProductRays24 X) (hπ : π∈normalizedProductRays24 X)
    (hBad : ¬ CDBipartite.PartIDimensionCriterion X)
    {U : Set (ChartVec24 X)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht π∈U)
    {K : Type*} [Fintype K] (p : K→MvPolynomial (DensityChartIdx24 X) ℝ)
    (hT : ∀ x∈U∩interior (chartSeparableOpen24 Q₀),∀ j,0≤MvPolynomial.eval x (p j)) :
    ∃ (z : ChartVec24 X) (ε : ℝ),0<ε ∧ Metric.ball z ε⊆U ∧
      ∀ x∈Metric.ball z ε, (densityChartPoint24 Q₀ x).PosDef ∧
        x∉chartSeparableOpen24 Q₀ ∧
        (∀ j,(∃ y,MvPolynomial.eval y (p j)≠0) → 0<MvPolynomial.eval x (p j)) ∧
        (∀ S,(multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef) ∧
        (3≤Fintype.card (CDBipartite.Active X) → ∀ S,x∈interior (chartGroupedOpen24 Q₀ S)) := by
  classical
  obtain ⟨v,hv,hEq⟩ := normalizedPureVector_actual hπ
  have hUv (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1) :
      densityChartCoordinates24 Q₀ hH ht (multiProductRankOne24 (fun i x=>v i x))∈U := hEq ▸ hUπ hH ht
  by_cases h3 : 3≤Fintype.card (CDBipartite.Active X)
  · obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3)≤Fintype.card (CDBipartite.Active X) from by simpa using h3)
    let j : Fin 3↪P := emb.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hj (i : Fin 3) : Nontrivial (X (j i)) :=
      Fintype.one_lt_card_iff_nontrivial.mp (emb i).2
    obtain ⟨z,ε,hε,hU',hout⟩ := qCD_OpenBall_multipartite24 j hj h₀ v hv hU hUv p hT
    refine ⟨z,ε,hε,hU',?_⟩
    intro x hx
    have h := hout x hx
    have hP := (h.2.2 ∅).2
    rw [multiPT_empty_actual] at hP
    exact ⟨hP,h.1,h.2.1,fun S=>(h.2.2 S).2,fun _ S=>(h.2.2 S).1⟩
  · have hnot : ¬ Fintype.card (CDBipartite.Active X)≤1 := fun h=>hBad (Or.inl h)
    have h2 : Fintype.card (CDBipartite.Active X)=2 := by omega
    let e : Fin 2 ≃ CDBipartite.Active X := (Fintype.equivFinOfCardEq h2).symm
    let r := Fintype.card (X (e 0).val)-1
    let s := Fintype.card (X (e 1).val)-1
    have hR : 2<r*s := by
      by_contra! H
      exact hBad (Or.inr ⟨e,H⟩)
    let e0 : X (e 0).val ≃ Fin (r+1) := Fintype.equivFinOfCardEq (by
      have h := (e 0).2; dsimp [r]; omega)
    let e1 : X (e 1).val ≃ Fin (s+1) := Fintype.equivFinOfCardEq (by
      have h := (e 1).2; dsimp [s]; omega)
    let I := {j : K // ∃ x,MvPolynomial.eval x (p j)≠0}
    letI : Fintype I := Fintype.ofFinite _
    obtain ⟨z,ε,hε,hU',hout⟩ := CD_bipartite_open_anyPure h₀ e r s e0 e1 hR v hv hU hUv
      (fun j : I=>p j) (fun j=>j.2) (fun x hx j=>hT x hx j)
    refine ⟨z,ε,hε,hU',?_⟩
    intro x hx
    have h := hout x hx
    have hP := h.2.2 ∅
    rw [multiPT_empty_actual] at hP
    exact ⟨hP,h.1,fun j hj=>h.2.1 ⟨j,hj⟩,h.2.2,fun H=> (h3 H).elim⟩

#print axioms CD_open_all_negative
end
end ChenDokovic
