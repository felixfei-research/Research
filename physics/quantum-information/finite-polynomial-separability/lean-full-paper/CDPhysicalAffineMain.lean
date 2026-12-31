import CDFullAffineChart

namespace ChenDokovic
open Set Filter
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

def actualAffineSeparable : Set (ActualHermitianTraceOne X) :=
  {M | M.val∈traceOneSeparableOpen24 X}

def actualAffineGrouped (S : Finset P) : Set (ActualHermitianTraceOne X) :=
  {M | groupedCutCone24 S X M.val}

theorem CD_actual_full_affine_ball (π : ActualHermitianTraceOne X)
    (hπ : π.val∈normalizedProductRays24 X)
    (hBad : ¬ CDBipartite.PartIDimensionCriterion X)
    {U : Set (ActualHermitianTraceOne X)} (hU : IsOpen U) (hUπ : π∈U)
    {K : Type*} [Fintype K] (p : K→MvPolynomial (CDBipartite.MatrixCoord (FullIdx24 X)) ℝ)
    (hT : ∀ M∈U∩interior (actualAffineSeparable (X:=X)),∀ j,0≤MvPolynomial.eval (CDBipartite.coords M.val) (p j)) :
    ∃ (z : ActualHermitianTraceOne X) (e : ℝ), 0<e ∧ Metric.ball z e⊆U ∧
      ∀ M∈Metric.ball z e, M.val.PosDef ∧ M∉actualAffineSeparable (X:=X) ∧
        (∀ j,(∃ N : ActualHermitianTraceOne X,MvPolynomial.eval (CDBipartite.coords N.val) (p j)≠0) →
          0<MvPolynomial.eval (CDBipartite.coords M.val) (p j)) ∧
        (∀ S,(multiPartialTranspose24 S M.val).PosDef) ∧
        (3≤Fintype.card (CDBipartite.Active X) → ∀ S,M∈interior (actualAffineGrouped (X:=X) S)) := by
  classical
  let Q₀ := π.val
  let hH := π.property.1
  let ht := π.property.2
  let F := actualFullAffineChart Q₀ hH ht
  let V := F ⁻¹' U
  let q (j : K) := restrictToFullAffine Q₀ (p j)
  have hV : IsOpen V := hU.preimage F.continuous
  have href (h₁ : Q₀.IsHermitian) (h₂ : realTrace24 Q₀=1) :
      densityChartCoordinates24 Q₀ h₁ h₂ π.val∈V := by
    change F (F.symm π)∈U
    rwa [F.apply_symm_apply]
  have hSep : F ⁻¹' actualAffineSeparable (X:=X) = chartSeparableOpen24 Q₀ := rfl
  have hGr (S : Finset P) : F ⁻¹' actualAffineGrouped (X:=X) S = chartGroupedOpen24 Q₀ S := rfl
  have hqT (x : ChartVec24 X) (hx : x∈V∩interior (chartSeparableOpen24 Q₀)) (j : K) :
      0≤MvPolynomial.eval x (q j) := by
    rw [eval_restrictToFullAffine]
    have hy : F x∈interior (actualAffineSeparable (X:=X)) := by
      have hh := F.preimage_interior (actualAffineSeparable (X:=X))
      rw [hSep] at hh
      rw [←hh] at hx
      exact hx.2
    exact hT (F x) ⟨hx.1,hy⟩ j
  obtain ⟨z,e,he,hB,hOut⟩ := CD_open_all_negative hπ hπ hBad hV href q hqT
  let O := F '' Metric.ball z e
  have hO : IsOpen O := F.isOpenMap _ Metric.isOpen_ball
  have hz : F z∈O := ⟨z,Metric.mem_ball_self he,rfl⟩
  have hOU : O⊆U := by
    rintro M ⟨x,hx,rfl⟩
    exact hB hx
  obtain ⟨d,hd,hD⟩ := Metric.isOpen_iff.mp hO (F z) hz
  refine ⟨F z,d,hd,hD.trans hOU,?_⟩
  intro M hM
  obtain ⟨x,hx,rfl⟩ := hD hM
  have h := hOut x hx
  refine ⟨h.1,h.2.1,?_,h.2.2.2.1,?_⟩
  · intro j hj
    have hn : ∃ y,MvPolynomial.eval y (q j)≠0 := by
      obtain ⟨N,hN⟩ := hj
      refine ⟨F.symm N,?_⟩
      rw [eval_restrictToFullAffine]
      change MvPolynomial.eval (CDBipartite.coords (F (F.symm N)).val) (p j)≠0
      rwa [F.apply_symm_apply]
    exact (eval_restrictToFullAffine Q₀ (p j) x) ▸ h.2.2.1 j hn
  · intro h3 S
    have hh := F.preimage_interior (actualAffineGrouped (X:=X) S)
    rw [hGr] at hh
    have hxS := h.2.2.2.2 h3 S
    rwa [←hh] at hxS

#print axioms CD_actual_full_affine_ball
end
end ChenDokovic
