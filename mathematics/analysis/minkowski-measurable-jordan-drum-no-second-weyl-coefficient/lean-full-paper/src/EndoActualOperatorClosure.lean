import EndoOriginalJordanDrum
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_actual_laplace_unique {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    {x y z : EndoActualMass D q} (h : endoActualLaplaceGraph D q x y) (h' : endoActualLaplaceGraph D q x z) : y=z :=
  endo_generic_operator_graph_unique _ (endo_actual_J_injective hd hD q hq) (endo_actual_J_dense D q) h h'

theorem endo_actual_laplace_closed (D : ℝ) (q : ℕ) :
    IsClosed {p : EndoActualMass D q × EndoActualMass D q | endoActualLaplaceGraph D q p.1 p.2} := by
  apply isClosed_eq
  · exact (endoGenericResolvent (endoActualJ D q)).continuous.comp (continuous_fst.add continuous_snd)
  · exact continuous_fst

theorem endo_generic_resolvent_compact {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (J : H→L[ℝ] F)
    (hJ : EndoSequentialCompactLinear J) : EndoSequentialCompactLinear (endoGenericResolvent J) := by
  intro f hf
  let A:=ContinuousLinearMap.adjoint J
  obtain ⟨C,hC⟩:=hf
  have hB : ∃ B:ℝ,∀ n,‖A (f n)‖≤B := by
    refine ⟨‖A‖*C,fun n=>?_⟩
    exact (A.le_opNorm (f n)).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  obtain ⟨y,φ,hφ,hy⟩:=hJ (A ∘ f) hB
  exact ⟨y,φ,hφ,hy⟩

theorem endo_actual_resolvent_compact {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ)) :
    EndoSequentialCompactLinear (E:=EndoActualMass D q) (F:=EndoActualMass D q)
      (endoGenericResolvent (E:=EndoActualForm D q) (F:=EndoActualMass D q) (endoActualJ D q)) :=
  endo_generic_resolvent_compact (endoActualJ D q) (endo_actual_J_compact hd hD q hq)

theorem endo_actual_low_eigenspace_finite {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ)) (E : ℝ) :
    FiniteDimensional ℝ (endoActualLowEigenspace D q E) := by
  by_cases hE : 0≤E
  · obtain ⟨u,l,hI,hl,hu⟩:=endo_actual_eigen_basis hd hD q hq hE
    rw [←hu]
    exact FiniteDimensional.span_of_finite ℝ (finite_range u)
  · have H : {u : EndoActualMass D q | ∃ lam≤E,EndoActualEigenvector D q lam u}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨lam,hl,hx⟩
      exact hE ((endo_actual_eigen_nonnegative hx).trans hl)
    unfold endoActualLowEigenspace
    rw [H,Submodule.span_empty]
    infer_instance

#print axioms endo_actual_laplace_unique
#print axioms endo_actual_laplace_closed
#print axioms endo_actual_resolvent_compact
#print axioms endo_actual_low_eigenspace_finite
end EndoConnected
