import EndoGramCutComplete
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def EndoActualEigenvector (D : ℝ) (q : ℕ) (lam : ℝ) (u : EndoActualMass D q) : Prop :=
  u≠0 ∧ endoActualLaplaceGraph D q u (lam • u)

def endoActualLowEigenspace (D : ℝ) (q : ℕ) (E : ℝ) : Submodule ℝ (EndoActualMass D q) :=
  Submodule.span ℝ {u | ∃ lam≤E,EndoActualEigenvector D q lam u}

theorem endo_actual_eigen_nonnegative {D : ℝ} {q : ℕ} {lam : ℝ} {x : EndoActualMass D q}
    (h : EndoActualEigenvector D q lam x) : 0≤lam := by
  obtain ⟨u,hu,hU⟩:=(endo_actual_laplace_form D q x (lam • x)).mp h.2
  have H:=hU u
  rw [hu,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at H
  exact nonneg_of_mul_nonneg_left (H ▸ sq_nonneg ‖endoActualGrad D q u‖) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h.1))

theorem endo_actual_eigen_basis {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    {E : ℝ} (hE : 0≤E) :
    ∃ u : Fin (endoActualCount hd hD q E)→EndoActualMass D q,∃ vals : Fin (endoActualCount hd hD q E)→ℝ,
      LinearIndependent ℝ u ∧ (∀ i,vals i≤E ∧ EndoActualEigenvector D q (vals i) (u i)) ∧
      Submodule.span ℝ (range u)=endoActualLowEigenspace D q E := by
  let J:=endoActualJ D q
  have hJ := endo_actual_J_injective hd hD q hq
  obtain ⟨P⟩:=endo_actual_spectral_cut hd hD q hq hE
  let u := J ∘ P.eigs.v
  let vals (i : Fin (endoActualCount hd hD q E)) := (P.eigs.μ i)⁻¹-1
  have hI : LinearIndependent ℝ u := P.eigs.orthonormal.linearIndependent.map' J.toLinearMap (LinearMap.ker_eq_bot.mpr hJ)
  have hEV (i : Fin (endoActualCount hd hD q E)) : vals i≤E ∧ EndoActualEigenvector D q (vals i) (u i) := by
    refine ⟨?_,?_,endo_gram_physical_eigen J (P.eigs.v i) (P.eigs.pos i) (P.eigs.eigen i)⟩
    · have H := (inv_le_comm₀ (P.eigs.pos i) (by positivity : 0<1+E)).mpr (P.low i)
      dsimp [vals];linarith
    · intro h
      have H := hJ (h.trans (map_zero J).symm)
      exact (P.eigs.orthonormal.ne_zero i) H
  refine ⟨u,vals,hI,hEV,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact Submodule.subset_span ⟨vals i,(hEV i).1,(hEV i).2⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨lam,hL,hX⟩
    have hl := endo_actual_eigen_nonnegative hX
    obtain ⟨v,hv,hG⟩:=endo_physical_gram_eigen J hJ hl hX.2
    have hμ : (1+E)⁻¹≤(1+lam)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
    have hV:=endo_cut_gram_complete P v (1+lam)⁻¹ hμ hG
    have H:=Submodule.mem_map_of_mem (f:=J.toLinearMap) hV
    rw [Submodule.map_span] at H
    have he : J '' range P.eigs.v=range u := by
      ext z
      constructor
      · rintro ⟨a,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩;exact ⟨P.eigs.v i,⟨i,rfl⟩,rfl⟩
    change J v∈Submodule.span ℝ (J '' range P.eigs.v) at H
    rw [he,hv] at H
    exact H

theorem endo_actual_eigen_count {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    (E : ℝ) : Module.finrank ℝ (endoActualLowEigenspace D q E)=endoActualCount hd hD q E := by
  by_cases hE : 0≤E
  · obtain ⟨u,l,hI,hl,hu⟩:=endo_actual_eigen_basis hd hD q hq hE
    rw [←hu,finrank_span_eq_card hI,Fintype.card_fin]
  · have H : {u : EndoActualMass D q | ∃ lam≤E,EndoActualEigenvector D q lam u}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨lam,hl,hx⟩
      exact hE ((endo_actual_eigen_nonnegative hx).trans hl)
    unfold endoActualLowEigenspace endoActualCount
    rw [H,Submodule.span_empty,dif_neg hE,finrank_bot]

#print axioms endo_actual_eigen_nonnegative
#print axioms endo_actual_eigen_basis
#print axioms endo_actual_eigen_count
end EndoConnected
