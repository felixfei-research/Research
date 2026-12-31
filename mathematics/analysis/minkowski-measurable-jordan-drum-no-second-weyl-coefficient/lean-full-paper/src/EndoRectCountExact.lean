import EndoRectCountObstruction
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_rect_count_lower {a b E : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (d : ℕ)
    (hd : d≤(endoModeFinset a b s t E).card) : EndoRectAdmissible a b s t E d := by
  classical
  let S := endoModeFinset a b s t E
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (by simp))
  let k : Fin d→ℕ×ℕ := fun i=>(e.symm (Fin.castLE hd i)).val
  have hk : Function.Injective k := by
    intro i j h
    have H : e.symm (Fin.castLE hd i)=e.symm (Fin.castLE hd j) := Subtype.ext h
    exact Fin.ext (congrArg (fun x : Fin S.card => x.val) (e.symm.injective H))
  have hm (i : Fin d) : k i∈S := (e.symm (Fin.castLE hd i)).property
  let u : Fin d→endoRectH1 a b := fun i=>endoModeJet a b s t (k i)
  have hO : Orthonormal ℝ (endoH1Mass a b ∘ u) := by
    have H : endoH1Mass a b ∘ u = endoModeLp a b s t ∘ k := by
      funext i
      exact endo_modeJet_mass _ _ _ _ _
    rw [H]
    exact (endo_rectMode_orthonormal ha hb s t).comp k hk
  have hBC (i : Fin d) : EndoModeBC s t (u i) := endo_modeJet_BC ha hb s t _
  refine ⟨u,hO,hBC,fun c=>?_⟩
  let v := ∑ i,c i • u i
  have hvBC : EndoModeBC s t v := endoModeBC_sum (fun i=>c i • u i) Finset.univ
    (fun i _=>endoModeBC_smul _ (hBC i))
  have hMass : ‖endoH1Mass a b v‖^2=∑ i,c i^2 := by
    unfold v
    rw [map_sum]
    simp_rw [map_smul]
    exact endo_ortho_sum_norm hO c
  have hZ (q : ℕ×ℕ) (hq : q∉S) : endoMassCoeff s t v q=0 := by
    change ⟪endoModeLp a b s t q,endoH1Mass a b v⟫_ℝ=0
    unfold v
    rw [map_sum,inner_sum]
    simp_rw [map_smul,real_inner_smul_right]
    apply Finset.sum_eq_zero
    intro i _
    change c i * ⟪endoModeLp a b s t q,endoModeLp a b s t (k i)⟫_ℝ=0
    have hne : q≠k i := by intro H;exact hq (H ▸ hm i)
    rw [endo_rectMode_inner ha hb,if_neg hne,mul_zero]
  obtain ⟨hS,hE⟩ := endo_diagonal_energy ha hb s t v hvBC.1 hvBC.2
  have hM : Summable (fun k => (endoMassCoeff s t v k)^2) := endo_mode_coeff_summable ha hb s t _
  have hP : (∑' k,(endoMassCoeff s t v k)^2)=‖endoH1Mass a b v‖^2 := endo_mode_parseval ha hb s t _
  have H : ∀ q,endoModeEigenvalue a b s t q*(endoMassCoeff s t v q)^2≤E*(endoMassCoeff s t v q)^2 := by
    intro q
    by_cases hq:q∈S
    · exact mul_le_mul_of_nonneg_right ((endo_modeFinset_mem ha hb s t q).mp hq) (sq_nonneg _)
    · rw [hZ q hq]
      simp
  have HH := hS.tsum_le_tsum H (hM.mul_left E)
  rw [tsum_mul_left,hP,hE,←endo_grad_norm,hMass] at HH
  exact HH

theorem endo_rect_count_exact {a b E : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (d : ℕ) :
    d≤(endoModeFinset a b s t E).card ↔ EndoRectAdmissible a b s t E d :=
  ⟨endo_rect_count_lower ha hb s t d,endo_rect_count_upper ha hb s t d⟩

#print axioms endo_rect_count_lower
#print axioms endo_rect_count_exact
end EndoConnected
