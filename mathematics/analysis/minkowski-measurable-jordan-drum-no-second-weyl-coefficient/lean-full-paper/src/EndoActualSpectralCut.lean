import EndoActualOperator
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_actual_trial_iff (D : ℝ) (q : ℕ) (E : ℝ) (d : ℕ) :
    EndoMassTrial (endoActualJ D q) E d ↔ TraceFormAdmissible (endoDirichletGraph (endoActualDomain D q)) E d := by
  constructor
  · rintro ⟨u,hO,hE⟩
    let v (i : Fin d) : GradGraph := (u i).val.ofLp
    have hV : ∀ i,v i∈endoDirichletGraph (endoActualDomain D q) := fun i=>(u i).property
    refine ⟨v,hV,?_,fun c=>?_⟩
    · rw [orthonormal_iff_ite] at hO ⊢
      exact hO
    · have H := hE c
      rw [endo_actual_J_norm] at H
      have hM : ‖endoActualJ D q (∑ i,c i • u i)‖^2=∑ i,c i^2 := by
        rw [map_sum];simp_rw [map_smul]
        exact endo_ortho_sum_norm hO c
      have hG : endoActualGrad D q (∑ i,c i • u i)=∑ i,c i • (v i).2 := by
        simp only [map_sum,map_smul]
        rfl
      rw [hM,hG] at H
      linarith
  · rintro ⟨v,hV,hO,hE⟩
    let u (i : Fin d) : EndoActualForm D q := ⟨WithLp.toLp 2 (v i),hV i⟩
    have hU : Orthonormal ℝ (endoActualJ D q ∘ u) := by
      rw [orthonormal_iff_ite] at hO ⊢
      exact hO
    refine ⟨u,hU,fun c=>?_⟩
    rw [endo_actual_J_norm]
    have hM : ‖endoActualJ D q (∑ i,c i • u i)‖^2=∑ i,c i^2 := by
      rw [map_sum];simp_rw [map_smul]
      exact endo_ortho_sum_norm hU c
    have hG : endoActualGrad D q (∑ i,c i • u i)=∑ i,c i • (v i).2 := by
      simp only [map_sum,map_smul]
      rfl
    rw [hM,hG]
    linarith [hE c]

theorem endo_actual_spectral_cut {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    {E : ℝ} (hE : 0≤E) :
    Nonempty (EndoSpectralCut (endoActualJ D q) (1+E)⁻¹ (endoActualCount hd hD q E)) := by
  apply endo_mass_trial_spectral_cut _ (endo_actual_J_injective hd hD q hq) (endo_actual_J_compact hd hD q hq) hE
  · exact (endo_actual_trial_iff D q E _).mpr ((endo_actual_count_exact hd hD q hq E _).mp le_rfl)
  · intro h
    have H := (endo_actual_count_exact hd hD q hq E _).mpr ((endo_actual_trial_iff D q E _).mp h)
    omega

#print axioms endo_actual_trial_iff
#print axioms endo_actual_spectral_cut
end EndoConnected
