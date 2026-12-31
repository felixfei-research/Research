import RKBoundedStrictGram
import RKStrictGram
import RKUniformNecessity
open Filter Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology ContDiff Matrix NNReal
namespace RKUniform
open RKCertificateDual
noncomputable section
variable {n : ℕ}
theorem fixed_step_counterexample_of_strict_gram_bounded
    (A : Tableau n) (ρ : ℝ) (hρ : 0<ρ) (t h : ℝ) (hh : 0<h)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
    (hstrict : ∀ e, 0 < frobenius (q A ρ e) G) (r : Fin n → ℝ) (hr : ∀ i, r i≤0)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*frobenius (uniformM A) G) :
    ∃ f : ℝ × EuclideanSpace ℝ (Option (Fin n)) → EuclideanSpace ℝ (Option (Fin n)),
      ∃ u : EuclideanSpace ℝ (Option (Fin n)), ‖u‖=1 ∧ (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧
      (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
      (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ (ρ/h)*‖x-y‖) ∧
      ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  obtain ⟨u,p,hu,huo,he⟩ := gram_with_unit_of_psd G hG
  let H := EuclideanSpace ℝ (Option (Fin n))
  borelize H
  have hρh : 0<ρ/h := div_pos hρ hh
  have hstep (i j : Fin n) (hne : i≠j) (hc : A.c i=A.c j) :
      ‖p i-p j‖ < (ρ/h)*‖h • (rayStageVec A p i-rayStageVec A p j)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,← mul_assoc,div_mul_cancel₀ _ (ne_of_gt hh)]
    have haux (e : Edges A) : ‖p e.val.1-p e.val.2‖ <
        ρ*‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖ := by
      have hh := hstrict e
      rw [← he,q_on_actual_gram] at hh
      nlinarith [norm_nonneg (p e.val.1-p e.val.2),mul_nonneg hρ.le
        (norm_nonneg (rayStageVec A p e.val.1-rayStageVec A p e.val.2))]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact haux ⟨(i,j),hlt,hc⟩
    · simpa only [norm_sub_rev (p j) (p i),norm_sub_rev (rayStageVec A p j) (rayStageVec A p i)]
        using haux ⟨(j,i),hlt,hc.symm⟩
  have hbad' : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (uniformM A) p := by
    rw [← frobenius_gram_pairing,he]
    exact hbad
  obtain ⟨f,hfb,hfs,hF,hLip,hg⟩ := strict_gram_vectors_grow_actual_step_bounded
    (Measure.addHaar : Measure H) A t h (ρ/h) hh hρh u p r hu huo hr hstep hbad'
  exact ⟨f,u,hu,hfb,hfs,hF,hLip,hg⟩
end
end RKUniform
#print axioms RKUniform.fixed_step_counterexample_of_strict_gram_bounded
