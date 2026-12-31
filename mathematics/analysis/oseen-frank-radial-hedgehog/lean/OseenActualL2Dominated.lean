import OseenActualH1Stability
open MeasureTheory Filter Set
noncomputable section
namespace OseenStability
theorem L2Converges.of_dominated (f:ℕ→V→ℝ) (u bound:V→ℝ)
    (hf:∀ n,L2mem (f n)) (hu:L2mem u) (hb:Integrable bound)
    (hd:∀ n,∀ᵐ x ∂volume,(f n x-u x)^2≤bound x)
    (ht:∀ᵐ x ∂volume,Tendsto (fun n=>f n x) atTop (nhds (u x))) :
    L2Converges f u := by
  refine ⟨hf,hu,?_⟩
  have hp : Tendsto (fun n=>∫ x,(f n x-u x)^2) atTop (nhds (∫ x:V,(0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence bound
    · intro n
      exact ((hf n).aestronglyMeasurable.sub hu.aestronglyMeasurable).pow 2
    · exact hb
    · intro n
      filter_upwards [hd n] with x hx
      rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    · filter_upwards [ht] with x hx
      have hh: Tendsto (fun n=>(f n x-u x)^2) atTop (nhds ((u x-u x)^2)) :=
        (hx.sub tendsto_const_nhds).pow 2
      simpa using hh
  simp_rw [←l2_diff_sq _ _ (hf _) hu] at hp
  rw [integral_zero] at hp
  have hh:=Real.continuous_sqrt.continuousAt.tendsto.comp hp
  simp only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] at hh
  exact tendsto_iff_norm_sub_tendsto_zero.2 hh
#print axioms L2Converges.of_dominated
end OseenStability
