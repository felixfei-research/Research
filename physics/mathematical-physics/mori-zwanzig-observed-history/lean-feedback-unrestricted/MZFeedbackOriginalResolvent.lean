import MZFeedbackUnrestrictedGraph
import MZFilteredGeneratorGraphDraft
/- The Laplace operator is extracted from public MZFilteredGeneratorClosedDraft.lean
   blob 25ccf4dc69e706f4f036b603861c659be06d50ed by renaming and dropping unused imports. -/
open Set Filter MeasureTheory
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def unrestrictedResolventCLM (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (z : ℂ) (hz : 0<z.re) : H →L[ℂ] H := by
  let A : H →ₗ[ℂ] H :=
    { toFun := semigroupLaplace U z
      map_add' := fun x y => by
        simp only [semigroupLaplace,map_add,smul_add]
        exact integral_add (laplace_integrable U hU hc z hz x) (laplace_integrable U hU hc z hz y)
      map_smul' := fun c x => by
        simp only [semigroupLaplace,map_smul,RingHom.id_apply]
        simp_rw [smul_comm (Complex.exp (-z*(_ : ℂ))) c]
        rw [integral_smul] }
  refine A.mkContinuous (1/z.re) fun v => ?_
  change ‖semigroupLaplace U z v‖≤ _
  have hi := laplace_integrable U hU hc z hz v
  have hw := (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul ‖v‖
  unfold semigroupLaplace
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), ‖v‖ * Real.exp (-z.re*t) := by
      apply integral_mono_ae hi.norm hw
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hc t ht.le v) (Real.exp_nonneg _)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (a := -z.re) (by linarith)]
      simp [div_eq_mul_inv,mul_comm]

@[simp] theorem unrestrictedResolventCLM_apply (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (z : ℂ) (hz : 0<z.re) (v : H) :
    unrestrictedResolventCLM U hU hc z hz v=semigroupLaplace U z v := rfl


theorem unrestricted_original_lift
    (U : ℝ → H →L[ℂ] H) (L : H →ₗ.[ℂ] H)
    (hU : MZRawDyson.SemigroupOnPositive U) (hgen : MZRawDyson.GeneratedBy L U)
    (hc : ∀ t≥0,∀ v,‖U t v‖≤‖v‖) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ R : H →L[ℂ] H, ∀ k, (R k,(ρ:ℂ) • R k-k) ∈ L.graph := by
  let R := unrestrictedResolventCLM U hU.1 hc (ρ:ℂ) (by simpa using hρ)
  refine ⟨R,fun k => (hgen _ _).mpr ?_⟩
  exact actual_laplace_generator_pair U hU.1 hc hU.2.2 hU.2.1 (ρ:ℂ) (by simpa using hρ) k

end MZResidue
