import MZFilteredGeneratorGraphDraft
import MZStripContourDraft

open Set Filter MeasureTheory
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def actualResolventCLM (U : ℝ → H →L[ℂ] H)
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

@[simp] theorem actualResolventCLM_apply (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (z : ℂ) (hz : 0<z.re) (v : H) :
    actualResolventCLM U hU hc z hz v=semigroupLaplace U z v := rfl

theorem generatorGraph_iff_resolvent (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (β : ℂ) (hβ : 0<β.re) (x y : H) :
    InGeneratorGraph U x y ↔ x=actualResolventCLM U hU hc β hβ (β • x-y) := by
  constructor
  · exact fun h => (actual_laplace_recovers_generator_pair U hU hc hu h0 β hβ h).symm
  · intro h
    have hl := actual_laplace_generator_pair U hU hc hu h0 β hβ (β • x-y)
    rw [← actualResolventCLM_apply U hU hc β hβ, ← h] at hl
    simpa only [sub_sub_cancel] using hl

theorem generatorGraph_closed (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) :
    IsClosed {p : H×H | InGeneratorGraph U p.1 p.2} := by
  let R := actualResolventCLM U hU hc 1 (by norm_num)
  have he : {p : H×H | InGeneratorGraph U p.1 p.2} = {p : H×H | p.1 = R (p.1-p.2)} := by
    apply Set.ext
    intro p
    change InGeneratorGraph U p.1 p.2 ↔ _
    simpa only [R,one_smul] using generatorGraph_iff_resolvent U hU hc hu h0 1 (by norm_num) p.1 p.2
  rw [he]
  exact isClosed_eq continuous_fst (R.continuous.comp (continuous_fst.sub continuous_snd))

theorem generatorGraph_integral (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (x y : α → H)
    (hx : Integrable x μ) (hy : Integrable y μ)
    (h : ∀ᵐ t ∂μ, InGeneratorGraph U (x t) (y t)) :
    InGeneratorGraph U (∫ t, x t ∂μ) (∫ t, y t ∂μ) := by
  let R := actualResolventCLM U hU hc 1 (by norm_num)
  have hp (v w : H) : InGeneratorGraph U v w ↔ v=R (v-w) := by
    simpa only [R,one_smul] using generatorGraph_iff_resolvent U hU hc hu h0 1 (by norm_num) v w
  apply (hp _ _).mpr
  rw [← integral_sub hx hy]
  change (∫ t, x t ∂μ) = R (∫ t, (x-y) t ∂μ)
  rw [← R.integral_comp_comm (hx.sub hy)]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  exact (hp _ _).mp ht

#print axioms generatorGraph_closed
#print axioms generatorGraph_integral
end MZResidue
