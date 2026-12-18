import MZFilteredDifferenceDraft

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

def actualC (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (t : ℝ) : E→L[ℂ] E :=
  J.toContinuousLinearMap.adjoint.comp ((U t).comp J.toContinuousLinearMap)

theorem actualG_apply_integral (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (z : ℂ) (hz : 0<z.re) (v : E) :
    (actualG U J z).toEuclideanLin v =
      ∫ t in Ioi (0:ℝ), Complex.exp (-z*(t:ℂ)) • actualC U J t v := by
  have hI := laplace_integrable U hcont hc z hz (J v)
  have ht : J.toContinuousLinearMap.adjoint (semigroupLaplace U z (J v)) =
      ∫ t in Ioi (0:ℝ), Complex.exp (-z*(t:ℂ)) • actualC U J t v := by
    rw [semigroupLaplace, ← J.toContinuousLinearMap.adjoint.integral_comp_comm hI]
    simp [actualC]
  rw [← ht]
  apply ext_inner_left ℂ
  intro w
  rw [actualG_action_pair U J hcont hc z hz, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem actualC_laplace_integrable (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (z : ℂ) (hz : 0<z.re) (v : E) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • actualC U J t v) (Ioi 0) := by
  have hi := laplace_integrable U hcont hc z hz (J v)
  simpa [actualC] using J.toContinuousLinearMap.adjoint.integrable_comp hi

theorem actualG_comparison (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (V : ℝ → H' →L[ℂ] H') (K : E →ₗᵢ[ℂ] H')
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hV : ∀ v, ContinuousOn (fun s => V s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (hVc : ∀ s≥0,∀ v, ‖V s v‖≤‖v‖)
    (ε : ℝ) (hε : 0≤ε) (hall : ∀ t≥0, ‖actualC V K t-actualC U J t‖≤ε)
    (z : ℂ) (hz : 0<z.re) :
    ‖actualG V K z-actualG U J z‖≤ε/z.re := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(actualG V K z-actualG U J z).toEuclideanLin v‖≤_
  rw [map_sub,LinearMap.sub_apply,actualG_apply_integral V K hV hVc z hz,
    actualG_apply_integral U J hU hUc z hz]
  have hi := actualC_laplace_integrable U J hU hUc z hz v
  have hj := actualC_laplace_integrable V K hV hVc z hz v
  rw [← MeasureTheory.integral_sub hj hi]
  let g : ℝ→ℝ := fun t => (ε*‖v‖)*Real.exp (-z.re*t)
  have hg : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0:ℝ),g t := by
      apply integral_mono_ae (hj.sub hi).norm hg
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Pi.sub_apply,← smul_sub,norm_smul,Complex.norm_exp,Complex.mul_re,
        Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      change Real.exp (-z.re*t)*‖(actualC V K t-actualC U J t) v‖≤_
      have hh := ((actualC V K t-actualC U J t).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hall t ht.le) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)).trans_eq (by unfold g; ring)
    _ = _ := by
      unfold g
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hz)]
      simp
      ring

#print axioms actualG_comparison
end MZResidue
