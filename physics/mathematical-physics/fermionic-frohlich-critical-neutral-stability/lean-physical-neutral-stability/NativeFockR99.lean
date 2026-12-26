import NativeFockR98

/-! Actual scalar field pair products are integrable at every distinct
configuration. This licenses the subsequent genuine finite-sum
expansions, including the singular short scalar profile in L¹. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem shortSActual_integrable (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i:ι):
    Integrable (shortSActual c0 α i X) volume := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  have hR:0<physicalRadius c0 α i X:=actual_short_frame_radius_pos X hx c0 α hc0 hα i
  have h:=translated_physical_scale_integrable _ hR _ (unit_radial_short_integrable _ hχ hright hχb _ hD hDb) (X i)
  exact h.const_mul _

theorem shortDActual_memLp (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i:ι)(l:Fin 3):
    MemLp (shortDActual c0 α i l X) 2 volume := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  have hR:0<physicalRadius c0 α i X:=actual_short_frame_radius_pos X hx c0 α hc0 hα i
  have hm:=scaled_profile_measurable (physicalRadius c0 α i X) (((physicalRadius c0 α i X)⁻¹)^2) (unit_radial_D_measurable _ hχ l) (X i)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (actual_scaled_profile_sq_integrable _ _ hR _ (unit_radial_D_sq_integrable _ hχ hright _ hD hDb l) _)

theorem fixedEll_memLp (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i:ι):
    MemLp (fixedEll X c0 α i) 2 volume :=
  fixed_long_memLp _ (actual_short_frame_radius_pos X hx c0 α hc0 hα i) (X i)

theorem fixedEll_bounded (c0 α:ℝ)(X:ι→PhysSpace)(i:ι):
    ∃ B:ℝ,0≤B ∧ ∀ y:PhysSpace,‖fixedEll X c0 α i y‖≤B := by
  obtain ⟨B,L,hB,hL,hb,_⟩:=fixed_long_unit_lipschitz
  let R:=physicalRadius c0 α i X
  refine ⟨(R⁻¹)^2*B,by positivity,?_⟩
  intro y
  change ‖(R⁻¹)^2*fixedRadialLong (R⁻¹•(y-X i))‖≤_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg R⁻¹)]
  exact mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)

theorem integrable_mul_bounded {f g:PhysSpace→ℝ}(hf:Integrable f volume)(hg:AEStronglyMeasurable g volume)
    (B:ℝ)(hB:∀ y,‖g y‖≤B):
    Integrable (fun y=>f y*g y) volume := by
  apply (hf.norm.const_mul B).mono' (hf.aestronglyMeasurable.mul hg)
  apply Eventually.of_forall;intro y
  rw [Pi.mul_apply,norm_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem actual_shortS_ell_integrable (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i j:ι):
    Integrable (fun y=>shortSActual c0 α i X y*fixedEll X c0 α j y) volume := by
  obtain ⟨B,hB,hb⟩:=fixedEll_bounded c0 α X j
  exact integrable_mul_bounded (shortSActual_integrable c0 α hc0 hα X hx i)
    (fixedEll_memLp c0 α hc0 hα X hx j).aestronglyMeasurable B hb

theorem actual_shortD_ell_integrable (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i j:ι)(l:Fin 3):
    Integrable (fun y=>shortDActual c0 α i l X y*fixedEll X c0 α j y) volume :=
  (shortDActual_memLp c0 α hc0 hα X hx i l).integrable_mul (fixedEll_memLp c0 α hc0 hα X hx j)

theorem actual_shortH_ell_integrable (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i j:ι)(l:Fin 3):
    Integrable (fun y=>shortHActual c0 α i l X y*fixedEll X c0 α j y) volume :=
  (shortHActual_memLp X hx c0 α hc0 hα i l).integrable_mul (fixedEll_memLp c0 α hc0 hα X hx j)

def actualEllSum (c0 α:ℝ)(X:ι→PhysSpace)(y:PhysSpace):ℝ:=∑ j,fixedEll X c0 α j y
def actualResidSum (c0 α:ℝ)(X:ι→PhysSpace)(y:PhysSpace):ℝ:=
  ∑ i,∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*shortDActual c0 α i l X y

theorem actual_resid_sum_memLp (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X):
    MemLp (actualResidSum c0 α X) 2 volume := by
  exact memLp_finset_sum _ (fun i _=> memLp_finset_sum _ (fun l _=>
    (shortDActual_memLp c0 α hc0 hα X hx i l).const_smul (actualParticleRadiusDerivative X c0 α i i l)))

theorem actual_ell_sum_memLp (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X):
    MemLp (actualEllSum c0 α X) 2 volume :=
  memLp_finset_sum _ (fun j _=>fixedEll_memLp c0 α hc0 hα X hx j)

theorem actual_resid_sum_eq_frame (c0 α:ℝ)(X:ι→PhysSpace):
    actualResidSum c0 α X=fun y=>∑ i,shortRFrame X c0 α (fixedSelfRadiusDerivative X c0 α) fixedRadialD i y := by
  rfl

end NeutralFrohlichFock
