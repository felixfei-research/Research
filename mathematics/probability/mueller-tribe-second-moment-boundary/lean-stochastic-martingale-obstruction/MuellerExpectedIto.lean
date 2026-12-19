import MuellerStochasticProduct
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def productDrift {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A B : ScalarTest μ T) (cross : Ω→ℝ→ℝ) (z : Ω×ℝ) : ℝ :=
  (1/2)*(A.drift z.1 z.2*B.obs z.1 z.2+A.obs z.1 z.2*B.drift z.1 z.2)+cross z.1 z.2

structure ProductItoData (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (A B : ScalarTest μ T) where
  cross : Ω→ℝ→ℝ
  intOne : ℝ→Ω→ℝ
  intTwo : ℝ→Ω→ℝ
  rootOne : ℝ→Ω→ℝ
  rootTwo : ℝ→Ω→ℝ
  rootOneMeas : ∀ t∈Icc 0 T, AEStronglyMeasurable (rootOne t) μ
  rootTwoMeas : ∀ t∈Icc 0 T, AEStronglyMeasurable (rootTwo t) μ
  rootOneBound : ∀ t∈Icc 0 T,
    ∀ᵐ x ∂μ, |rootOne t x|≤Real.sqrt (A.envelopeSq x)*Real.sqrt (B.bracket x t)
  rootTwoBound : ∀ t∈Icc 0 T,
    ∀ᵐ x ∂μ, |rootTwo t x|≤Real.sqrt (B.envelopeSq x)*Real.sqrt (A.bracket x t)
  bdgOne : ∀ t∈Icc 0 T, Integrable (rootOne t) μ →
    Integrable (intOne t) μ ∧ (∫ x,intOne t x ∂μ)=0
  bdgTwo : ∀ t∈Icc 0 T, Integrable (rootTwo t) μ →
    Integrable (intTwo t) μ ∧ (∫ x,intTwo t x ∂μ)=0
  itoProduct : ∀ t∈Icc 0 T, ∀ᵐ x ∂μ,
    A.obs x t*B.obs x t=A.m₀*B.m₀+
      (∫ s, productDrift A B cross (x,s) ∂timeMeasure t)+intOne t x+intTwo t x

theorem ScalarTest.envelopeSq_ae_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) (hT : 0≤T) : ∀ᵐ x ∂μ,0≤A.envelopeSq x := by
  filter_upwards [A.envelope_controls_path hT] with x hx
  exact (sq_nonneg _).trans (hx 0 ⟨le_rfl,hT⟩)

theorem square_root_envelope_control {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A : ScalarTest μ T) (hT : 0≤T) :
    AEStronglyMeasurable (fun x => Real.sqrt (A.envelopeSq x)) μ ∧
    Integrable (fun x => (Real.sqrt (A.envelopeSq x))^2) μ := by
  refine ⟨Real.continuous_sqrt.comp_aestronglyMeasurable
      A.envelopeSq_integrable.aestronglyMeasurable, A.envelopeSq_integrable.congr ?_⟩
  filter_upwards [A.envelopeSq_ae_nonneg hT] with x hx
  exact (Real.sq_sqrt hx).symm

theorem actual_expected_product_from_ito {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    (A B : ScalarTest μ T) (P : ProductItoData μ T A B)
    (hT : 0≤T) (t : ℝ) (ht : t∈Icc 0 T)
    (hCross : Integrable (Function.uncurry P.cross) (μ.prod (timeMeasure t))) :
    (∫ x,A.obs x t*B.obs x t ∂μ)=A.m₀*B.m₀+
      ∫ s,(1/2)*(∫ x,A.drift x s*B.obs x s+A.obs x s*B.drift x s ∂μ)+
        (∫ x,P.cross x s ∂μ) ∂timeMeasure t := by
  have ia := A.obs_sq_fixed hT ht
  have ib := B.obs_sq_fixed hT ht
  have iaM : AEStronglyMeasurable (fun x => A.obs x t) μ :=
    (A.obsMeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have ibM : AEStronglyMeasurable (fun x => B.obs x t) μ :=
    (B.obsMeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have iProd := integrable_product_of_square μ _ _ iaM ibM ia ib
  have hCut : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hSub : μ.prod (timeMeasure t)≤μ.prod (timeMeasure T) := by
    unfold timeMeasure
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono Subset.rfl hCut) (le_rfl)
  have iD₁ := integrable_product_of_square (μ.prod (timeMeasure t)) _ _
    A.driftMeas.aestronglyMeasurable B.obsMeas.aestronglyMeasurable
    (A.driftSquareJoint.mono_measure hSub) (B.obs_sq_joint hT ht)
  have iD₂ := integrable_product_of_square (μ.prod (timeMeasure t)) _ _
    A.obsMeas.aestronglyMeasurable B.driftMeas.aestronglyMeasurable
    (A.obs_sq_joint hT ht) (B.driftSquareJoint.mono_measure hSub)
  have iDrift : Integrable (productDrift A B P.cross) (μ.prod (timeMeasure t)) :=
    (((iD₁.add iD₂).const_mul (1/2)).add hCross)
  letI : IsFiniteMeasure (timeMeasure t) := by unfold timeMeasure; infer_instance
  have iE := iDrift.integral_prod_left
  have hA := square_root_envelope_control A hT
  have hB := square_root_envelope_control B hT
  have iJ₁ := P.bdgOne t ht (integrable_BDG_majorant μ _ _ _ hA.1 hA.2
    (B.bracketIntegrable t ht) (B.bracketNonneg t ht) (P.rootOneMeas t ht)
    ((P.rootOneBound t ht).mono fun x h => by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using h))
  have iJ₂ := P.bdgTwo t ht (integrable_BDG_majorant μ _ _ _ hB.1 hB.2
    (A.bracketIntegrable t ht) (A.bracketNonneg t ht) (P.rootTwoMeas t ht)
    ((P.rootTwoBound t ht).mono fun x h => by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using h))
  have he := integral_congr_ae (P.itoProduct t ht)
  let e : Ω → ℝ := fun x => ∫ s, productDrift A B P.cross (x,s) ∂timeMeasure t
  let c : Ω → ℝ := fun _ => A.m₀*B.m₀
  have ic : Integrable c μ := integrable_const _
  have ie : Integrable e μ := iE
  change _ = integral μ (((c+e)+P.intOne t)+P.intTwo t) at he
  have h₁ : integral μ (c+e+P.intOne t+P.intTwo t) =
      integral μ (c+e+P.intOne t) + integral μ (P.intTwo t) :=
    integral_add ((ic.add ie).add iJ₁.1) iJ₂.1
  have h₂ : integral μ (c+e+P.intOne t) =
      integral μ (c+e) + integral μ (P.intOne t) :=
    integral_add (ic.add ie) iJ₁.1
  have h₃ : integral μ (c+e) = integral μ c + integral μ e := integral_add ic ie
  rw [h₁,h₂,h₃,iJ₁.2,iJ₂.2,add_zero,add_zero] at he
  simp only [c,e,integral_const,measureReal_univ_eq_one,one_smul] at he
  rw [he,←integral_prod (productDrift A B P.cross) iDrift,
    integral_prod_symm (productDrift A B P.cross) iDrift]
  congr 1
  apply integral_congr_ae
  filter_upwards [iD₁.prod_left_ae,iD₂.prod_left_ae,hCross.prod_left_ae] with s hd₁ hd₂ hcr
  unfold productDrift
  change (∫ x, (1/2)*(A.drift x s*B.obs x s+A.obs x s*B.drift x s)+P.cross x s ∂μ)=_
  have h := integral_add ((hd₁.add hd₂).const_mul (1/2)) hcr
  simp only [Pi.add_apply, Function.uncurry_apply_pair] at h
  exact h.trans (congrArg (fun u : ℝ => u + (∫ x, P.cross x s ∂μ)) (integral_const_mul _ _))

#print axioms actual_expected_product_from_ito
end
end MuellerMartingale
