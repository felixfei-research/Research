import MuellerActualMomentControl

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal
namespace MuellerMartingale
noncomputable section
open MuellerPair
variable {Ω : Type*} [MeasurableSpace Ω]
variable {d : ℕ}

/-- Readout of the original scalar test martingales and independent classical
Doob/product-Itô/BDG calculus. No expected two-point evolution or its
integrability is a field. -/
structure ActualMartingaleReadouts (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (u : ℝ → Ω → Measure (Euc d)) (u₀ : Measure (Euc d)) (p κ : ℝ) where
  test : ∀ f : Euc d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ScalarTest μ T
  initial : ∀ f hf hc, (test f hf hc).m₀ = ∫ x,f x ∂u₀
  obs : ∀ f hf hc s w, (test f hf hc).obs w s = ∫ x,f x ∂u s w
  drift : ∀ f hf hc s w, (test f hf hc).drift w s = ∫ x,laplacian f x ∂u s w
  product : ∀ f g hf hg hfc hgc, ProductItoData μ T (test f hf hfc) (test g hg hgc)
  cross : ∀ f g hf hg hfc hgc s w, (product f g hf hg hfc hgc).cross w s =
    ∫ z,tensorTest f g z ∂((u s w).prod (u s w)).withDensity (physicalSingular p κ)
  selfBracket : ∀ f hf hfc, (∀ x,0≤f x) → ∀ᵐ w ∂μ,
    ENNReal.ofReal ((test f hf hfc).bracket w T) =
      ∫⁻ s, ∫⁻ z, physicalSingular p κ z * (ENNReal.ofReal (f z.1)*ENNReal.ofReal (f z.2))
        ∂(u s w).prod (u s w) ∂timeMeasure T

def ActualMartingaleReadouts.cutoffs {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ}
    {u : ℝ → Ω → Measure (Euc d)} {u₀ : Measure (Euc d)} {p κ : ℝ}
    (D : ActualMartingaleReadouts μ T u u₀ p κ) : ActualCutoffTests μ T u p κ where
  chooseTest f hf hc _ := D.test f hf hc
  obs f hf hc _ s w := D.obs f hf hc s w
  selfBracket f hf hc h0 := D.selfBracket f hf hc h0

theorem normalizedPairLaw_deterministic_initial (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → Measure (Euc d)) (u₀ : Measure (Euc d)) (h : ∀ᵐ w ∂μ,u w=u₀) :
    normalizedPairLaw μ u = (u₀.prod u₀).map (physicalToNormal d) := by
  have he : (fun w => (u w).prod (u w)) =ᵐ[μ] (fun _ => u₀.prod u₀) :=
    h.mono fun _ hx => congrArg (fun v : Measure (Euc d) => v.prod v) hx
  unfold normalizedPairLaw physicalPairLaw
  rw [Measure.bind_congr_right he,Measure.bind_const]
  simp

theorem normalized_martingale_tensor_evolution
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0≤T)
    (u : ℝ → Ω → Measure (Euc d)) [∀ s w,IsLocallyFiniteMeasure (u s w)]
    (u₀ : Measure (Euc d)) [SFinite u₀] (h₀ : ∀ᵐ w ∂μ,u 0 w=u₀)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (p κ : ℝ) (D : ActualMartingaleReadouts μ T u u₀ p κ)
    (f g : Euc d → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let L := fun s => normalizedPairLaw μ (u s)
    let S := fun s => (L s).withDensity (actualPairSingular p κ)
    (∫ z,physicallyNormalizedTensor f g z ∂L t) =
      (∫ z,physicallyNormalizedTensor f g z ∂L 0) +
      ∫ s, (1/2)*(∫ z,laplacian (physicallyNormalizedTensor f g) z ∂L s) +
        (∫ z,physicallyNormalizedTensor f g z ∂S s) ∂timeMeasure t := by
  let A := D.test f hf hfc
  let B := D.test g hg hgc
  let P := D.product f g hf hg hfc hgc
  have hI := stochastic_tensor_integrability_from_cutoff μ T hT u hu p κ D.cutoffs f g hf hg hfc hgc t ht
  have hCross : Integrable (Function.uncurry P.cross) (μ.prod (timeMeasure t)) := by
    convert hI.1 using 1
    funext z
    exact D.cross f g hf hg hfc hgc z.2 z.1
  have h := normalized_tensor_equation_from_stochastic_data μ T hT u u₀
    (fun _ => hu.comp (measurable_id.prodMk measurable_const)) f g hf hg
    (continuous_laplacian_C2 hf).measurable (continuous_laplacian_C2 hg).measurable
    p κ A B P (D.initial f hf hfc) (D.initial g hg hgc)
    (D.obs f hf hfc) (D.obs g hg hgc) (D.drift f hf hfc) (D.drift g hg hgc)
    (D.cross f g hf hg hfc hgc) t ht hCross hI.2.1 hI.2.2
  simpa only [normalizedPairLaw_deterministic_initial μ (u 0) u₀ h₀] using h

theorem normalized_tensor_has_compact_support (f g : Euc d → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (physicallyNormalizedTensor f g) := by
  let K : Set (Euc d × Euc d) := tsupport f ×ˢ tsupport g
  have hK : IsCompact K := hf.prod hg
  have hCont : Continuous (physicalToNormal d) := by
    change Continuous (fun z : Euc d × Euc d => physicalPairIsometry d (WithLp.toLp 2 z))
    exact (physicalPairIsometry d).continuous.comp (WithLp.prod_continuous_toLp 2 (Euc d) (Euc d))
  have hInc : Function.support (physicallyNormalizedTensor f g) ⊆ physicalToNormal d '' K := by
    intro z hz
    refine ⟨(physicalToNormal d).symm z,?_,(physicalToNormal d).apply_symm_apply _⟩
    have hj : (physicalToNormal d).symm z ∈ Function.support (tensorTest f g) := hz
    exact tensor_support_rectangle (subset_tsupport f) (subset_tsupport g) hj
  exact (hK.image hCont).of_isClosed_subset isClosed_closure
    (closure_minimal hInc (hK.image hCont).isClosed)

theorem normalized_martingale_tensor_bind_equation
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0≤T)
    (u : ℝ → Ω → Measure (Euc d)) [∀ s w,IsLocallyFiniteMeasure (u s w)]
    (u₀ : Measure (Euc d)) [SFinite u₀] (h₀ : ∀ᵐ w ∂μ,u 0 w=u₀)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (p κ : ℝ) (D : ActualMartingaleReadouts μ T u u₀ p κ)
    (f g : Euc d → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let L := fun s => normalizedPairLaw μ (u s)
    let S := fun s => (L s).withDensity (actualPairSingular p κ)
    finiteMeasureEquation (L 0) (L t) ((timeMeasure t).bind L)
      ((timeMeasure t).bind S) (physicallyNormalizedTensor f g) := by
  let L := fun s => normalizedPairLaw μ (u s)
  let S := fun s => (L s).withDensity (actualPairSingular p κ)
  let F := physicallyNormalizedTensor f g
  let K := tsupport F
  have hK : IsCompact K := normalized_tensor_has_compact_support f g hfc hgc
  have hF : ContDiff ℝ 2 F := normalized_tensor_smooth f g hf hg
  have hL : Measurable L := normalized_pair_law_measurable μ u hu
  have hS : Measurable S := normalized_source_law_measurable μ u hu p κ
  have hMass := actual_normalized_compact_masses μ T hT u hu p κ D.cutoffs K hK
  have hK' := hK.isClosed.measurableSet
  have hKφ : Function.support F ⊆ K := subset_tsupport F
  have hKΔ : Function.support (laplacian F) ⊆ K := laplacian_support_subset_tsupport F
  have hCΔ := continuous_laplacian_C2 hF
  obtain ⟨b,hb⟩ := continuous_support_norm_bound hF.continuous hK hKφ
  obtain ⟨c,hc⟩ := continuous_support_norm_bound hCΔ hK hKΔ
  have hki := compact_kernel_support_integrals (timeMeasure t) L hL K hK'
    ((time_mix_mass_mono L hL hK' ht.2).trans_lt hMass.2.1)
    _ hCΔ.measurable hKΔ c hc
  have hpo := compact_kernel_support_integrals (timeMeasure t) S hS K hK'
    ((time_mix_mass_mono S hS hK' ht.2).trans_lt hMass.2.2)
    _ hF.continuous.measurable hKφ b hb
  change finiteMeasureEquation (L 0) (L t) ((timeMeasure t).bind L) ((timeMeasure t).bind S) F
  unfold finiteMeasureEquation
  rw [hki.2.2.2,hpo.2.2.2,add_assoc]
  rw [← integral_const_mul,← integral_add (hki.2.2.1.const_mul (1/2)) hpo.2.2.1]
  exact normalized_martingale_tensor_evolution μ T hT u u₀ h₀ hu p κ D f g hf hg hfc hgc t ht

def clampTime (T s : ℝ) := min T (max 0 s)

theorem clampTime_measurable (T : ℝ) : Measurable (clampTime T) :=
  measurable_const.min (measurable_const.max measurable_id)

theorem clampTime_mem {T : ℝ} (hT : 0≤T) (s : ℝ) : clampTime T s ∈ Icc 0 T :=
  ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩

theorem clampTime_eq {T s : ℝ} (hs : s∈Icc 0 T) : clampTime T s = s := by
  unfold clampTime
  rw [max_eq_right hs.1,min_eq_right hs.2]

theorem clampTime_eq_ae {t T : ℝ} (ht : t≤T) :
    clampTime T =ᵐ[timeMeasure t] (id : ℝ → ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with s hs
  exact clampTime_eq ⟨hs.1.le,hs.2.trans ht⟩

/-- All compactly supported C² tests of (11), after the deterministic tensor
density input. The law is the original expected product measure in its
orthogonal coordinates throughout the time window, not an abstract witness. -/
def weak_pair_from_actual_martingale
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0≤T)
    (u : ℝ → Ω → Measure (Euc d)) [∀ s w,IsLocallyFiniteMeasure (u s w)]
    (u₀ : Measure (Euc d)) [SFinite u₀] (h₀ : ∀ᵐ w ∂μ,u 0 w=u₀)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (p κ : ℝ) (D : ActualMartingaleReadouts μ T u u₀ p κ) (hDense : TensorDensityForPair d) :
    WeakPositivePair T (actualPairSingular (d:=d) p κ) := by
  let L := fun s => normalizedPairLaw μ (u s)
  let S := fun s => (L s).withDensity (actualPairSingular p κ)
  let L' := L ∘ clampTime T
  let S' := S ∘ clampTime T
  have hL : Measurable L := normalized_pair_law_measurable μ u hu
  have hS : Measurable S := normalized_source_law_measurable μ u hu p κ
  have hL' : Measurable L' := hL.comp (clampTime_measurable T)
  have hS' : Measurable S' := hS.comp (clampTime_measurable T)
  have hMass (K) (hK : IsCompact K) := actual_normalized_compact_masses μ T hT u hu p κ D.cutoffs K hK
  have hb {t : ℝ} (ht : t≤T) : (timeMeasure t).bind L' = (timeMeasure t).bind L := by
    apply Measure.bind_congr_right
    filter_upwards [clampTime_eq_ae ht] with s hs
    exact congrArg L hs
  have hbs {t : ℝ} (ht : t≤T) : (timeMeasure t).bind S' = (timeMeasure t).bind S := by
    apply Measure.bind_congr_right
    filter_upwards [clampTime_eq_ae ht] with s hs
    exact congrArg S hs
  have hC (s) (hs : s∈Icc 0 T) : L' s = L s := congrArg L (clampTime_eq hs)
  refine assemble_actual_weak_pair L' (actualPairSingular p κ) hT hL' hS' ?_ ?_ ?_ hDense ?_
  · intro K hK
    rw [hb le_rfl]
    exact (hMass K hK).2.1
  · intro K hK
    change ((timeMeasure T).bind S') K < ⊤
    rw [hbs le_rfl]
    exact (hMass K hK).2.2
  · intro s K hK
    exact (hMass K hK).1 _ (clampTime_mem hT s)
  · intro f g hf hg hfc hgc t ht
    change finiteMeasureEquation (L' 0) (L' t) ((timeMeasure t).bind L') ((timeMeasure t).bind S') _
    rw [hC 0 ⟨le_rfl,hT⟩,hC t ht,hb ht.2,hbs ht.2]
    exact normalized_martingale_tensor_bind_equation μ T hT u u₀ h₀ hu p κ D f g hf hg hfc hgc t ht

theorem weak_pair_from_actual_martingale_law
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0≤T)
    (u : ℝ → Ω → Measure (Euc d)) [∀ s w,IsLocallyFiniteMeasure (u s w)]
    (u₀ : Measure (Euc d)) [SFinite u₀] (h₀ : ∀ᵐ w ∂μ,u 0 w=u₀)
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (p κ : ℝ) (D : ActualMartingaleReadouts μ T u u₀ p κ) (hDense : TensorDensityForPair d)
    (t : ℝ) (ht : t∈Icc 0 T) :
    (weak_pair_from_actual_martingale μ T hT u u₀ h₀ hu p κ D hDense).law t =
      normalizedPairLaw μ (u t) :=
  congrArg (fun s => normalizedPairLaw μ (u s)) (clampTime_eq ht)

#print axioms weak_pair_from_actual_martingale
#print axioms weak_pair_from_actual_martingale_law
#print axioms normalized_martingale_tensor_bind_equation
#print axioms normalized_martingale_tensor_evolution
end
end MuellerMartingale
