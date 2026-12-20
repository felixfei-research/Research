import FBMBridgeControl
import FBMRationalPath

/-!
Independent resampling of the exact endpoint-invisible Gaussian direction.
This realizes the decomposition on the bona fide product with a real
standard Gaussian, where independence is literal. Joint law (all endpoint
coordinates and all countable observed clocks) is checked via finite
linear combinations. No endpoint-conditioned bridge law is supplied.
-/

noncomputable section
set_option maxHeartbeats 750000
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def bridgeCoeff (h : WhiteChannels) : WhiteChannels →ₗ[ℝ] ℝ where
  toFun v := ⟪h,v⟫_ℝ / ‖h‖
  map_add' v w := by simp [inner_add_right, add_div]
  map_smul' c v := by simp [real_inner_smul_right, smul_eq_mul, mul_div_assoc]

def bridgeResidual (h : WhiteChannels) : WhiteChannels →ₗ[ℝ] WhiteChannels where
  toFun v := v - (bridgeCoeff h v / ‖h‖) • h
  map_add' v w := by
    simp only [map_add, add_div, add_smul]
    abel
  map_smul' c v := by
    simp [map_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

private theorem bridgeResidual_norm_sq (h v : WhiteChannels) (hh : h ≠ 0) :
    ‖bridgeResidual h v‖^2 + (bridgeCoeff h v)^2 = ‖v‖^2 := by
  let c := bridgeCoeff h v
  let p : WhiteChannels := (c/‖h‖) • h
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hproj : bridgeResidual h v = v - p := rfl
  have horth : ⟪bridgeResidual h v,p⟫_ℝ = 0 := by
    have hz : ⟪bridgeResidual h v,h⟫_ℝ = 0 := by
      rw [hproj, inner_sub_left, show p = (c/‖h‖) • h from rfl, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm h v]
      change ⟪h,v⟫_ℝ - (⟪h,v⟫_ℝ/‖h‖/‖h‖)*‖h‖^2 = 0
      field_simp [hnorm] <;> ring
    change ⟪bridgeResidual h v, (c/‖h‖) • h⟫_ℝ = 0
    rw [real_inner_smul_right, hz, mul_zero]
  have hp : ‖p‖^2 = c^2 := by
    change ‖(c/‖h‖) • h‖^2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    field_simp [hnorm]
  calc
    _ = ‖bridgeResidual h v‖^2 + ‖p‖^2 := by rw [hp]
    _ = ‖bridgeResidual h v + p‖^2 := by
      simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth).symm
    _ = _ := by rw [hproj, sub_add_cancel]

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

def isonormalSample (v : WhiteChannels) : Ω → ℝ :=
  (Lp.aestronglyMeasurable (latentWhiteRealization μ G b v)).mk
    (latentWhiteRealization μ G b v : Ω → ℝ)

theorem measurable_isonormalSample (v : WhiteChannels) :
    Measurable (isonormalSample μ G b v) :=
  (Lp.aestronglyMeasurable (latentWhiteRealization μ G b v)).measurable_mk

theorem ae_isonormalSample (v : WhiteChannels) :
    isonormalSample μ G b v =ᵐ[μ] latentWhiteRealization μ G b v :=
  (Lp.aestronglyMeasurable (latentWhiteRealization μ G b v)).ae_eq_mk.symm

theorem isonormalSample_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (v : WhiteChannels) :
    μ.map (isonormalSample μ G b v) = gaussianReal 0 ⟨‖v‖^2,sq_nonneg _⟩ :=
  (Measure.map_congr (ae_isonormalSample μ G b v)).trans (latentWhite_law μ G b v)

private theorem ae_isonormalSample_finite {J : Type*} (v : J → WhiteChannels)
    (c : J → ℝ) (s : Finset J) :
    isonormalSample μ G b (∑ i ∈ s, c i • v i) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, c i * isonormalSample μ G b (v i) ω := by
  classical
  let A := latentWhiteRealization μ G b
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ae_isonormalSample μ G b (0 : WhiteChannels)
    rw [map_zero] at h0
    simpa only [Finset.sum_empty] using h0.trans (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    let V := ∑ j ∈ s, c j • v j
    have hprev := (ae_isonormalSample μ G b V).symm.trans ih
    have hmain := ae_isonormalSample μ G b (c i • v i + V)
    have he : A (c i • v i + V) = c i • A (v i) + A V := by simp
    rw [show latentWhiteRealization μ G b (c i • v i + V) = c i • A (v i) + A V from he] at hmain
    filter_upwards [hmain, Lp.coeFn_add (c i • A (v i)) (A V),
      Lp.coeFn_smul (c i) (A (v i)), (ae_isonormalSample μ G b (v i)).symm, hprev]
      with ω hA hadd hsmul hi' hV
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
    exact hA.trans (by rw [hadd,hsmul,hi',hV])

def bridgeGaussianProduct (μ : Measure Ω) : Measure (Ω × ℝ) :=
  μ.prod (gaussianReal 0 1)

instance : IsProbabilityMeasure (bridgeGaussianProduct μ) := by
  unfold bridgeGaussianProduct
  infer_instance

def resampledBridge (h v : WhiteChannels) (ω : Ω × ℝ) : ℝ :=
  isonormalSample μ G b (bridgeResidual h v) ω.1 + bridgeCoeff h v * ω.2

theorem measurable_resampledBridge (h v : WhiteChannels) : Measurable (resampledBridge μ G b h v) :=
  ((measurable_isonormalSample μ G b _).comp measurable_fst).add (measurable_snd.const_mul _)

private theorem resampledBridge_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (h v : WhiteChannels) (hh : h ≠ 0) :
    (bridgeGaussianProduct μ).map (resampledBridge μ G b h v) =
      gaussianReal 0 ⟨‖v‖^2,sq_nonneg _⟩ := by
  let X : Ω → ℝ := isonormalSample μ G b (bridgeResidual h v)
  let Y : ℝ → ℝ := fun x ↦ bridgeCoeff h v * x
  have hXm : Measurable X := measurable_isonormalSample μ G b _
  have hYm : Measurable Y := measurable_id'.const_mul _
  have hI : IndepFun (fun ω ↦ X ω.1) (fun ω ↦ Y ω.2) (bridgeGaussianProduct μ) :=
    indepFun_prod hXm hYm
  have hX : (bridgeGaussianProduct μ).map (fun ω ↦ X ω.1) =
      gaussianReal 0 ⟨‖bridgeResidual h v‖^2,sq_nonneg _⟩ := by
    change (μ.prod (gaussianReal 0 1)).map (X ∘ Prod.fst) = _
    rw [← Measure.map_map hXm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact isonormalSample_law μ G b _
  have hY : (bridgeGaussianProduct μ).map (fun ω ↦ Y ω.2) =
      gaussianReal 0 ⟨(bridgeCoeff h v)^2,sq_nonneg _⟩ := by
    change (μ.prod (gaussianReal 0 1)).map (Y ∘ Prod.snd) = _
    rw [← Measure.map_map hYm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    simpa only [Y, mul_zero, mul_one] using
      gaussianReal_map_const_mul (μ := 0) (v := 1) (bridgeCoeff h v)
  have he : (⟨‖bridgeResidual h v‖^2,sq_nonneg _⟩ : ℝ≥0) +
      ⟨(bridgeCoeff h v)^2,sq_nonneg _⟩ = ⟨‖v‖^2,sq_nonneg _⟩ :=
    Subtype.ext (bridgeResidual_norm_sq h v hh)
  have hL := gaussianReal_add_gaussianReal_of_indepFun hI hX hY
  simpa only [resampledBridge, X, Y, Pi.add_apply, add_zero, he] using hL

private theorem ae_resampledBridge_finite (h : WhiteChannels) {J : Type*}
    (v : J → WhiteChannels) (c : J → ℝ) (s : Finset J) :
    resampledBridge μ G b h (∑ i ∈ s, c i • v i) =ᵐ[bridgeGaussianProduct μ]
      fun ω ↦ ∑ i ∈ s, c i * resampledBridge μ G b h (v i) ω := by
  have hsample := ae_isonormalSample_finite μ G b (fun i ↦ bridgeResidual h (v i)) c s
  have hF := (MeasureTheory.measurePreserving_fst (μ := μ) (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae_eq_comp hsample
  filter_upwards [hF] with ω hω
  unfold resampledBridge
  simp only [map_sum, map_smul, smul_eq_mul]
  have hw : isonormalSample μ G b (∑ i ∈ s, c i • bridgeResidual h (v i)) ω.1 =
      ∑ i ∈ s, c i * isonormalSample μ G b (bridgeResidual h (v i)) ω.1 := hω
  rw [hw, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  ring

theorem resampledBridge_joint_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (h : WhiteChannels) (hh : h ≠ 0) {J : Type*} (v : J → WhiteChannels) :
    (bridgeGaussianProduct μ).map (fun ω j ↦ resampledBridge μ G b h (v j) ω) =
      μ.map (fun ω j ↦ isonormalSample μ G b (v j) ω) := by
  classical
  apply clock_law_from_finite_restrictions (bridgeGaussianProduct μ) μ
    (fun j ↦ resampledBridge μ G b h (v j)) (fun j ↦ isonormalSample μ G b (v j))
    (fun j ↦ measurable_resampledBridge μ G b h (v j)) (fun j ↦ measurable_isonormalSample μ G b (v j))
  intro s
  apply finite_vector_law_from_linear (bridgeGaussianProduct μ) μ
    (fun j : s ↦ resampledBridge μ G b h (v j)) (fun j : s ↦ isonormalSample μ G b (v j))
    (fun j ↦ measurable_resampledBridge μ G b h (v j)) (fun j ↦ measurable_isonormalSample μ G b (v j))
  intro c
  rw [← Measure.map_congr (ae_resampledBridge_finite μ G b h (fun j : s ↦ v j) c Finset.univ),
      ← Measure.map_congr (ae_isonormalSample_finite μ G b (fun j : s ↦ v j) c Finset.univ),
      resampledBridge_law μ G b h _ hh, isonormalSample_law μ G b]

theorem resampledBridge_invisible (h v : WhiteChannels) (hv : ⟪v,h⟫_ℝ = 0) (ω : Ω × ℝ) :
    resampledBridge μ G b h v ω = isonormalSample μ G b v ω.1 := by
  have hc : bridgeCoeff h v = 0 := by
    change ⟪h,v⟫_ℝ / ‖h‖ = 0
    rw [(real_inner_comm v h).trans hv, zero_div]
  have hp : bridgeResidual h v = v := by
    change v - (bridgeCoeff h v/‖h‖) • h = v
    simp [hc]
  simp [resampledBridge,hc,hp]

def bridgeProbeFamily (H : PositiveHurst) (s : ℝ) (q : ℕ → ℝ) :
    (Bool × LatentCoordinate) ⊕ ℕ → WhiteChannels
  | .inl (e,i) => latentVector H (if e then s else 0) i
  | .inr n => aggregateX H (q n)

/-- The actual bridge perturbation admits the independent Gaussian resampling
on the original probability space times a standard normal. No finite
truncation or endpoint density is needed for equality of its joint law. -/
theorem ordinaryFBM_bridge_rank_one_resampling [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (q : ℕ → ℝ) :
    ∃ h : WhiteChannels, h ≠ 0 ∧
      ((bridgeGaussianProduct μ).map (fun ω j ↦ resampledBridge μ G b h (bridgeProbeFamily H s q j) ω) =
         μ.map (fun ω j ↦ isonormalSample μ G b (bridgeProbeFamily H s q j) ω)) ∧
      (∀ e : Bool, ∀ i ω,
        resampledBridge μ G b h (latentVector H (if e then s else 0) i) ω =
          isonormalSample μ G b (latentVector H (if e then s else 0) i) ω.1) ∧
      (∀ t ∈ Icc (0 : ℝ) s, ⟪aggregateX H t,h⟫_ℝ = -bridgeBump s t) := by
  obtain ⟨h,hh,hend,hobs,_⟩ := endpoint_invisible_bridge_direction H hs
  refine ⟨h,hh,?_,?_,hobs⟩
  · exact resampledBridge_joint_law μ G b h hh _
  · intro e i ω
    cases e
    · exact resampledBridge_invisible μ G b h _ (hend i).1 ω
    · exact resampledBridge_invisible μ G b h _ (hend i).2 ω

#print axioms resampledBridge_joint_law
#print axioms ordinaryFBM_bridge_rank_one_resampling

end PositiveHurstFBM
