import FBMBridgeResample

/-!
Independence of an arbitrary orthonormal family in the actual isonormal
white realization, derived by finite reference products and projective
linear laws. The verified theorem applies to the exact ±-diagonal fast
endpoint families; no infinite product law is assumed.
-/

noncomputable section
set_option maxHeartbeats 700000
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

private def standardPi (J : Type*) [Fintype J] : Measure (J → ℝ) :=
  Measure.pi (fun _ ↦ gaussianReal 0 1)

private instance standardPi_probability (J : Type*) [Fintype J] :
    IsProbabilityMeasure (standardPi J) := by
  unfold standardPi
  infer_instance

private theorem standardPi_eval_law (J : Type*) [Fintype J] (i : J) :
    (standardPi J).map (fun x ↦ x i) = gaussianReal 0 1 := by
  classical
  change (Measure.pi (fun _ : J ↦ gaussianReal 0 1)).map (Function.eval i) = _
  rw [Measure.pi_map_eval]
  simp

private def finiteUnitSeed (J : Type*) [Fintype J] : NormalSeed (I := J) (standardPi J) where
  Z := fun i x ↦ x i
  measurable_Z := measurable_pi_apply
  indep_Z := by
    classical
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i).aemeasurable)).2
    simp_rw [standardPi_eval_law J]
    change (standardPi J).map id = standardPi J
    exact Measure.map_id
  law_Z := standardPi_eval_law J

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

private theorem ae_whiteSample_sum {J : Type*} (v : J → WhiteChannels)
    (c : J → ℝ) (s : Finset J) :
    (latentWhiteRealization μ G b (∑ i ∈ s, c i • v i) : Ω → ℝ) =ᵐ[μ]
      (fun ω ↦ ∑ i ∈ s, c i * isonormalSample μ G b (v i) ω) := by
  classical
  let A := latentWhiteRealization μ G b
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using Lp.coeFn_zero ℝ 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,map_add,map_smul]
    filter_upwards [Lp.coeFn_add (c i • A (v i)) (A (∑ j ∈ s,c j • v j)),
      Lp.coeFn_smul (c i) (A (v i)), (ae_isonormalSample μ G b (v i)).symm, ih]
      with ω ha hs hv hprev
    simp only [Pi.add_apply] at ha
    simp only [Pi.smul_apply,smul_eq_mul] at hs
    rw [ha,hs,hv,hprev]

private theorem isonormal_orthonormal_lin_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    {J : Type*} [Fintype J] {v : J → WhiteChannels} (ho : Orthonormal ℝ v) (c : J → ℝ) :
    μ.map (fun ω ↦ ∑ i, c i * isonormalSample μ G b (v i) ω) =
      (standardPi J).map (fun x ↦ ∑ i, c i*x i) := by
  classical
  have hZ := (finiteUnitSeed J).finite_Z_law c Finset.univ
  change (standardPi J).map (fun x ↦ ∑ i, c i * x i) =
    gaussianReal 0 (∑ i, NormalSeed.sqNN (c i)) at hZ
  rw [← Measure.map_congr (ae_whiteSample_sum μ G b v c Finset.univ),
    latentWhite_law μ G b, hZ]
  have he : ‖∑ i : J, c i • v i‖^2 = ∑ i : J, (c i)^2 := by
    rw [← real_inner_self_eq_norm_sq,ho.inner_sum c c Finset.univ]
    simp [pow_two]
  congr 1
  apply Subtype.ext
  simpa [NormalSeed.sqNN] using he

theorem isonormal_orthonormal_finite_product [IsCountablyGenerated (atTop : Filter (Finset I))]
    {J : Type*} [Fintype J] {v : J → WhiteChannels} (ho : Orthonormal ℝ v) :
    μ.map (fun ω i ↦ isonormalSample μ G b (v i) ω) = standardPi J :=
  (finite_vector_law_from_linear μ (standardPi J)
    (fun i ↦ isonormalSample μ G b (v i)) (fun i x ↦ x i)
    (fun i ↦ measurable_isonormalSample μ G b (v i)) measurable_pi_apply
    (isonormal_orthonormal_lin_law μ G b ho)).trans Measure.map_id

theorem isonormal_orthonormal_iIndep [IsCountablyGenerated (atTop : Filter (Finset I))]
    {J : Type*} {v : J → WhiteChannels} (ho : Orthonormal ℝ v) :
    iIndepFun (fun i ↦ isonormalSample μ G b (v i)) μ := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s A hA
  let f (ω : Ω) (j : s) := isonormalSample μ G b (v j) ω
  have hf : Measurable f := measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _
  have hpr : μ.map f = standardPi s :=
    isonormal_orthonormal_finite_product μ G b (ho.comp Subtype.val Subtype.coe_injective)
  have hset : (⋂ i ∈ s, isonormalSample μ G b (v i) ⁻¹' A i) =
      f ⁻¹' Set.univ.pi (fun i : s ↦ A i) := by
    ext ω
    simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,f]
    exact ⟨fun h i ↦ h i i.2, fun h i hi ↦ h ⟨i,hi⟩⟩
  rw [hset,← Measure.map_apply hf (MeasurableSet.univ_pi fun i : s ↦ hA i i.2),hpr]
  unfold standardPi
  rw [Measure.pi_pi]
  have h1 (i : J) (hi : i ∈ s) : gaussianReal 0 1 (A i) = μ (isonormalSample μ G b (v i) ⁻¹' A i) := by
    rw [← Measure.map_apply (measurable_isonormalSample μ G b (v i)) (hA i hi),
      isonormalSample_law μ G b (v i), ho.norm_eq_one i]
    norm_num
  rw [← Finset.prod_attach s (fun i ↦ μ (isonormalSample μ G b (v i) ⁻¹' A i))]
  simp only [Finset.attach_eq_univ]
  exact Finset.prod_congr rfl (fun i _ ↦ h1 i i.2)

theorem actual_whitened_state_independent [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) (t : ℝ) :
    iIndepFun (fun i ↦ isonormalSample μ G b (latentVector H t i)) μ :=
  isonormal_orthonormal_iIndep μ G b (latent_orthonormal H t)

#print axioms isonormal_orthonormal_finite_product
#print axioms isonormal_orthonormal_iIndep
#print axioms actual_whitened_state_independent

end PositiveHurstFBM
