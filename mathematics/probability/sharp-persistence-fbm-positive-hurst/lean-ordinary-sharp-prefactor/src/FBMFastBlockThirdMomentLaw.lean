import FBMFastBlockClosure

/-!
The positive likelihood limit for the actual two-list fast endpoint law
has its third moment, not merely its second. This supplies the precise
extra integrability for adjoining both actual slow regression factors.
-/

noncomputable section
set_option maxHeartbeats 700000
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem fastLikelihoodLimit_memLp_three (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) {P : Lp ℝ 2 μ}
    (hP : Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P))
    (hPos : ∀ᵐ ω ∂μ, 0 < P ω) :
    MemLp (P : Ω → ℝ) 3 μ := by
  obtain ⟨n,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae'
  obtain ⟨c,hc,hMoment⟩ := fastPrefixModeMoment_tendsto μ G b H hs hN
    (by norm_num : (-2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)
  let R (j : ℕ) (ω : Ω) : ℝ := fastLikelihoodPrefix μ G b H s (n j) ω
  let S (j : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (R j ω ^ 3)
  have hR (j : ℕ) : Measurable (R j) := measurable_fastLikelihoodPrefix μ G b H s (n j)
  have hS (j : ℕ) : Measurable (S j) := ((hR j).pow_const 3).ennreal_ofReal
  have hRPos (j : ℕ) (ω : Ω) : 0 < R j ω := fastLikelihoodPrefix_pos μ G b H hs (n j) ω
  have hAE (j : ℕ) : fastLikelihoodPrefixLp μ G b H hs hN (n j) =ᵐ[μ] R j :=
    (fastLikelihood_memLp μ G b H hs hN (n j)).coeFn_toLp
  have hST :
      (fun ω ↦ Filter.liminf (fun j ↦ S j ω) atTop) =ᵐ[μ]
        (fun ω ↦ ENNReal.ofReal ((P ω)^3)) := by
    filter_upwards [ha,ae_all_iff.mpr hAE] with ω ht he
    have ht' : Tendsto (fun j ↦ R j ω) atTop (𝓝 (P ω)) :=
      (tendsto_congr' (Eventually.of_forall he)).1 ht
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht'.pow 3)).liminf_eq
  have hInt (j : ℕ) :
      (∫ ω, (R j ω)^3 ∂μ) = fastPrefixModeMoment H s 3 (n j) := by
    calc
      _ = ∫ ω, (fastLikelihoodPrefix μ G b H s (n j) ω)^(3 : ℝ) ∂μ := by
        apply integral_congr_ae
        refine ae_of_all _ fun ω ↦ ?_
        simpa only [Nat.cast_ofNat] using (Real.rpow_natCast (R j ω) 3).symm
      _ = _ := integral_fastPrefix_eq_modeMoment μ G b H hs (n j) 3
  have hIntegrable (j : ℕ) : Integrable (fun ω ↦ (R j ω)^3) μ := by
    by_contra h
    have hEq := hInt j
    rw [integral_undef h] at hEq
    exact (fastPrefixModeMoment_pos H hs hN (p := 3) (by norm_num) (by norm_num) (n j)).ne' hEq.symm
  have hRead (j : ℕ) : (∫⁻ ω, S j ω ∂μ) = ENNReal.ofReal (fastPrefixModeMoment H s 3 (n j)) := by
    rw [← hInt j]
    exact (ofReal_integral_eq_lintegral_ofReal (hIntegrable j)
      (ae_of_all _ (fun ω ↦ pow_nonneg (hRPos j ω).le _))).symm
  have hLT : (∫⁻ ω, ENNReal.ofReal ((P ω)^3) ∂μ) < ∞ := by
    rw [← lintegral_congr_ae hST]
    apply lt_of_le_of_lt (lintegral_liminf_le hS)
    have hb : ∀ᶠ j in atTop, fastPrefixModeMoment H s 3 (n j) < c+1 :=
      (hMoment.comp hn).eventually (gt_mem_nhds (by linarith))
    have hb' : ∀ᶠ j in atTop, (∫⁻ ω, S j ω ∂μ) ≤ ENNReal.ofReal (c+1) :=
      hb.mono (fun j hj ↦ (hRead j).trans_le (ENNReal.ofReal_le_ofReal hj.le))
    exact (liminf_le_of_frequently_le' hb'.frequently).trans_lt ENNReal.ofReal_lt_top
  have hNormE : (fun ω ↦ ‖P ω‖ₑ ^ (3 : ℝ)) =ᵐ[μ]
      (fun ω ↦ ENNReal.ofReal ((P ω)^3)) := by
    filter_upwards [hPos] with ω hp
    rw [← ofReal_norm_eq_enorm,Real.norm_of_nonneg hp.le]
    calc
      ENNReal.ofReal (P ω) ^ (3 : ℝ) = ENNReal.ofReal (P ω) ^ (3 : ℕ) := by
        simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast (ENNReal.ofReal (P ω)) 3
      _ = _ := (ENNReal.ofReal_pow hp.le 3).symm
  refine ⟨Lp.aestronglyMeasurable P,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  have h3 : ((3 : ℝ≥0∞).toReal) = (3 : ℝ) := by norm_num
  rw [h3,lintegral_congr_ae hNormE]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hLT.ne

theorem actual_fastPositiveLimit_L3 (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ P : Lp ℝ 2 μ, Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P) ∧
      (∀ᵐ ω ∂μ, 0 < P ω) ∧ MemLp (P : Ω → ℝ) 3 μ := by
  obtain ⟨P,hP,hpos⟩ := actual_fastLikelihood_positive_L2 μ G b H hs hN
  exact ⟨P,hP,hpos,fastLikelihoodLimit_memLp_three μ G b H hs hN hP hpos⟩

private theorem fastGaussianDiagonal_exactVariance_L3 (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (k : FastDiagonalIndex) :
    μ.map (fastGaussianDiagonal μ G b H s k) =
      gaussianReal 0 ⟨fastDiagVariance H s k,(fastDiagVariance_pos H hs k).le⟩ := by
  rw [fastGaussianDiagonal,isonormalSample_law]
  exact congrArg (gaussianReal 0) (Subtype.ext (fastDiagVector_norm_sq H hs.le k))

private theorem actual_fastL3_on_coords (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ w : FastCoordinateSpace → ℝ, Measurable w ∧
      ∃ P : Lp ℝ 2 μ,
        Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P) ∧
        (∀ᵐ ω ∂μ, 0 < P ω) ∧
        w ∘ fastEndpointReferenceMap μ G b H s =ᵐ[μ] P := by
  obtain ⟨P,hP,hpos⟩ := actual_fastLikelihood_positive_L2 μ G b H hs hN
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae'
  let w (x : FastCoordinateSpace) := Filter.limsup (fun j ↦ fastCoordinatePrefix H s (n j) x) atTop
  refine ⟨w,Measurable.limsup (fun j ↦ measurable_fastCoordinatePrefix H s (n j)),P,hP,hpos,?_⟩
  have hAE (j : ℕ) :
      fastLikelihoodPrefixLp μ G b H hs hN (n j) =ᵐ[μ] fastLikelihoodPrefix μ G b H s (n j) :=
    (fastLikelihood_memLp μ G b H hs hN (n j)).coeFn_toLp
  filter_upwards [hn,ae_all_iff.mpr hAE] with ω ht he
  have hT : Tendsto (fun j ↦ fastCoordinatePrefix H s (n j) (fastEndpointReferenceMap μ G b H s ω))
      atTop (𝓝 (P ω)) :=
    (tendsto_congr' (Eventually.of_forall he)).1 ht
  exact hT.limsup_eq

private theorem fastL3Prefix_setIntegral_tendsto (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) {P : Lp ℝ 2 μ}
    (hP : Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P))
    {C : Set Ω} (hC : MeasurableSet C) :
    Tendsto (fun N ↦ ∫ ω in C, fastLikelihoodPrefix μ G b H s N ω ∂μ) atTop
      (𝓝 (∫ ω in C, P ω ∂μ)) := by
  let g : Lp ℝ 2 μ := indicatorConstLp 2 hC (measure_ne_top μ C) 1
  have hg : (g : Ω → ℝ) =ᵐ[μ] C.indicator (fun _ ↦ 1) :=
    indicatorConstLp_coeFn
  have hread (Z : Lp ℝ 2 μ) : ⟪g,Z⟫_ℝ = ∫ ω in C, Z ω ∂μ := by
    rw [realL2_inner_integral, ← integral_indicator hC]
    apply integral_congr_ae
    filter_upwards [hg] with ω he
    rw [he]
    by_cases hω : ω ∈ C <;> simp [hω]
  have ht := (innerSL ℝ g).continuous.continuousAt.tendsto.comp hP
  have hEq (N : ℕ) : ⟪g,fastLikelihoodPrefixLp μ G b H hs hN N⟫_ℝ =
      ∫ ω in C, fastLikelihoodPrefix μ G b H s N ω ∂μ := by
    rw [hread]
    exact integral_congr_ae (ae_restrict_of_ae (fastLikelihood_memLp μ G b H hs hN N).coeFn_toLp)
  change Tendsto (fun N ↦ ⟪g,fastLikelihoodPrefixLp μ G b H hs hN N⟫_ℝ) atTop (𝓝 ⟪g,P⟫_ℝ) at ht
  rw [hread P] at ht
  exact (tendsto_congr' (Eventually.of_forall hEq)).1 ht

private theorem actual_fastL3Cylinder_limit_readback (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) {P : Lp ℝ 2 μ}
    (hP : Tendsto (fastLikelihoodPrefixLp μ G b H hs hN) atTop (𝓝 P))
    (T : Finset FastDiagonalIndex) {A : FastDiagonalIndex → Set ℝ}
    (hA : ∀ k ∈ T, MeasurableSet (A k)) :
    (∫ ω in fastReferenceCylinder μ G b H s T A, P ω ∂μ) =
      (μ (fastActualCylinder μ G b H s T A)).toReal := by
  let N₀ := T.sup (fun k ↦ k.2.2) + 1
  have hT : T ⊆ fastPrefix N₀ := by
    intro k hk
    simp only [fastPrefix,Finset.mem_product,Finset.mem_univ,Finset.mem_range,true_and]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k ↦ k.2.2) hk)
  have hEq : ∀ᶠ N : ℕ in atTop,
      (∫ ω in fastReferenceCylinder μ G b H s T A, fastLikelihoodPrefix μ G b H s N ω ∂μ) =
      (μ (fastActualCylinder μ G b H s T A)).toReal :=
    (eventually_ge_atTop N₀).mono fun N hN' ↦
      fast_prefix_cylinder_readback μ G b H hs (hT.trans (fastPrefix_mono hN')) hA
  exact tendsto_nhds_unique
    (fastL3Prefix_setIntegral_tendsto μ G b H hs hN hP (measurableSet_fastReferenceCylinder μ G b H s T hA))
    ((tendsto_congr' hEq).2 tendsto_const_nhds)

theorem fastEndpointBlock_positive_L3_density (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ w : FastCoordinateSpace → ℝ, Measurable w ∧
      MemLp w 3 (fastEndpointReferenceLaw μ G b H s) ∧
      (∀ᵐ x ∂fastEndpointReferenceLaw μ G b H s, 0 < w x) ∧
      fastEndpointActualLaw μ G b H s =
        (fastEndpointReferenceLaw μ G b H s).withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  obtain ⟨w,hw,P,hP,hpos,hPull⟩ := actual_fastL3_on_coords μ G b H hs hN
  let F := fastEndpointReferenceMap μ G b H s
  let G' := fastEndpointActualMap μ G b H s
  let m := fastEndpointReferenceLaw μ G b H s
  let n := fastEndpointActualLaw μ G b H s
  let d := m.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hF : Measurable F := measurable_fastEndpointReferenceMap μ G b H s
  have hG : Measurable G' := measurable_fastEndpointActualMap μ G b H s
  have hmLp : MemLp w 3 m := by
    change MemLp w 3 (μ.map F)
    exact (memLp_map_measure_iff hw.aestronglyMeasurable hF.aemeasurable).2
      ((memLp_congr_ae hPull).2 (fastLikelihoodLimit_memLp_three μ G b H hs hN hP hpos))
  have hmPos : ∀ᵐ x ∂m, 0 < w x := by
    change ∀ᵐ x ∂μ.map F, 0 < w x
    refine (ae_map_iff hF.aemeasurable (measurableSet_lt measurable_const hw)).2 ?_
    filter_upwards [hPull,hpos] with ω he hp
    change w (F ω) = P ω at he
    rw [he]
    exact hp
  refine ⟨w,hw,hmLp,hmPos,?_⟩
  change n = d
  have hEval (C : Set FastCoordinateSpace) (hC : MeasurableSet C) :
      d C = ENNReal.ofReal (∫ ω in F ⁻¹' C, P ω ∂μ) := by
    rw [show d C = (μ.map F).withDensity (fun x ↦ ENNReal.ofReal (w x)) C from rfl,
      withDensity_apply _ hC,Measure.restrict_map hF hC,
      lintegral_map hw.ennreal_ofReal hF]
    have he : (fun ω ↦ ENNReal.ofReal (w (F ω))) =ᵐ[μ.restrict (F ⁻¹' C)]
        (fun ω ↦ ENNReal.ofReal (P ω)) :=
      ae_restrict_of_ae (hPull.fun_comp ENNReal.ofReal)
    rw [lintegral_congr_ae he]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp P).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).restrict
      (ae_restrict_of_ae (hpos.mono fun _ h ↦ h.le))).symm
  have hCyl (T : Finset FastDiagonalIndex) (A : T → Set ℝ) (hA : ∀ j, MeasurableSet (A j)) :
      d (T.restrict ⁻¹' Set.univ.pi A) = n (T.restrict ⁻¹' Set.univ.pi A) := by
    classical
    let B (k : FastDiagonalIndex) : Set ℝ := if h : k ∈ T then A ⟨k,h⟩ else Set.univ
    have hB (k : FastDiagonalIndex) (hk : k ∈ T) : MeasurableSet (B k) := by
      simp only [B,hk,dif_pos]
      exact hA ⟨k,hk⟩
    have hRA : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hA
    have hR : Measurable (T.restrict (π := fun _ : FastDiagonalIndex ↦ ℝ)) :=
      T.measurable_restrict
    have hC : MeasurableSet ((T.restrict (π := fun _ : FastDiagonalIndex ↦ ℝ)) ⁻¹' Set.univ.pi A) :=
      hR hRA
    have hCref : F ⁻¹' (T.restrict ⁻¹' Set.univ.pi A) = fastReferenceCylinder μ G b H s T B := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,fastReferenceCylinder,
        Set.mem_iInter,F,fastEndpointReferenceMap,Finset.restrict_def,B]
      constructor <;> intro h i <;> specialize h i <;> simpa only [dif_pos i.property] using h
    have hCraw : G' ⁻¹' (T.restrict ⁻¹' Set.univ.pi A) = fastActualCylinder μ G b H s T B := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,fastActualCylinder,
        Set.mem_iInter,G',fastEndpointActualMap,Finset.restrict_def,B]
      constructor <;> intro h i <;> specialize h i <;> simpa only [dif_pos i.property] using h
    rw [hEval _ hC,hCref,actual_fastL3Cylinder_limit_readback μ G b H hs hN hP T hB,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [show n (T.restrict ⁻¹' Set.univ.pi A) = (μ.map G') (T.restrict ⁻¹' Set.univ.pi A) from rfl,
      Measure.map_apply hG hC,hCraw]
  let Pfin (T : Finset FastDiagonalIndex) : Measure (T → ℝ) :=
    Measure.pi fun k : T ↦ gaussianReal 0 ⟨fastDiagVariance H s k,(fastDiagVariance_pos H hs k).le⟩
  letI (T : Finset FastDiagonalIndex) : IsFiniteMeasure (Pfin T) := by
    dsimp [Pfin]
    infer_instance
  have hn : IsProjectiveLimit n Pfin := by
    intro T
    change (μ.map G').map T.restrict = _
    rw [Measure.map_map T.measurable_restrict hG]
    have hInd := (fastGaussianDiagonal_indep μ G b H hs).precomp
      (Subtype.coe_injective : Function.Injective (fun j : T ↦ (j : FastDiagonalIndex)))
    have hMeas (k : T) : Measurable (fastGaussianDiagonal μ G b H s k) :=
      measurable_isonormalSample μ G b _
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hMeas k).aemeasurable)).mp hInd
    have h1 (k : T) : μ.map (fastGaussianDiagonal μ G b H s k) =
        gaussianReal 0 ⟨fastDiagVariance H s k,(fastDiagVariance_pos H hs k).le⟩ :=
      fastGaussianDiagonal_exactVariance_L3 μ G b H hs k
    simp_rw [h1] at h
    exact h
  have hd : IsProjectiveLimit d Pfin := by
    intro T
    apply Eq.symm
    unfold Pfin
    refine Measure.pi_eq (fun A hA ↦ ?_)
    rw [Measure.map_apply T.measurable_restrict (MeasurableSet.univ_pi hA),hCyl T A hA,
      ← Measure.map_apply T.measurable_restrict (MeasurableSet.univ_pi hA), hn T]
    exact Measure.pi_pi _ _
  exact hn.unique hd

#print axioms fastEndpointBlock_positive_L3_density

#print axioms fastLikelihoodLimit_memLp_three
#print axioms actual_fastPositiveLimit_L3

end PositiveHurstFBM
