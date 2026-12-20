import FBMMarkovCross
import FBMBridgeResample

/-!
The genuine chronological Gaussian independence checkpoint. Every finite
linear test of all earlier actual state coordinates and every later actual
innovation is the independent-product Gaussian test, by exact cross
orthogonality. Finite-dimensional readback then identifies the entire
countable family law, retaining all earlier latent coordinates.
-/

noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

private theorem chronological_white_finite_sum {J : Type*} (v : J → WhiteChannels)
    (c : J → ℝ) (T : Finset J) :
    (latentWhiteRealization μ G b (∑ k ∈ T, c k • v k) : Ω → ℝ) =ᵐ[μ]
      (fun ω ↦ ∑ k ∈ T, c k * isonormalSample μ G b (v k) ω) := by
  classical
  let A := latentWhiteRealization μ G b
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using Lp.coeFn_zero ℝ 2 μ
  | @insert k T hk ih =>
    simp only [Finset.sum_insert hk,map_add,map_smul]
    filter_upwards [Lp.coeFn_add (c k • A (v k)) (A (∑ j ∈ T,c j • v j)),
      Lp.coeFn_smul (c k) (A (v k)),(ae_isonormalSample μ G b (v k)).symm,ih] with ω ha hs hv hprev
    simp only [Pi.add_apply] at ha
    simp only [Pi.smul_apply,smul_eq_mul] at hs
    rw [ha,hs,hv,hprev]

private theorem chronological_zero_sample :
    isonormalSample μ G b (0 : WhiteChannels) =ᵐ[μ] (fun _ ↦ 0) := by
  have he := ae_isonormalSample μ G b (0 : WhiteChannels)
  rw [map_zero] at he
  exact he.trans (Lp.coeFn_zero _ _ _)

theorem white_orthogonal_family_product {J K : Type*} [Countable J] [Countable K]
    (X : J → WhiteChannels) (Y : K → WhiteChannels)
    (hXY : ∀ j k, ⟪X j,Y k⟫_ℝ = 0) :
    μ.map (fun ω ↦ (fun j ↦ isonormalSample μ G b (X j) ω,
        fun k ↦ isonormalSample μ G b (Y k) ω)) =
      (μ.map (fun ω j ↦ isonormalSample μ G b (X j) ω)).prod
        (μ.map (fun ω k ↦ isonormalSample μ G b (Y k) ω)) := by
  classical
  let v : J ⊕ K → WhiteChannels := Sum.elim X Y
  let v₀ : J ⊕ K → WhiteChannels := Sum.elim X (fun _ ↦ 0)
  let v₁ : J ⊕ K → WhiteChannels := Sum.elim (fun _ ↦ 0) Y
  let A := latentWhiteRealization μ G b
  let P := μ.prod μ
  let U (j : J ⊕ K) := isonormalSample μ G b (v j)
  let V : J ⊕ K → Ω × Ω → ℝ := Sum.elim
    (fun j z ↦ isonormalSample μ G b (X j) z.1)
    (fun k z ↦ isonormalSample μ G b (Y k) z.2)
  have hU (j : J ⊕ K) : Measurable (U j) := measurable_isonormalSample μ G b _
  have hV (j : J ⊕ K) : Measurable (V j) := by
    rcases j with j|k
    · exact (measurable_isonormalSample μ G b _).comp measurable_fst
    · exact (measurable_isonormalSample μ G b _).comp measurable_snd
  have hmp₀ : MeasurePreserving (Prod.fst : Ω × Ω → Ω) P μ := measurePreserving_fst
  have hmp₁ : MeasurePreserving (Prod.snd : Ω × Ω → Ω) P μ := measurePreserving_snd
  have ho (j k : J ⊕ K) : ⟪v₀ j,v₁ k⟫_ℝ = 0 := by
    rcases j with j|j <;> rcases k with k|k
    · simp [v₀,v₁]
    · exact hXY j k
    · simp [v₀,v₁]
    · simp [v₀,v₁]
  have hSplit (j : J ⊕ K) : v j = v₀ j + v₁ j := by
    cases j <;> simp [v,v₀,v₁]
  have hVS (j : J ⊕ K) : V j =ᵐ[P] (fun z ↦
      isonormalSample μ G b (v₀ j) z.1 + isonormalSample μ G b (v₁ j) z.2) := by
    rcases j with j|k
    · filter_upwards [hmp₁.quasiMeasurePreserving.ae_eq_comp (chronological_zero_sample μ G b)]
        with z he
      change isonormalSample μ G b (X j) z.1 =
        isonormalSample μ G b (X j) z.1 + isonormalSample μ G b 0 z.2
      change isonormalSample μ G b 0 z.2 = 0 at he
      rw [he,add_zero]
    · filter_upwards [hmp₀.quasiMeasurePreserving.ae_eq_comp (chronological_zero_sample μ G b)]
        with z he
      change isonormalSample μ G b (Y k) z.2 =
        isonormalSample μ G b 0 z.1 + isonormalSample μ G b (Y k) z.2
      change isonormalSample μ G b 0 z.1 = 0 at he
      rw [he,zero_add]
  have hLinear (T : Finset (J ⊕ K)) (c : T → ℝ) :
      μ.map (fun ω ↦ ∑ j : T, c j * U j ω) = P.map (fun z ↦ ∑ j : T,c j*V j z) := by
    let L := ∑ j : T, c j • v₀ j
    let R := ∑ j : T, c j • v₁ j
    let S := ∑ j : T, c j • v j
    have hSum : S = L+R := by
      unfold S L R
      simp_rw [hSplit,smul_add,← Finset.sum_add_distrib]
    have hOrth : ⟪L,R⟫_ℝ = 0 := by
      unfold L R
      simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,ho,mul_zero,
        Finset.sum_const_zero]
    have hSL : ‖S‖^2 = ‖L‖^2+‖R‖^2 := by rw [hSum,norm_add_sq_real,hOrth,mul_zero,add_zero]
    have hUlaw : μ.map (fun ω ↦ ∑ j : T, c j * U j ω) = gaussianReal 0 ⟨‖S‖^2,sq_nonneg _⟩ := by
      rw [← Measure.map_congr (chronological_white_finite_sum μ G b
        (fun j : T ↦ v j) c Finset.univ),latentWhite_law μ G b]
    let l : Ω × Ω → ℝ := fun z ↦ A L z.1
    let r : Ω × Ω → ℝ := fun z ↦ A R z.2
    have hL : P.map l = gaussianReal 0 ⟨‖L‖^2,sq_nonneg _⟩ := by
      change P.map ((A L : Ω → ℝ) ∘ Prod.fst) = _
      have hLa : AEMeasurable (A L : Ω → ℝ) (P.map Prod.fst) := by
        rw [hmp₀.map_eq]
        exact (Lp.aestronglyMeasurable (A L)).aemeasurable
      rw [← AEMeasurable.map_map_of_aemeasurable hLa hmp₀.measurable.aemeasurable,
        hmp₀.map_eq,latentWhite_law μ G b]
    have hR : P.map r = gaussianReal 0 ⟨‖R‖^2,sq_nonneg _⟩ := by
      change P.map ((A R : Ω → ℝ) ∘ Prod.snd) = _
      have hRa : AEMeasurable (A R : Ω → ℝ) (P.map Prod.snd) := by
        rw [hmp₁.map_eq]
        exact (Lp.aestronglyMeasurable (A R)).aemeasurable
      rw [← AEMeasurable.map_map_of_aemeasurable hRa hmp₁.measurable.aemeasurable,
        hmp₁.map_eq,latentWhite_law μ G b]
    have hi : IndepFun l r P :=
      indepFun_prod₀ (Lp.aestronglyMeasurable (A L)).aemeasurable
        (Lp.aestronglyMeasurable (A R)).aemeasurable
    have hP := gaussianReal_add_gaussianReal_of_indepFun hi hL hR
    have h₀ := hmp₀.quasiMeasurePreserving.ae_eq_comp
      (chronological_white_finite_sum μ G b (fun j : T ↦ v₀ j) c Finset.univ)
    have h₁ := hmp₁.quasiMeasurePreserving.ae_eq_comp
      (chronological_white_finite_sum μ G b (fun j : T ↦ v₁ j) c Finset.univ)
    have hVlaw : (fun z ↦ ∑ j : T,c j*V j z) =ᵐ[P] l + r := by
      filter_upwards [ae_all_iff.mpr hVS,h₀,h₁] with z hV₀ hl hr
      simp only [Function.comp_apply] at hl hr
      change _ = A L z.1 + A R z.2
      rw [hl,hr,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hV₀ j,mul_add]
    rw [hUlaw,Measure.map_congr hVlaw,hP,zero_add]
    exact congrArg (gaussianReal 0) (Subtype.ext hSL)
  have hJoint : μ.map (fun ω ↦ (U · ω)) = P.map (fun z ↦ (V · z)) := by
    refine clock_law_from_finite_restrictions μ P U V hU hV ?_
    intro T
    exact finite_vector_law_from_linear μ P (fun j : T ↦ U j) (fun j : T ↦ V j)
      (fun j ↦ hU j) (fun j ↦ hV j) (hLinear T)
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ K ↦ ℝ)
  have hE := congrArg (Measure.map E) hJoint
  rw [Measure.map_map E.measurable (measurable_pi_iff.mpr hU),
    Measure.map_map E.measurable (measurable_pi_iff.mpr hV)] at hE
  rw [Measure.map_prod_map μ μ
    (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _)
    (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _)]
  exact hE

/-- All true latent coordinates at any countable earlier clocks are
jointly independent of all actual post-cut innovations at countably
many future lags. Dense rational clocks and the cut itself can be chosen
without trimming the state or assuming independent slow coordinates. -/
theorem true_chronological_innovations_independent {J K : Type*} [Countable J] [Countable K]
    (H : PositiveHurst) (t : ℝ) (r : J → ℝ) (u : K → ℝ)
    (hr : ∀ j, r j ≤ t) (hu : ∀ k, 0 ≤ u k) :
    IndepFun
      (fun ω (j : J × LatentCoordinate) ↦ isonormalSample μ G b (latentVector H (r j.1) j.2) ω)
      (fun ω (k : K × LatentCoordinate) ↦ isonormalSample μ G b
        (markovCoordinateInnovation H t (u k.1) k.2) ω) μ := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _).aemeasurable
    (measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _).aemeasurable).2 ?_
  exact white_orthogonal_family_product μ G b
    (fun j : J × LatentCoordinate ↦ latentVector H (r j.1) j.2)
    (fun k : K × LatentCoordinate ↦ markovCoordinateInnovation H t (u k.1) k.2)
    (fun j k ↦ true_future_innovation_orthogonal_past H (hr j.1) (hu k.1) j.2 k.2)

#print axioms true_chronological_innovations_independent

end PositiveHurstFBM
