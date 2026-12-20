import FBMUniformStateReadback

/-!
The state readback is chosen affine under deterministic translation of
one exact coordinate. This makes the original unit-wall shift legal on
a common state kernel, including on shifted states, rather than using an
arbitrary a.e. conditional version after shifting its input.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def addLatentCoordinate (c : LatentCoordinate) (d : ℝ) (x : LatentSampleSpace) :
    LatentSampleSpace :=
  fun i ↦ if i = c then x i + d else x i

theorem measurable_addLatentCoordinate (c : LatentCoordinate) (d : ℝ) :
    Measurable (addLatentCoordinate c d) := by
  apply measurable_pi_iff.mpr
  intro i
  have hEval : Measurable (fun x : LatentSampleSpace ↦ x i) :=
    measurable_pi_apply (X := fun _ : LatentCoordinate ↦ ℝ) i
  by_cases hi : i = c
  · simpa only [addLatentCoordinate,if_pos hi] using hEval.add_const d
  · simpa only [addLatentCoordinate,if_neg hi] using hEval

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

private theorem affine_readback_finite_sum {J : Type*} (v : J → WhiteChannels)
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

private theorem affine_ae_L2_tendsto_of_sq_sum (f : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (hF : Summable (fun j ↦ ‖f j-g‖^2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω) atTop (𝓝 (g ω)) := by
  let R (j : ℕ) := f j-g
  let E (j : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((R j ω)^2)
  have hM (j : ℕ) : AEMeasurable (E j) μ :=
    ((Lp.aestronglyMeasurable (R j)).aemeasurable.pow_const 2).ennreal_ofReal
  have hI (j : ℕ) : (∫⁻ ω, E j ω ∂μ) = ENNReal.ofReal (‖R j‖^2) := by
    have hInt : Integrable (fun ω ↦ (R j ω)^2) μ :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (R j))).1 (Lp.memLp (R j))
    have hR : (∫ ω, (R j ω)^2 ∂μ) = ‖R j‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp [pow_two]
    rw [← hR]
    exact (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hEnd : (∫⁻ ω, ∑' j, E j ω ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hM]
    simp_rw [hI]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hF]
    exact ENNReal.ofReal_ne_top
  have hFin := ae_lt_top' (AEMeasurable.ennreal_tsum hM) hEnd
  have hSub (j : ℕ) : (R j : Ω → ℝ) =ᵐ[μ] fun ω ↦ f j ω-g ω := Lp.coeFn_sub _ _
  filter_upwards [hFin,ae_all_iff.mpr hSub] with ω hω he
  have hZ : Tendsto (fun j ↦ E j ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hZ' : Tendsto (fun j ↦ (R j ω)^2) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ∞ from ENNReal.zero_ne_top)).comp hZ
    have heq : ENNReal.toReal ∘ (fun j ↦ E j ω) = (fun j ↦ (R j ω)^2) := by
      funext j
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    rw [heq,ENNReal.toReal_zero] at ht
    exact ht
  have hN : Tendsto (fun j ↦ ‖R j ω‖) atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hZ'
    have heq : Real.sqrt ∘ (fun j ↦ (R j ω)^2) = (fun j ↦ ‖R j ω‖) := by
      funext j
      change Real.sqrt ((R j ω)^2) = ‖R j ω‖
      rw [Real.sqrt_sq_eq_abs,Real.norm_eq_abs]
    rw [heq,Real.sqrt_zero] at ht
    exact ht
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact (tendsto_congr' (Eventually.of_forall fun j ↦ congrArg norm (he j))).1 hN

/-- One measurable functional is valid for *every* actual choice of time
frame, not only a separately selected representative at each t. -/
theorem uniform_coordinateAffine_readback (q : LatentCoeff) (c : LatentCoordinate) :
    ∃ W : LatentSampleSpace → ℝ, Measurable W ∧
      (∀ (d : ℝ) (x : LatentSampleSpace), W (addLatentCoordinate c d x) = W x + q c*d) ∧
      ∀ (F : LatentCoeff →ₗᵢ[ℝ] WhiteChannels) (v : LatentCoordinate → WhiteChannels)
        (_ : ∀ i, F (latentUnit i) = v i),
        W ∘ (fun ω i ↦ isonormalSample μ G b (v i) ω) =ᵐ[μ]
          isonormalSample μ G b (F q) := by
  classical
  let p (T : Finset LatentCoordinate) : LatentCoeff := ∑ i ∈ T, lp.single 2 i (q i)
  have hq : Tendsto p atTop (𝓝 q) :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) q
  have hIns : (fun T ↦ p (insert c T)) =ᶠ[atTop] p := by
    filter_upwards [eventually_ge_atTop ({c} : Finset LatentCoordinate)] with T hT
    rw [Finset.insert_eq_of_mem (hT (Finset.mem_singleton_self c))]
  have hqIns : Tendsto (fun T ↦ p (insert c T)) atTop (𝓝 q) :=
    (tendsto_congr' hIns).2 hq
  have hsmall (j : ℕ) : ∃ T, ‖p (insert c T)-q‖ < (1/2 : ℝ)^j := by
    exact (((tendsto_iff_norm_sub_tendsto_zero.1 hqIns).eventually
      (gt_mem_nhds (pow_pos (by norm_num) j))).exists)
  choose T hT using hsmall
  let S (j : ℕ) : Finset LatentCoordinate := insert c (T j)
  have hS (j : ℕ) : ‖p (S j)-q‖ < (1/2 : ℝ)^j := hT j
  have hSc (j : ℕ) : c ∈ S j := Finset.mem_insert_self c (T j)
  let pₛ (j : ℕ) (x : LatentSampleSpace) : ℝ := ∑ i ∈ S j, q i*x i
  let rest (j : ℕ) (x : LatentSampleSpace) : ℝ := ∑ i ∈ (S j).erase c, q i*x i
  have hrest (j : ℕ) : Measurable (rest j) :=
    ((S j).erase c).measurable_fun_sum fun i _ ↦ (measurable_pi_apply i).const_mul _
  let W (x : LatentSampleSpace) : ℝ := q c*x c + Filter.limsup (fun j ↦ rest j x) atTop
  refine ⟨W,((measurable_pi_apply c).const_mul _).add (Measurable.limsup hrest),?_,?_⟩
  · intro d x
    have he (j : ℕ) : rest j (addLatentCoordinate c d x) = rest j x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [addLatentCoordinate,if_neg (Finset.ne_of_mem_erase hi)]
    change q c * addLatentCoordinate c d x c +
        Filter.limsup (fun j ↦ rest j (addLatentCoordinate c d x)) atTop = _
    rw [show (fun j ↦ rest j (addLatentCoordinate c d x)) = (fun j ↦ rest j x) from funext he]
    unfold W
    have hC : addLatentCoordinate c d x c = x c+d := by simp [addLatentCoordinate]
    rw [hC]
    ring
  intro F v hBase
  let A := latentWhiteRealization μ G b
  let f (j : ℕ) := A (F (p (S j)))
  let g := A (F q)
  have hs : Summable (fun j ↦ ‖f j-g‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num))
    change ‖A (F (p (S j))) - A (F q)‖^2 ≤ (1/4 : ℝ)^j
    rw [← map_sub,← map_sub,LinearIsometry.norm_map,LinearIsometry.norm_map]
    calc
      _ ≤ ((1/2 : ℝ)^j)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (by norm_num) _)).2 (hS j).le
      _ = _ := by rw [pow_right_comm]; norm_num
  have ha := affine_ae_L2_tendsto_of_sq_sum μ f g hs
  have hOne (i : LatentCoordinate) : lp.single 2 i (q i) = q i • latentUnit i := by
    rw [latentUnit,← lp.single_smul]
    simp
  have hSingle (i : LatentCoordinate) :
      F (lp.single 2 i (q i)) = q i • v i :=
    (congrArg F (hOne i)).trans ((map_smul F (q i) (latentUnit i)).trans
      (congrArg (fun x : WhiteChannels ↦ q i • x) (hBase i)))
  have hFrame (j : ℕ) : F (p (S j)) = ∑ i ∈ S j,q i • v i :=
    (map_sum F _ _).trans (Finset.sum_congr rfl fun i _ ↦ hSingle i)
  have hAE (j : ℕ) :
      (f j : Ω → ℝ) =ᵐ[μ] pₛ j ∘ (fun ω i ↦ isonormalSample μ G b (v i) ω) := by
    have h := affine_readback_finite_sum μ G b v q (S j)
    exact (EventuallyEq.of_eq (congrArg (fun y : WhiteChannels ↦ (A y : Ω → ℝ)) (hFrame j))).trans h
  filter_upwards [ha,ae_all_iff.mpr hAE,(ae_isonormalSample μ G b (F q)).symm] with ω hω he hg
  have hT : Tendsto (fun j ↦ pₛ j (fun i ↦ isonormalSample μ G b (v i) ω)) atTop (𝓝 (g ω)) :=
    (tendsto_congr' (Eventually.of_forall he)).1 hω
  let x : LatentSampleSpace := fun i ↦ isonormalSample μ G b (v i) ω
  have hrestEq (j : ℕ) : rest j x = pₛ j x - q c*x c :=
    sub_eq_of_eq_add (Finset.sum_erase_add (S j) (fun i ↦ q i*x i) (hSc j)).symm |>.symm
  have hRestT : Tendsto (fun j ↦ rest j x) atTop (𝓝 (g ω-q c*x c)) :=
    (tendsto_congr' (Eventually.of_forall hrestEq)).2 (hT.sub tendsto_const_nhds)
  change q c*x c + Filter.limsup (fun j ↦ rest j x) atTop = _
  rw [hRestT.limsup_eq]
  exact (show q c*x c + (g ω - q c*x c) = g ω by ring).trans hg


#print axioms uniform_coordinateAffine_readback

end PositiveHurstFBM
