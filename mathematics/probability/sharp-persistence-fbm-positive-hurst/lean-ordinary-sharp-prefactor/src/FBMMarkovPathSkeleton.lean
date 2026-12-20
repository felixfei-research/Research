import FBMUniformStateReadback
import FBMChronologicalIndependence

/-!
The actual deterministic-time Markov representation for arbitrary
countable earlier clocks and arbitrary countable future clocks. The
future retains the exact two slow aggregating heads, every fast OU
coordinate and the genuine observed Lamperti fBM scalar. It is an
independent-innovation representation, not an assumed conditional
Gaussian kernel. The displayed state-dependent Borel mean is the same
at every cut; time translation of the entire innovation law is checked
separately.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev MarkovPastIndex (J : Type*) := (Unit ⊕ J) × LatentCoordinate
abbrev MarkovFutureIndex (K : Type*) := K × Option LatentCoordinate

def withPresentClock {J : Type*} (t : ℝ) (r : J → ℝ) : Unit ⊕ J → ℝ :=
  Sum.elim (fun _ ↦ t) r

def genuineFutureCoeff (H : PositiveHurst) : Option LatentCoordinate → LatentCoeff
  | none => printedObservationCoeff H
  | some j => latentUnit j

def fullMarkovInnovation (H : PositiveHurst) (t u : ℝ) (q : LatentCoeff) : WhiteChannels :=
  stateFrame H (t+u) q - stateFrame H t (endpointCross H u q)

theorem fullMarkovInnovation_orthogonal_past (H : PositiveHurst) {r t u : ℝ}
    (hrt : r ≤ t) (hu : 0 ≤ u) (i : LatentCoordinate) (q : LatentCoeff) :
    ⟪latentVector H r i,fullMarkovInnovation H t u q⟫_ℝ = 0 := by
  have hrtu : r ≤ t+u := le_trans hrt (le_add_of_nonneg_right hu)
  have he : t+u-r = (t-r)+u := by ring
  have hprod : timeCross H r (t+u) = (timeCross H r t).comp (endpointCross H u) := by
    rw [timeCross_eq H hrtu,timeCross_eq H hrt,he,endpointCross_semigroup H (sub_nonneg.mpr hrt) hu]
  have hF (s : ℝ) (x : LatentCoeff) :
      ⟪latentVector H r i,stateFrame H s x⟫_ℝ =
        ⟪latentUnit i,timeCross H r s x⟫_ℝ := by
    rw [timeCross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    simp [latentUnit]
  rw [fullMarkovInnovation,inner_sub_right,hF,hF,hprod,ContinuousLinearMap.comp_apply,sub_self]

private theorem timeCross_inner_all (H : PositiveHurst) (r t : ℝ) (x y : LatentCoeff) :
    ⟪stateFrame H r x,stateFrame H t y⟫_ℝ = ⟪x,timeCross H r t y⟫_ℝ := by
  rw [timeCross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem frame_inner_cut_invariant (H : PositiveHurst) (t u v : ℝ)
    (x y : LatentCoeff) :
    ⟪stateFrame H (t+u) x,stateFrame H (t+v) y⟫_ℝ =
      ⟪stateFrame H u x,stateFrame H v y⟫_ℝ := by
  rcases le_total u v with h|h
  · have he : t+v-(t+u) = v-u := by ring
    rw [timeCross_inner_all,timeCross_inner_all,timeCross_eq H (add_le_add_left h t),
      timeCross_eq H h,he]
  · have he : t+u-(t+v) = u-v := by ring
    have hl : ⟪stateFrame H (t+u) x,stateFrame H (t+v) y⟫_ℝ =
        ⟪stateFrame H (t+v) y,stateFrame H (t+u) x⟫_ℝ := real_inner_comm _ _
    have hr : ⟪stateFrame H u x,stateFrame H v y⟫_ℝ =
        ⟪stateFrame H v y,stateFrame H u x⟫_ℝ := real_inner_comm _ _
    rw [hl,hr,timeCross_inner_all,timeCross_inner_all,timeCross_eq H (add_le_add_left h t),
      timeCross_eq H h,he]

private theorem fullMarkovInnovation_orthogonal_currentFrame (H : PositiveHurst)
    (t : ℝ) {u : ℝ} (hu : 0 ≤ u) (x y : LatentCoeff) :
    ⟪stateFrame H t x,fullMarkovInnovation H t u y⟫_ℝ = 0 := by
  have h : timeCross H t (t+u) = endpointCross H u := by
    rw [timeCross_eq H (le_add_of_nonneg_right hu)]
    congr 1
    ring
  rw [fullMarkovInnovation,inner_sub_right,timeCross_inner_all,h,
    (stateFrame H t).inner_map_map,sub_self]

private theorem fullMarkovInnovation_covariance (H : PositiveHurst) (t : ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x y : LatentCoeff) :
    ⟪fullMarkovInnovation H t u x,fullMarkovInnovation H t v y⟫_ℝ =
      ⟪stateFrame H (t+u) x,stateFrame H (t+v) y⟫_ℝ -
        ⟪endpointCross H u x,endpointCross H v y⟫_ℝ := by
  let X := endpointCross H u x
  let Y := endpointCross H v y
  have hx : stateFrame H (t+u) x = fullMarkovInnovation H t u x + stateFrame H t X := by
    simp [X,fullMarkovInnovation]
  have hy : stateFrame H (t+v) y = fullMarkovInnovation H t v y + stateFrame H t Y := by
    simp [Y,fullMarkovInnovation]
  have h₀ := fullMarkovInnovation_orthogonal_currentFrame H t hv X y
  have h₁ : ⟪fullMarkovInnovation H t u x,stateFrame H t Y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact fullMarkovInnovation_orthogonal_currentFrame H t hu Y x
  rw [hx,hy]
  simp only [inner_add_left,inner_add_right,h₀,h₁,add_zero,zero_add,(stateFrame H t).inner_map_map,
    X,Y,add_sub_cancel_right]

theorem fullMarkovInnovation_covariance_cut_invariant (H : PositiveHurst) (t r : ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x y : LatentCoeff) :
    ⟪fullMarkovInnovation H t u x,fullMarkovInnovation H t v y⟫_ℝ =
      ⟪fullMarkovInnovation H r u x,fullMarkovInnovation H r v y⟫_ℝ := by
  rw [fullMarkovInnovation_covariance H t hu hv,fullMarkovInnovation_covariance H r hu hv,
    frame_inner_cut_invariant H t u v,frame_inner_cut_invariant H r u v]

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

def trueMarkovPast {J : Type*} (H : PositiveHurst) (t : ℝ) (r : J → ℝ)
    (ω : Ω) (p : MarkovPastIndex J) : ℝ :=
  isonormalSample μ G b (latentVector H (withPresentClock t r p.1) p.2) ω

def trueMarkovFuture {K : Type*} (H : PositiveHurst) (t : ℝ) (u : K → ℝ)
    (ω : Ω) (p : MarkovFutureIndex K) : ℝ :=
  isonormalSample μ G b (stateFrame H (t+u p.1) (genuineFutureCoeff H p.2)) ω

def trueMarkovFutureInnovation {K : Type*} (H : PositiveHurst) (t : ℝ) (u : K → ℝ)
    (ω : Ω) (p : MarkovFutureIndex K) : ℝ :=
  isonormalSample μ G b (fullMarkovInnovation H t (u p.1) (genuineFutureCoeff H p.2)) ω

theorem trueMarkovFuture_state_coord {K : Type*} (H : PositiveHurst) (t : ℝ) (u : K → ℝ)
    (ω : Ω) (k : K) (j : LatentCoordinate) :
    trueMarkovFuture μ G b H t u ω (k,some j) =
      sampledLatentCoordinates μ G b H (t+u k) ω j := by
  unfold trueMarkovFuture sampledLatentCoordinates genuineFutureCoeff latentUnit
  rw [stateFrame_single]

theorem trueMarkovFuture_observed_coord {K : Type*} (H : PositiveHurst) (t : ℝ) (u : K → ℝ)
    (ω : Ω) (k : K) : trueMarkovFuture μ G b H t u ω (k,none) =
      isonormalSample μ G b (aggregateX H (t+u k)) ω := by
  unfold trueMarkovFuture genuineFutureCoeff
  rw [printedObservation_in_actual_stateFrame]

def trueMarkovMeanAdd {J K : Type*} (W : MarkovFutureIndex K → LatentSampleSpace → ℝ) :
    ((MarkovPastIndex J → ℝ) × (MarkovFutureIndex K → ℝ)) →
      ((MarkovPastIndex J → ℝ) × (MarkovFutureIndex K → ℝ)) :=
  fun z ↦ (z.1,fun p ↦ W p (fun i ↦ z.1 (.inl (),i)) + z.2 p)

theorem measurable_trueMarkovMeanAdd {J K : Type*}
    {W : MarkovFutureIndex K → LatentSampleSpace → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (trueMarkovMeanAdd (J := J) W) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun p ↦
    ((hW p).comp (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_fst)).add
      ((measurable_pi_apply p).comp measurable_snd))

private theorem markov_sample_add_ae (x y : WhiteChannels) :
    isonormalSample μ G b (x+y) =ᵐ[μ]
      (fun ω ↦ isonormalSample μ G b x ω + isonormalSample μ G b y ω) := by
  let A := latentWhiteRealization μ G b
  have he := ae_isonormalSample μ G b (x+y)
  change isonormalSample μ G b (x+y) =ᵐ[μ] A (x+y) at he
  rw [map_add] at he
  filter_upwards [he,Lp.coeFn_add (A x) (A y),(ae_isonormalSample μ G b x).symm,
    (ae_isonormalSample μ G b y).symm] with ω h₀ h₁ h₂ h₃
  simp only [Pi.add_apply] at h₁
  rw [h₀,h₁,h₂,h₃]

theorem actual_markov_skeleton_conditional_product {J K : Type*} [Countable J] [Countable K]
    (H : PositiveHurst) (u : K → ℝ) (hu : ∀ k, 0 ≤ u k) :
    ∃ W : MarkovFutureIndex K → LatentSampleSpace → ℝ, (∀ p, Measurable (W p)) ∧
      ∀ t (r : J → ℝ), (∀ j, r j ≤ t) →
      μ.map (fun ω ↦ (trueMarkovPast μ G b H t r ω,trueMarkovFuture μ G b H t u ω)) =
        ((μ.map (trueMarkovPast μ G b H t r)).prod
          (μ.map (trueMarkovFutureInnovation μ G b H t u))).map (trueMarkovMeanAdd W) := by
  have hPick (p : MarkovFutureIndex K) := uniform_linear_frame_readback μ G b
    (endpointCross H (u p.1) (genuineFutureCoeff H p.2))
  choose W hW hR using hPick
  refine ⟨W,hW,?_⟩
  intro t r hr
  let L := trueMarkovPast μ G b H t r
  let V := trueMarkovFuture μ G b H t u
  let N := trueMarkovFutureInnovation μ G b H t u
  let Z := trueMarkovMeanAdd (J := J) W
  have hR' (p : MarkovFutureIndex K) :
      W p ∘ sampledLatentCoordinates μ G b H t =ᵐ[μ]
        isonormalSample μ G b (stateFrame H t (endpointCross H (u p.1) (genuineFutureCoeff H p.2))) :=
    hR p (stateFrame H t) (latentVector H t) (stateFrame_single H t)
  have hV (p : MarkovFutureIndex K) :
      (fun ω ↦ V ω p) =ᵐ[μ] (fun ω ↦
        W p (sampledLatentCoordinates μ G b H t ω) + N ω p) := by
    let a := stateFrame H t (endpointCross H (u p.1) (genuineFutureCoeff H p.2))
    let d := fullMarkovInnovation H t (u p.1) (genuineFutureCoeff H p.2)
    have he : stateFrame H (t+u p.1) (genuineFutureCoeff H p.2) = a+d := by
      unfold a d fullMarkovInnovation
      abel
    have hAdd := markov_sample_add_ae μ G b a d
    rw [← he] at hAdd
    filter_upwards [hAdd,(hR' p).symm] with ω h₀ h₁
    exact h₀.trans (congrArg (fun a : ℝ ↦ a + N ω p) h₁)
  have hCouple : (fun ω ↦ (L ω,V ω)) =ᵐ[μ] Z ∘ (fun ω ↦ (L ω,N ω)) := by
    filter_upwards [ae_all_iff.mpr hV] with ω he
    exact congrArg (Prod.mk (L ω)) (funext he)
  have hmL : Measurable L := measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _)
  have hmN : Measurable N := measurable_pi_iff.mpr (fun _ ↦ measurable_isonormalSample μ G b _)
  have hProd : μ.map (fun ω ↦ (L ω,N ω)) = (μ.map L).prod (μ.map N) := by
    apply white_orthogonal_family_product μ G b
    intro i p
    have hPrior : withPresentClock t r i.1 ≤ t := by
      rcases i.1 with a|j
      · exact le_rfl
      · exact hr j
    exact fullMarkovInnovation_orthogonal_past H hPrior (hu p.1) i.2 (genuineFutureCoeff H p.2)
  change μ.map (fun ω ↦ (L ω,V ω)) = ((μ.map L).prod (μ.map N)).map Z
  rw [Measure.map_congr hCouple,← Measure.map_map (measurable_trueMarkovMeanAdd hW) (hmL.prodMk hmN),
    hProd]

private theorem true_path_white_finite_sum {J : Type*} (v : J → WhiteChannels)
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

theorem white_family_equal_covariance_map {J : Type*} (v w : J → WhiteChannels)
    (h : ∀ i j, ⟪v i,v j⟫_ℝ = ⟪w i,w j⟫_ℝ) :
    μ.map (fun ω i ↦ isonormalSample μ G b (v i) ω) =
      μ.map (fun ω i ↦ isonormalSample μ G b (w i) ω) := by
  refine clock_law_from_finite_restrictions μ μ
    (fun i ↦ isonormalSample μ G b (v i)) (fun i ↦ isonormalSample μ G b (w i))
    (fun _ ↦ measurable_isonormalSample μ G b _) (fun _ ↦ measurable_isonormalSample μ G b _) ?_
  intro T
  refine finite_vector_law_from_linear μ μ
    (fun i : T ↦ isonormalSample μ G b (v i)) (fun i : T ↦ isonormalSample μ G b (w i))
    (fun _ ↦ measurable_isonormalSample μ G b _) (fun _ ↦ measurable_isonormalSample μ G b _) ?_
  intro c
  rw [← Measure.map_congr (true_path_white_finite_sum μ G b (fun i : T ↦ v i) c Finset.univ),
    ← Measure.map_congr (true_path_white_finite_sum μ G b (fun i : T ↦ w i) c Finset.univ),
    latentWhite_law μ G b,latentWhite_law μ G b]
  apply congrArg (gaussianReal 0)
  apply Subtype.ext
  change ‖∑ j : T,c j • v j‖^2 = ‖∑ j : T,c j • w j‖^2
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]

theorem trueMarkovFutureInnovation_same_law {K : Type*} (H : PositiveHurst) (t r : ℝ)
    (u : K → ℝ) (hu : ∀ k, 0 ≤ u k) :
    μ.map (trueMarkovFutureInnovation μ G b H t u) =
      μ.map (trueMarkovFutureInnovation μ G b H r u) :=
  white_family_equal_covariance_map μ G b _ _
    (fun i j ↦ fullMarkovInnovation_covariance_cut_invariant H t r (hu i.1) (hu j.1) _ _)

theorem actual_markov_skeleton_homogeneous_product {J K : Type*} [Countable J] [Countable K]
    (H : PositiveHurst) (u : K → ℝ) (hu : ∀ k, 0 ≤ u k) :
    ∃ W : MarkovFutureIndex K → LatentSampleSpace → ℝ, (∀ p, Measurable (W p)) ∧
      ∀ t (r : J → ℝ), (∀ j, r j ≤ t) →
      μ.map (fun ω ↦ (trueMarkovPast μ G b H t r ω,trueMarkovFuture μ G b H t u ω)) =
        ((μ.map (trueMarkovPast μ G b H t r)).prod
          (μ.map (trueMarkovFutureInnovation μ G b H 0 u))).map (trueMarkovMeanAdd W) := by
  obtain ⟨W,hW,h⟩ := actual_markov_skeleton_conditional_product (J := J) μ G b H u hu
  refine ⟨W,hW,?_⟩
  intro t r hr
  specialize h t r hr
  rw [trueMarkovFutureInnovation_same_law μ G b H t 0 u hu] at h
  exact h

variable {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsFiniteMeasure ν]

theorem ae_trueMarkovFuture_continuous_observations {K : Type*} [Countable K]
    (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) (t : ℝ) (u : K → ℝ) :
    ∀ᵐ ω ∂μ, ∀ k, trueMarkovFuture μ G b H t u ω (k,none) =
      lampertiModified μ G b H (t+u k) ω := by
  have h (k : K) := (ae_lampertiModified_isonormal μ ν G b H R (t+u k)).symm
  filter_upwards [ae_all_iff.mpr h] with ω hω k
  rw [trueMarkovFuture_observed_coord]
  exact hω k

#print axioms fullMarkovInnovation_orthogonal_past
#print axioms actual_markov_skeleton_homogeneous_product
#print axioms ae_trueMarkovFuture_continuous_observations

end PositiveHurstFBM
