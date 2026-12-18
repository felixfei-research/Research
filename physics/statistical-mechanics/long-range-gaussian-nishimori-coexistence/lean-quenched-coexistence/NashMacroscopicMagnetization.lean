import NashGaugeFields
import NashBoundedErgodic
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def spinAtOrigin (p : Joint) : ℝ := sign (p.2 0)

lemma spinAtOrigin_measurable : Measurable spinAtOrigin :=
  (measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)

def spatialMean (p : Joint) (n : ℕ) : ℝ :=
  (n:ℝ)⁻¹ * (∑ i ∈ Finset.range n,sign (p.2 i))

lemma moveOne_iterate (n : ℕ) (p : Joint) : (jointMove (D:=ℝ) 1)^[n] p = jointMove (n:ℤ) p := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Nat.cast_zero]
    rcases p with ⟨J,s⟩
    apply Prod.ext
    · funext e
      apply congrArg J
      apply Subtype.ext
      simp [jointMove,disorderMove,edgeMove]
    · funext i
      simp [jointMove]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,jointMove_comp]
    congr 1
    omega

lemma spatialMean_is_average (p : Joint) (n : ℕ) :
    spatialMean p n = birkhoffAverage ℝ (jointMove (D:=ℝ) 1) spinAtOrigin n p := by
  unfold spatialMean birkhoffAverage birkhoffSum
  rw [smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [moveOne_iterate]
  simp [spinAtOrigin,jointMove]

def magnetizationLimit (p : Joint) : ℝ :=
  oscUpper (jointMove (D:=ℝ) 1) spinAtOrigin p

lemma magnetizationLimit_measurable : Measurable magnetizationLimit :=
  oscUpper_measurable (jointMove_continuous 1).measurable spinAtOrigin_measurable
    (by norm_num) (fun _=>(sign_abs _).le)

lemma spatialMean_measurable (n : ℕ) : Measurable (fun p=>spatialMean p n) := by
  apply measurable_const.mul
  exact Finset.measurable_sum _ fun i _=>
    (measurable_of_finite sign).comp ((measurable_pi_apply (i:ℤ)).comp measurable_snd)

lemma actual_spatial_mean_positive_second_moment {P : Measure Joint} [IsProbabilityMeasure P]
    (hp : MeasurePreserving (jointMove (D:=ℝ) 1) P P)
    (hPair : ∀ i j : ℤ,(1/4:ℝ)≤∫ p,sign (p.2 i)*sign (p.2 j) ∂P) :
    (∀ᵐ p ∂P,Tendsto (spatialMean p) atTop (𝓝 (magnetizationLimit p))) ∧
    (1/4:ℝ)≤ ∫ p,(magnetizationLimit p)^2 ∂P := by
  have ha := bounded_pointwise_ergodic hp spinAtOrigin_measurable (by norm_num)
    (fun p=>(sign_abs (p.2 0)).le)
  have hb (n : ℕ) (p : Joint) : |spatialMean p n|≤1 := by
    rw [spatialMean_is_average]
    exact average_abs_le _ (by norm_num) (fun p=>(sign_abs (p.2 0)).le) n p
  have HT : ∀ᵐ p ∂P,Tendsto (spatialMean p) atTop (𝓝 (magnetizationLimit p)) := by
    filter_upwards [ha] with p H
    exact H.congr fun n=>(spatialMean_is_average p n).symm
  refine ⟨HT,?_⟩
  have HL : Tendsto (fun n=>∫ p,(spatialMean p n)^2 ∂P) atTop (𝓝 (∫ p,(magnetizationLimit p)^2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _=>1)
      (fun n=>((spatialMean_measurable n).pow_const _).aestronglyMeasurable) (integrable_const _)
      (fun n=>Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb n p))
      (HT.mono fun _ H=>H.pow _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds HL
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have HH (i j : ℕ) : Integrable (fun p : Joint => sign (p.2 (i:ℤ))*sign (p.2 (j:ℤ))) P :=
    Integrable.of_bound (((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)).mul
      ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd))).aestronglyMeasurable
      1 (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_mul,sign_abs,sign_abs,mul_one])
  have E (p : Joint) : (spatialMean p n)^2 = ((n:ℝ)⁻¹)^2 *
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,sign (p.2 i)*sign (p.2 j) := by
    unfold spatialMean
    rw [mul_pow]
    congr 1
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  simp_rw [E,integral_const_mul,
    integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>HH i j)),
    integral_finset_sum _ (fun j _=>HH _ j)]
  have H := Finset.sum_le_sum (s:=Finset.range n) (fun i _=>
    Finset.sum_le_sum (s:=Finset.range n) (fun j _=>hPair i j))
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg ((n:ℝ)⁻¹))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H'
  have E' : ((n:ℝ)⁻¹)^2 * ((n:ℝ)*((n:ℝ)*(1/4))) = 1/4 := by
    field_simp
  rwa [E'] at H'

#print axioms actual_spatial_mean_positive_second_moment
end NishimoriCoexistence
