import TaggedStableRiemann
import TaggedStableWeight
open Set Finset MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace TaggedStable
open TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

noncomputable def signedWeighted (η : StationarySignOccupations μ ρ) (a : ℕ→ℂ)
    (u : ℝ) (d : Bool) (x : ℝ×Ω) : ℂ :=
  ∑' n,a n*((u-η.value d n x : ℝ):ℂ)

theorem weighted_summable (η : StationarySignOccupations μ ρ) (a : ℕ→ℂ)
    (ha : Summable (fun n => ‖a n‖)) {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1) (d : Bool) (x : ℝ×Ω) :
    Summable (fun n => ‖a n*((u-η.value d n x : ℝ):ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (occ_weight_norm η hu0 hu1 d n x)

theorem weighted_norm (η : StationarySignOccupations μ ρ) (a : ℕ→ℂ)
    (ha : Summable (fun n => ‖a n‖)) {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1) (d : Bool) (x : ℝ×Ω) :
    ‖signedWeighted η a u d x‖≤∑' n,‖a n‖ := by
  have hs := weighted_summable η a ha hu0 hu1 d x
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) ha)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (occ_weight_norm η hu0 hu1 d n x)

theorem measurable_weighted (η : StationarySignOccupations μ ρ) (a : ℕ→ℂ)
    (ha : Summable (fun n => ‖a n‖)) {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1) (d : Bool) :
    Measurable (signedWeighted η a u d) := by
  refine measurable_of_tendsto_metrizable (f:=fun N x => ∑ n∈Finset.range N,
    a n*((u-η.value d n x : ℝ):ℂ)) (fun N => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact Finset.measurable_sum _ (fun n _ => measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.sub (η.measurable_value d n))))
  · intro x
    exact (weighted_summable η a ha hu0 hu1 d x).of_norm.hasSum.tendsto_sum_nat

theorem weighted_decompose (η : StationarySignOccupations μ ρ) (a : ℕ→ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (d : Bool) (x : ℝ×Ω) :
    signedWeighted η a 1 d x =
      ((1-ρ : ℝ):ℂ)*(∑' n,a n)+signedWeighted η a ρ d x := by
  have he (n : ℕ) : a n*((1-η.value d n x : ℝ):ℂ) =
      ((1-ρ : ℝ):ℂ)*a n+a n*((ρ-η.value d n x : ℝ):ℂ) := by push_cast; ring
  simp only [signedWeighted,he]
  rw [(ha.of_norm.mul_left _).tsum_add (weighted_summable η a ha hρ0 hρ1 d x).of_norm,tsum_mul_left]

theorem weighted_variance (η : StationarySignOccupations μ ρ) (a : ℕ→ℂ)
    (ha : Summable (fun n => ‖a n‖)) (ha2 : Summable (fun n => ‖a n‖^2))
    (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (d : Bool) (s : ℝ) :
    (∫ ω,‖signedWeighted η a ρ d (s,ω)‖^2 ∂μ)=ρ*(1-ρ)*∑' n,‖a n‖^2 := by
  exact stationary_centered_series_variance a (fun n ω => η.value d n (s,ω)) ρ hρ0 hρ1 ha ha2
    (fun n => (η.measurable_value d n).comp (measurable_const.prodMk measurable_id))
    (fun n => Eventually.of_forall (fun ω => η.binary_value d n (s,ω))) (η.independent d s)
    (fun n => η.mean d n s)

theorem weighted_time_decompose (η : StationarySignOccupations μ ρ) (a : ℕ→ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (d : Bool)
    {b : ℝ} (hb : 0≤b) (ω : Ω) :
    (∫ s in Icc 0 b,signedWeighted η a 1 d (s,ω)) =
      (b:ℂ)*((1-ρ : ℝ):ℂ)*(∑' n,a n)+(∫ s in Icc 0 b,signedWeighted η a ρ d (s,ω)) := by
  let ν := volume.restrict (Icc 0 b)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Measure.restrict_apply,Real.volume_Icc]⟩
  have hm : Measurable (fun s => signedWeighted η a ρ d (s,ω)) :=
    (measurable_weighted η a ha hρ0 hρ1 d).comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun s => signedWeighted η a ρ d (s,ω)) ν :=
    Integrable.of_bound hm.aestronglyMeasurable (∑' n,‖a n‖)
      (Eventually.of_forall (fun s => weighted_norm η a ha hρ0 hρ1 d (s,ω)))
  simp_rw [weighted_decompose η a ha hρ0 hρ1 d]
  rw [integral_add (integrable_const _) hi,integral_const,
    measureReal_restrict_apply_univ,Real.volume_real_Icc,sub_zero,max_eq_left hb,Complex.real_smul]
  ring

theorem stable_side_time_bound (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (d : Bool) {α : ℝ} (hα1 : 3/2≤α) (hα2 : α<2)
    {A B : ℝ} (hA : 0<A) (hB : 0≤B) (θ : ℝ) :
    let q := fluctuationExponent α
    let C := ρ*(1-ρ)*varianceEnvelope θ^2*(∑' n : ℕ,((n:ℝ)+1)^(2*(q-1-α)))
    ∃ Y : Ω→ℝ, Measurable Y ∧ Integrable Y μ ∧ (∀ ω,0≤Y ω) ∧
      (∫ ω,Y ω ∂μ)≤C*(B/A^q)^2 ∧
      ∀ ω t, 0≤t → t≤B → ‖∫ s in Icc 0 t,signedWeighted η (powerJump α θ A) ρ d (s,ω)‖^2≤Y ω := by
  dsimp only
  let a := powerJump α θ A
  let q := fluctuationExponent α
  have ha := stable_jump_norm_summable (θ:=θ) (by linarith : 1<α) hA
  have hs := stable_jump_sq_bound (θ:=θ) hα1 hα2 hA
  obtain ⟨Y,hm,hi,hY0,hYmean,hY⟩ := stationary_time_uniform_square (μ:=μ)
    (measurable_weighted η a ha h0 h1 d) (weighted_norm η a ha h0 h1 d)
    (tsum_nonneg (fun n => norm_nonneg (a n))) hB
    (fun s => (weighted_variance η a ha hs.1 h0 h1 d s).le)
  refine ⟨Y,hm,hi,hY0,hYmean.trans ?_,hY⟩
  have hχ : 0≤ρ*(1-ρ) := mul_nonneg h0 (sub_nonneg.mpr h1)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2 hχ) (sq_nonneg B)).trans_eq ?_
  dsimp only [a,q]
  ring

end TaggedStable
