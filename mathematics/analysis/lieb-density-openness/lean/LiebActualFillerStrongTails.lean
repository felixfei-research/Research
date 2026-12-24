import LiebActualFillerTailBudget

/-! Lemma 3: genuine strong countable Hilbert-energy convergence from
finite heads and spatially controlled tails. The tail estimates are
uniform along convergent sequences, not pointwise-in-index estimates. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_squared_energy_triangle
    {H : Type*} [NormedAddCommGroup H] (u v : H) :
    ‖u-v‖^2≤2*‖u‖^2+2*‖v‖^2 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_sub_le u v)
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

theorem actual_countable_filler_strong_from_uniform_tails
    {ι H : Type*} [NormedAddCommGroup H] (D : ℕ→ι→H) (d : ι→H)
    (hD : ∀ n,Summable (fun i=>‖D n i‖^2))
    (hd : Summable (fun i=>‖d i‖^2))
    (hPoint : ∀ i,Tendsto (fun n=>D n i) atTop (𝓝 (d i)))
    (hTail : ∀ ε>0,∃ A : Finset ι,∀ᶠ n in atTop,∀ B : Finset ι,
      (∀ i∈B,i∉A)→(∑ i∈B,‖D n i‖^2)<ε ∧ (∑ i∈B,‖d i‖^2)<ε) :
    (∀ n,Summable (fun i=>‖D n i-d i‖^2)) ∧
      Tendsto (fun n=>∑' i,‖D n i-d i‖^2) atTop (𝓝 0) := by
  classical
  have hSum (n) : Summable (fun i=>‖D n i-d i‖^2) :=
    (((hD n).mul_left 2).add (hd.mul_left 2)).of_nonneg_of_le (fun _=>sq_nonneg _)
      (fun i=>actual_squared_energy_triangle (D n i) (d i))
  refine ⟨hSum,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A,hA⟩ := hTail (ε/16) (by positivity)
  have hHead : Tendsto (fun n=>∑ i∈A,‖D n i-d i‖^2) atTop (𝓝 0) := by
    have h := tendsto_finset_sum A (fun i _=>((hPoint i).sub (tendsto_const_nhds (x:=d i))).norm.pow 2)
    simpa using h
  have hH : ∀ᶠ n in atTop,(∑ i∈A,‖D n i-d i‖^2)<ε/4 :=
    hHead.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (hH.and hA)
  refine ⟨K,fun n hn=>?_⟩
  have hBounds := hK n hn
  have hAll (T : Finset ι) : (∑ i∈T,‖D n i-d i‖^2)≤ε/2 := by
    have hF : (∑ i∈T∩A,‖D n i-d i‖^2)≤(∑ i∈A,‖D n i-d i‖^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _=>sq_nonneg _)
    have hB := hBounds.2 (T\A) (fun i hi=>(Finset.mem_sdiff.mp hi).2)
    have hTailB : (∑ i∈T\A,‖D n i-d i‖^2)≤
        2*(∑ i∈T\A,‖D n i‖^2)+2*(∑ i∈T\A,‖d i‖^2) := by
      have h := Finset.sum_le_sum (s:=T\A) (fun i _=>actual_squared_energy_triangle (D n i) (d i))
      simpa only [Finset.sum_add_distrib,←Finset.mul_sum] using h
    have hSplit := Finset.sum_inter_add_sum_diff T A (fun i=>‖D n i-d i‖^2)
    linarith only [hBounds.1,hF,hB.1,hB.2,hTailB,hSplit]
  have hLe := (hSum n).tsum_le_of_sum_le hAll
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg fun _=>sq_nonneg _)]
  linarith only [hLe,hε]

theorem actual_spatial_tail_integral_vanish
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (S : ℕ→Set X) (hSm : ∀ k,MeasurableSet (S k))
    (hEscape : ∀ᵐ x ∂μ,∀ᶠ k in atTop,x∉S k)
    (u : X→H) (hu : Integrable (fun x=>‖u x‖^2) μ) :
    Tendsto (fun k=>∫ x in S k,‖u x‖^2 ∂μ) atTop (𝓝 0) := by
  let F (k : ℕ) := (S k).indicator (fun x=>‖u x‖^2)
  have hM (k) : AEStronglyMeasurable (F k) μ := (hu.indicator (hSm k)).aestronglyMeasurable
  have hB (k) : ∀ᵐ x ∂μ,‖F k x‖≤‖u x‖^2 := by
    filter_upwards [] with x
    by_cases hx : x∈S k
    · change ‖(S k).indicator (fun x=>‖u x‖^2) x‖≤‖u x‖^2
      rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖u x‖))]
    · simp [F,Set.indicator_of_notMem hx]
  have hL : ∀ᵐ x ∂μ,Tendsto (fun k=>F k x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hEscape] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with k hk
    simp [F,Set.indicator_of_notMem hk]
  have h := tendsto_integral_of_dominated_convergence (fun x=>‖u x‖^2) hM hu hB hL
  simpa only [F,integral_indicator (hSm _),integral_zero] using h

theorem actual_uniform_spatial_tail_along_strong_sequence
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (S : ℕ→Set X) (hSm : ∀ k,MeasurableSet (S k))
    (hEscape : ∀ᵐ x ∂μ,∀ᶠ k in atTop,x∉S k)
    (U : ℕ→X→H) (u : X→H)
    (hU : ∀ n,Integrable (fun x=>‖U n x‖^2) μ)
    (hu : Integrable (fun x=>‖u x‖^2) μ)
    (hDiff : ∀ n,Integrable (fun x=>‖U n x-u x‖^2) μ)
    (hStrong : Tendsto (fun n=>∫ x,‖U n x-u x‖^2 ∂μ) atTop (𝓝 0)) :
    ∀ ε>0,∃ k,∀ᶠ n in atTop,
      (∫ x in S k,‖U n x‖^2 ∂μ)<ε ∧ (∫ x in S k,‖u x‖^2 ∂μ)<ε := by
  intro ε hε
  have hTail := actual_spatial_tail_integral_vanish μ S hSm hEscape u hu
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (hTail.eventually (Iio_mem_nhds (show 0<ε/4 by positivity)))
  refine ⟨k,?_⟩
  have huK := hk k le_rfl
  filter_upwards [hStrong.eventually (Iio_mem_nhds (show 0<ε/4 by positivity))] with n hn
  have hBound (x : X) : ‖U n x‖^2≤2*‖U n x-u x‖^2+2*‖u x‖^2 := by
    have h := actual_squared_energy_triangle (U n x-u x) (-u x)
    simpa only [sub_neg_eq_add,sub_add_cancel,norm_neg] using h
  have h1 := integral_mono (μ:=μ.restrict (S k)) (hU n).restrict
    (((hDiff n).const_mul 2).add (hu.const_mul 2)).restrict hBound
  change (∫ x in S k,‖U n x‖^2 ∂μ)≤∫ x in S k,2*‖U n x-u x‖^2+2*‖u x‖^2 ∂μ at h1
  rw [integral_add ((hDiff n).const_mul 2).restrict (hu.const_mul 2).restrict,integral_const_mul,integral_const_mul] at h1
  have h2 : (∫ x in S k,‖U n x-u x‖^2 ∂μ)≤∫ x,‖U n x-u x‖^2 ∂μ :=
    setIntegral_le_integral (hDiff n) (Filter.Eventually.of_forall fun _=>sq_nonneg _)
  exact ⟨by linarith only [h1,h2,huK,hn],by linarith only [huK,hε]⟩

#print axioms actual_squared_energy_triangle
#print axioms actual_countable_filler_strong_from_uniform_tails
#print axioms actual_spatial_tail_integral_vanish
#print axioms actual_uniform_spatial_tail_along_strong_sequence
end
end LiebFiniteSpinSewing
