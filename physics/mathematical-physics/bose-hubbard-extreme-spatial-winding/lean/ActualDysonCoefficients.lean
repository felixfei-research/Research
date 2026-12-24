import ChronologicalInterleaving

open Set MeasureTheory Filter
open scoped BigOperators

namespace WindingTwoCopy

noncomputable section

attribute [local instance] Classical.propDecidable

/-- For fixed pair of labels, equality of their times has product
Lebesgue measure zero. Peel one coordinate and use a singleton fiber. -/
theorem unequal_times_ae (k : ℕ) (i j : Fin k) (hij : i≠j) :
    ∀ᵐ t ∂(volume : Measure (Times k)), t i≠t j := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) i
    have hm : MeasurePreserving e
        (volume : Measure (Times (n+1)))
        ((volume : Measure ℝ).prod (volume : Measure (Times n))) :=
      measurePreserving_piFinSuccAbove (fun _=>volume) i
    have hmset : MeasurableSet {z : ℝ×Times n | z.1≠z.2 l} := by
      change MeasurableSet ({z : ℝ×Times n | z.1 = z.2 l}ᶜ)
      have hf : Measurable (fun z : ℝ×Times n => z.1) := measurable_fst
      have hg : Measurable (fun z : ℝ×Times n => z.2 l) := (measurable_pi_apply l).comp measurable_snd
      exact (measurableSet_eq_fun hf hg).compl
    have h : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Times n))),
        z.1≠z.2 l := by
      rw [Measure.ae_prod_iff_ae_ae hmset,Measure.ae_ae_comm hmset]
      exact Eventually.of_forall (fun y=>by
        rw [ae_iff]
        simpa using (measure_singleton (y l) : (volume : Measure ℝ) {y l}=0))
    have ha := hm.quasiMeasurePreserving.ae h
    simpa [e,MeasurableEquiv.piFinSuccAbove,Fin.removeNth_apply,hl] using ha

theorem injective_times_ae (k : ℕ) :
    ∀ᵐ t : Times k ∂volume, Function.Injective t := by
  have h : ∀ᵐ t : Times k ∂volume, ∀ i j : Fin k,i≠j → t i≠t j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i=j
    · simp [hij]
    · filter_upwards [unequal_times_ae k i j hij] with t ht
      exact fun _=>ht
  filter_upwards [h] with t ht
  intro i j heq
  by_contra hne
  exact ht i j hne heq

def orderedChannelAll {k : ℕ} (c : Word k) : Set (Times k) :=
  {t|(∀ i,0<t i ∧ t i<1) ∧ channelOrdered c t}

theorem channel_collision_null {k : ℕ} (c : Word k) :
    orderedChannelAll c =ᵐ[(volume : Measure (Times k))] orderedChannelDomain c := by
  filter_upwards [injective_times_ae k] with t ht
  apply propext
  change ((∀ i, 0 < t i ∧ t i < 1) ∧ channelOrdered c t) ↔
    ((∀ i, 0 < t i ∧ t i < 1) ∧ Function.Injective t ∧ channelOrdered c t)
  simp [ht]

theorem all_channel_merged_integral {k : ℕ} (c : Word k)
    (F : Equiv.Perm (Fin k)→Times k→ℝ)
    (hi : ∀ σ, compatible c σ → IntegrableOn (mergedIntegrand F) (chamber σ)) :
    (∫ t in orderedChannelAll c,mergedIntegrand F t) =
      ∑ σ : Equiv.Perm (Fin k), if compatible c σ then
        (∫ t in orderedSimplex k,F σ t) else 0 := by
  classical
  rw [setIntegral_congr_set (channel_collision_null c)]
  exact actual_merged_integral c F hi

def localKernelFixed (m k : ℕ) (lam β U μ : ℝ) (T : Fin (k+1)→ℝ)
    (w : Word k) : ℝ :=
  lam^((k:ℝ)/2)*(∑ p : LocalPath m k,localWeight m k β U μ T w p)

theorem half_hopping_square {lam : ℝ} (hlam : 0<lam) (k : ℕ) :
    (lam^((k:ℝ)/2))^2=lam^k := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hlam.le]
  have he : (k:ℝ)/2*(2:ℕ)=k := by norm_num <;> ring
  rw [he,Real.rpow_natCast]

/-- The exact half-power per site becomes the full hopping power upon
squaring the kernel. -/
theorem squared_kernel_fixed {lam : ℝ} (hlam : 0<lam) (m k : ℕ)
    (β U μ : ℝ) (T : Fin (k+1)→ℝ) (w : Word k) :
    (localKernelFixed m k lam β U μ T w)^2 =
      lam^k*(∑ p : PairPath m k,pairWeight m k β U μ T w p) := by
  unfold localKernelFixed
  rw [mul_pow,half_hopping_square hlam,squared_local_history]

/-- Exact merged-word sum for the two-copy oscillator. Each common event
has two channel choices, hence the pair term has hopping 2lam, rather
than lam or a spurious extra factorial. -/
theorem common_channel_squared_kernel {lam : ℝ} (hlam : 0<lam) (m k : ℕ)
    (β U μ : ℝ) (T : Fin (k+1)→ℝ) :
    (∑ a : Marked k,(localKernelFixed m k lam β U μ T (direction k a))^2) =
      (2*lam)^k*(∑ w : Word k,∑ p : PairPath m k,pairWeight m k β U μ T w p) := by
  simp_rw [squared_kernel_fixed hlam m k β U μ T]
  rw [← Finset.mul_sum]
  have he := common_channel_sum k (fun w => ∑ p : PairPath m k, pairWeight m k β U μ T w p)
  rw [he, mul_pow]
  ring

/-- The coefficient identity remains valid under the actual ordered
simplex time integration. T is the common vector of waiting durations. -/
theorem common_channel_dyson_coefficient {lam : ℝ} (hlam : 0<lam) (m k : ℕ)
    (β U μ : ℝ) (T : Times k→Fin (k+1)→ℝ) :
    (∫ t in orderedSimplex k,
      ∑ a : Marked k,(localKernelFixed m k lam β U μ (T t) (direction k a))^2) =
      (2*lam)^k*(∫ t in orderedSimplex k,
        ∑ w : Word k,∑ p : PairPath m k,pairWeight m k β U μ (T t) w p) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (chamber_measurable _)
  intro t _
  exact common_channel_squared_kernel hlam m k β U μ (T t)

end
end WindingTwoCopy
