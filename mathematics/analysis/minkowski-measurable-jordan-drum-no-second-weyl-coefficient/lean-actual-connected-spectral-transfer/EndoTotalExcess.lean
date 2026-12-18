import EndoPrintedRooms

open Set Filter MeasureTheory EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 800000

theorem excess_summable {D : ℝ} (hd : 1<D) (hD : D<2) (p W : ℕ) (M : ℕ→Fin 3→ℝ→ℕ)
    (energy b : ℝ) (henergy : 0≤energy) (hb : 0<b)
    (ground : ∀ j≥W, ∀ v, 0≤v → v<b → pairExcess M p j v=0) :
    Summable (fun k=>pairExcess M p k (energy*paperScale D p k^2)) := by
  have ht : Tendsto (fun n=>energy*paperScale D p n^2) atTop (𝓝 0) := by
    simpa using (summable_paperScale_sq hd hD p).tendsto_atTop_zero.const_mul energy
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hb))
  refine summable_of_ne_finset_zero (s:=Finset.range (max K W)) ?_
  intro n hn
  have hh : max K W≤n := by simpa only [Finset.mem_range,not_lt] using hn
  exact ground n ((le_max_right K W).trans hh) _ (by positivity) (hK n ((le_max_left K W).trans hh))

theorem normalized_head_vanishes {D : ℝ} (hd : 1<D) (p W : ℕ) (M : ℕ→Fin 3→ℝ→ℕ)
    (C : ℝ) (hC : 0≤C)
    (bounds : ∀ j v, 0≤v→0≤pairExcess M p j v ∧ pairExcess M p j v≤C*(1+Real.sqrt v))
    (J : ℕ→ℝ) (hJ : ∀ n, 0<J n) (hInf : Tendsto J atTop atTop) :
    Tendsto (fun n=>(∑ k∈Finset.range W,pairExcess M p k ((J n)^(2/D)*paperScale D p k^2))/J n)
      atTop (𝓝 0) := by
  have hd0 : 0<D := by linarith
  have hD1 : 1/D<1 := (div_lt_iff₀ hd0).2 (by simpa using hd)
  have hExp : 0 < 1-1/D := by linarith
  have hv : Tendsto (fun n => (J n)^(1/D-1)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop hExp).comp hInf
    simpa only [show -(1-1/D)=1/D-1 by ring] using hh
  have hInv : Tendsto (fun n => (J n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hInf
  rw [show (fun n => (∑ k∈Finset.range W,pairExcess M p k ((J n)^(2/D)*paperScale D p k^2))/J n) =
    (fun n => ∑ k∈Finset.range W,pairExcess M p k ((J n)^(2/D)*paperScale D p k^2)/J n) from
      funext fun n=>Finset.sum_div _ _ _]
  have hlim (k : ℕ) : Tendsto (fun n=>pairExcess M p k ((J n)^(2/D)*paperScale D p k^2)/J n) atTop (𝓝 0) := by
    let s := paperScale D p k
    have hs : 0≤s := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hu : Tendsto (fun n => C*((J n)⁻¹+s*(J n)^(1/D-1))) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using (hInv.add (hv.const_mul s)).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n=>?_ ) (fun n=>?_ )
    · exact div_nonneg (bounds k _ (mul_nonneg (Real.rpow_nonneg (hJ n).le _) (sq_nonneg _))).1 (hJ n).le
    · have he : Real.sqrt ((J n)^(2/D)*s^2)=(J n)^(1/D)*s := by
        rw [Real.sqrt_mul (Real.rpow_nonneg (hJ n).le _),Real.sqrt_sq hs,
          Real.sqrt_eq_rpow,←Real.rpow_mul (hJ n).le,show (2/D)*(1/2)=1/D by ring]
      have he' : (J n)^(1/D)/(J n)=(J n)^(1/D-1) := by
        rw [Real.rpow_sub (hJ n),Real.rpow_one]
      calc
        pairExcess M p k ((J n)^(2/D)*s^2)/J n ≤ C*(1+Real.sqrt ((J n)^(2/D)*s^2))/J n :=
          div_le_div_of_nonneg_right (bounds k _ (mul_nonneg (Real.rpow_nonneg (hJ n).le _) (sq_nonneg _))).2 (hJ n).le
        _ = C*((J n)⁻¹+s*(J n)^(1/D-1)) := by rw [he,←he']; ring

  simpa only [Finset.sum_const_zero] using tendsto_finset_sum (Finset.range W) (fun k _=>hlim k)

theorem normalized_full_excess {D : ℝ} (hd : 1<D) (hD : D<2) (p W : ℕ)
    (M : ℕ→Fin 3→ℝ→ℕ) (C b : ℝ) (hC : 0≤C) (hb : 0<b)
    (bounds : ∀ j v, 0≤v→0≤pairExcess M p j v ∧ pairExcess M p j v≤C*(1+Real.sqrt v))
    (ground : ∀ j≥W, ∀ v, 0≤v → v<b → pairExcess M p j v=0)
    (stable : ∀ (k : ℕ→ℕ) (v : ℕ→ℝ) (w : ℝ),
      Tendsto k atTop atTop → Tendsto v atTop (𝓝 w) → 0≤w → w∉badEnergies →
      ∀ᶠ n in atTop, pairExcess M p (k n) (v n)=0)
    (J : ℕ→ℝ) (hJ : ∀ n, 0<J n) (hInf : Tendsto J atTop atTop) :
    Tendsto (fun n => (∑' k, pairExcess M p k ((J n)^(2/D)*paperScale D p k^2))/J n)
      atTop (𝓝 0) := by
  have tail := truncated_step_dct hd hD p W M C b hC hb bounds ground stable J hJ hInf
  have head := normalized_head_vanishes hd p W M C hC bounds J hJ hInf
  have hlim := head.add tail
  rw [add_zero] at hlim
  apply hlim.congr
  intro n
  let a : ℕ→ℝ := fun k => pairExcess M p k ((J n)^(2/D)*paperScale D p k^2)
  have h0 : 0≤(J n)^(2/D) := Real.rpow_nonneg (hJ n).le _
  have hSumm := excess_summable hd hD p W M ((J n)^(2/D)) b h0 hb ground
  have ha0 (k : ℕ) : 0≤a k := (bounds k _ (mul_nonneg h0 (sq_nonneg _))).1
  have he : (∑' k, truncatedExcess M p W k ((J n)^(2/D)*paperScale D p k^2)) = ∑' k, a (k+W) := by
    let g := fun k=>truncatedExcess M p W k ((J n)^(2/D)*paperScale D p k^2)
    change ∑' k,g k = _
    have hg : Summable g := hSumm.of_nonneg_of_le
      (fun k=>by by_cases h : k<W <;> simp [g,truncatedExcess,h,show pairExcess M p k ((J n)^(2/D)*paperScale D p k^2)=a k from rfl,ha0 k])
      (fun k=>by by_cases h : k<W <;> simp [g,truncatedExcess,h,show pairExcess M p k ((J n)^(2/D)*paperScale D p k^2)=a k from rfl,ha0 k])
    rw [← hg.sum_add_tsum_nat_add W]
    have hzero : (∑ k∈Finset.range W,g k)=0 := Finset.sum_eq_zero (by intro k hk; simp [g,truncatedExcess,Finset.mem_range.mp hk])
    simp only [hzero,zero_add]
    apply tsum_congr
    intro k
    simp [g,truncatedExcess,not_lt_of_ge (Nat.le_add_left W k),a]
  change (∑ k∈Finset.range W,a k)/J n + _ = (∑' k,a k)/J n
  rw [he,←add_div,hSumm.sum_add_tsum_nat_add]

#print axioms normalized_full_excess
end EndoConnected
