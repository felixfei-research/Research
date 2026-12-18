import NashPhysical

noncomputable section
namespace NishimoriOrder
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators ENNReal NNReal Topology

def scaleIndex (n : ℕ) : ℕ := if h : 0<n then Classical.choose (scale_exists h) else 0

theorem scaleIndex_spec {n : ℕ} (hn : 0<n) :
    length (scaleIndex n)≤n ∧ n<length (scaleIndex n+1) := by
  rw [scaleIndex,dif_pos hn]
  exact Classical.choose_spec (scale_exists hn)

theorem scaleIndex_tendsto : Tendsto scaleIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (length k)] with n hn
  have hn0 := lt_of_lt_of_le (length_pos _) hn
  have H := (scaleIndex_spec hn0).2
  by_contra! h
  have H' := length_strict.monotone (show scaleIndex n+1≤k by omega)
  omega

theorem slack_tendsto : Tendsto slack atTop (𝓝 0) := by
  have N : Tendsto (fun k : ℕ => -(k:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have X := Real.tendsto_exp_atBot.comp N
  have Y : Tendsto (fun k : ℕ => (3/2:ℝ)*Real.exp (-(k:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using X.const_mul (3/2:ℝ)
  apply squeeze_zero (fun k => by unfold slack badProb; positivity) _ Y
  intro k
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
  have H₁ : -((k:ℝ)+1)^2 ≤ -(k:ℝ) := by nlinarith [sq_nonneg (k:ℝ)]
  have H₂ : -10*(((k+1:ℕ):ℝ)+1)^2 ≤ -(k:ℝ) := by push_cast; nlinarith [sq_nonneg (k:ℝ)]
  have P := Real.exp_le_exp.mpr H₁
  have Q := Real.exp_le_exp.mpr H₂
  unfold slack badProb
  linarith

theorem physicalOrder_abs_le (n : ℕ) (α β : ℝ) : |physicalOrder n α β|≤1 := by
  by_cases hn : 0<n
  · have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    unfold physicalOrder
    rw [abs_div,abs_of_pos (sq_pos_of_pos hn')]
    apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ i : Fin n, |∑ j : Fin n, ∫ y, physicalGibbs β y i j ∂physicalLaw n α β| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have H := norm_integral_le_of_norm_le_const (μ:=physicalLaw n α β) (f:=fun y => physicalGibbs β y i j) (C:=1)
          (Filter.Eventually.of_forall fun y : LocalEdge n → ℝ => by
            rw [Real.norm_eq_abs]
            exact gibbsPair_abs_le_one edgeLeft edgeRight _ y i j)
        simpa [Real.norm_eq_abs,measureReal_univ_eq_one] using H
      _ = (n:ℝ)^2 := by simp [pow_two,nsmul_eq_mul]
  · have E : n=0 := by omega
    simp [E,physicalOrder]

/-- The printed free-volume Gaussian Nishimori order bound (Theorem 1). -/
theorem nishimori_free_volume_order (α : ℝ) (h₁ : 1<α) (h₂ : α<2) :
    ∃ β₀ : ℝ, 0<β₀ ∧ ∀ β≥β₀,
      ((((1-2/32:ℝ)^2)/4)^2) ≤ Filter.liminf (fun n : ℕ => physicalOrder n α β) atTop := by
  have ha : 0≤α := by linarith
  obtain ⟨β₀,hβ₀,hTemp⟩ := finite_all_scales_temperature (c:=1) ha h₂ one_pos
  refine ⟨β₀,hβ₀,?_⟩
  intro β hβ
  have hT (k : ℕ) : neededTailLog k ≤ β^2*edgeScale α k := by simpa using hTemp β hβ k
  have hS : Tendsto (fun n => slack (scaleIndex n)) atTop (𝓝 0) := slack_tendsto.comp scaleIndex_tendsto
  have hL : Tendsto (fun n => (targetOverlap*(1-slack (scaleIndex n)))^2) atTop (𝓝 (targetOverlap^2)) := by
    have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have H := ((hOne.sub hS).const_mul targetOverlap).pow 2
    simpa using H
  have B₁ : atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ => physicalOrder n α β) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (physicalOrder_abs_le n α β)).2)
  have B₂ : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => physicalOrder n α β) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (abs_le.mp (physicalOrder_abs_le n α β)).1)
  change targetOverlap^2 ≤ Filter.liminf _ _
  apply (le_liminf_iff B₁.isCoboundedUnder_ge B₂).2
  intro q hq
  filter_upwards [eventually_gt_atTop (0:ℕ), hS.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      hL.eventually (lt_mem_nhds hq)] with n hn hsmall hq'
  obtain ⟨est,hm,he⟩ := actual_volume_overlap ha (hβ₀.le.trans hβ) hT n (scaleIndex n) hn
    (scaleIndex_spec hn).1 (scaleIndex_spec hn).2
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have H : 0 ≤ targetOverlap*(1-slack (scaleIndex n)) :=
    mul_nonneg (by norm_num [targetOverlap]) (sub_nonneg.mpr hsmall.le)
  have R := pow_le_pow_left₀ H he 2
  rw [physical_average_eq α β n hn]
  exact hq'.trans_le (R.trans (actual_overlap_transfer edgeLeft edgeRight (standardMean α β) est hm))

#print axioms nishimori_free_volume_order
end NishimoriOrder
