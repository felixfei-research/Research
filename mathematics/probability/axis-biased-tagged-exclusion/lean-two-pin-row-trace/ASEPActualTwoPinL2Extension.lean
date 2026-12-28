import ASEPActualComplexTwoPinCapacity
open Finset BigOperators Filter Topology ENNReal
namespace ASEPTwoPin
noncomputable section

def cut (h:Finset Site→ℂ) (t:ℝ) (B:Finset Site) : ℂ := ((max (‖h B‖-t) 0:ℝ):ℂ)

theorem cut_norm (h:Finset Site→ℂ) (t:ℝ) (B:Finset Site) : ‖cut h t B‖=max (‖h B‖-t) 0 := by
  rw [cut,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]

theorem softcut_lipschitz (a b t:ℝ) : |max (a-t) 0-max (b-t) 0|≤|a-b| := by
  rcases le_total a b with hab|hba
  · have hm:max (a-t) 0≤max (b-t) 0:=max_le_max (sub_le_sub_right hab _) le_rfl
    rw [abs_of_nonpos (sub_nonpos.mpr hm),abs_of_nonpos (sub_nonpos.mpr hab)]
    by_cases ha:0≤a-t
    · rw [max_eq_left ha,max_eq_left (by linarith : 0≤b-t)]; linarith
    · rw [max_eq_right (le_of_not_ge ha)]
      by_cases hb:0≤b-t
      · rw [max_eq_left hb]; linarith
      · rw [max_eq_right (le_of_not_ge hb)]; linarith
  · have hm:max (b-t) 0≤max (a-t) 0:=max_le_max (sub_le_sub_right hba _) le_rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr hba)]
    by_cases hb:0≤b-t
    · rw [max_eq_left hb,max_eq_left (by linarith : 0≤a-t)]; linarith
    · rw [max_eq_right (le_of_not_ge hb)]
      by_cases ha:0≤a-t
      · rw [max_eq_left ha]; linarith
      · rw [max_eq_right (le_of_not_ge ha)]; linarith

theorem cut_energy (n:ℕ) (h:Finset Site→ℂ) (t:ℝ) :
    complexExchangeEnergy n (cut h t)≤complexExchangeEnergy n h := by
  classical
  unfold complexExchangeEnergy
  apply ENNReal.tsum_le_tsum; intro e
  split_ifs
  · apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    calc
      _ = |max (‖h e.2‖-t) 0-max (‖h (swapSet e.1.1 e.1.2 e.2)‖-t) 0| := by
        unfold cut; rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ |‖h e.2‖-‖h (swapSet e.1.1 e.1.2 e.2)‖| := softcut_lipschitz _ _ _
      _ ≤ _ := abs_norm_sub_norm_le _ _
  · rfl

theorem level_set_finite (h:Finset Site→ℂ) (hl2:Summable (fun B=>‖h B‖^2)) (t:ℝ) (ht:0<t) :
    {B | t<‖h B‖}.Finite := by
  have he : ∀ᶠ B in Filter.cofinite, ‖h B‖^2<t^2 :=
    (tendsto_order.mp hl2.tendsto_cofinite_zero).2 _ (sq_pos_of_pos ht)
  apply (Filter.eventually_cofinite.mp he).subset
  intro B hB
  simp only [Set.mem_setOf_eq,not_lt] at hB ⊢
  exact (sq_le_sq₀ ht.le (norm_nonneg _)).mpr hB.le

theorem cut_pin_bound (n:ℕ) (h:Finset Site→ℂ) (hcard:∀ B,B.card≠n→h B=0)
    (hl2:Summable (fun B=>‖h B‖^2)) (t:ℝ) (ht:0<t) (a b:Site) (hab:a≠b) :
    complexPinMass n (cut h t) a b≤12*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := by
  classical
  let F:=level_set_finite h hl2 t ht
  have hs :∀ B∉F.toFinset,cut h t B=0:=by
    intro B hB
    have hle:‖h B‖≤t:=le_of_not_gt (fun hc=>hB (F.mem_toFinset.mpr hc))
    simp [cut,max_eq_right (sub_nonpos.mpr hle)]
  have hn :∀ B∈F.toFinset,B.card=n:=by
    intro B hB
    by_contra hc
    have hgt:=F.mem_toFinset.mp hB
    change t<‖h B‖ at hgt
    rw [hcard B hc,norm_zero] at hgt
    linarith
  exact (actualComplexTwoPinFiniteSupport n (cut h t) F.toFinset hn hs a b hab).trans
    (mul_le_mul_left' (cut_energy n h t) _)

/-- Full square-summable homogeneous chaos two-pin capacity. No Fourier or closure hypothesis. -/
theorem actualComplexTwoPinL2 (n:ℕ) (h:Finset Site→ℂ)
    (hcard:∀ B,B.card≠n→h B=0) (hl2:Summable (fun B=>‖h B‖^2)) (a b:Site) (hab:a≠b) :
    complexPinMass n h a b≤12*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := by
  classical
  unfold complexPinMass
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le; intro S
  let t : ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ k,0<t k:=fun k=>by unfold t; positivity
  have hterm : ∀ B, Tendsto (fun k=>if B.card=n ∧ a∈B ∧ b∈B then ENNReal.ofReal (‖cut h (t k) B‖^2) else 0) atTop
      (𝓝 (if B.card=n ∧ a∈B ∧ b∈B then ENNReal.ofReal (‖h B‖^2) else 0)) := by
    intro B
    split_ifs
    · have hh : Tendsto (fun k=>max (‖h B‖-t k) 0) atTop (𝓝 ‖h B‖) := by
        simpa [max_eq_left (norm_nonneg _)] using ((tendsto_const_nhds : Tendsto (fun _:ℕ=>‖h B‖) atTop (𝓝 ‖h B‖)).sub ht).max (tendsto_const_nhds : Tendsto (fun _:ℕ=> (0:ℝ)) atTop (𝓝 0))
      simpa [cut_norm] using ENNReal.tendsto_ofReal (hh.pow 2)
    · exact tendsto_const_nhds
  apply le_of_tendsto (tendsto_finset_sum S (fun B _=>hterm B))
  filter_upwards with k
  apply (ENNReal.sum_le_tsum S).trans
  exact cut_pin_bound n h hcard hl2 (t k) (hpos k) a b hab

#print axioms softcut_lipschitz
#print axioms cut_energy
#print axioms level_set_finite
#print axioms actualComplexTwoPinL2
end
end ASEPTwoPin
