import SteklovActualThinAsymptotic

/-!
Index-zero compatible eventual boundedness of the scaled maximum width in near-extremizing
thin convex bodies.  The argument is a real Steklov trial count: if the
scaled maximum is too large, every trimmed cell gets both branches of
the true strip profile and the literal negative-index cap is exceeded.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace SharpSteklov

private theorem stripCountProfile_ge_three_halves {s : ℝ} (hs : 2 ≤ s) :
    (3/2 : ℝ) ≤ stripCountProfile s := by
  have hs0 : 0 < s := (by norm_num : (0 : ℝ) < 2).trans_le hs
  have hs1 : 1 < s := (by norm_num : (1 : ℝ) < 2).trans_le hs
  obtain ⟨hY,hYs⟩ := stripRootOdd_spec hs1
  have hLo : s-1 ≤ stripRootOdd s := by
    have h := oddDisp_le_self_add_one hY
    rw [hYs] at h
    linarith
  have hOdd : (1/2 : ℝ) ≤ stripRootOdd s / s := by
    apply (le_div_iff₀ hs0).2
    linarith
  have hEven : 1 < stripRootEven s / s := by
    rw [stripRootEven_div_eq_coth hs0]
    exact cothReal_gt_one (stripRootEven_spec hs0).1
  unfold stripCountProfile
  rw [add_div]
  linarith

namespace DiameterAlignedBody

theorem actual_thin_scaled_width_eventually_bounded_eventual
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ᶠ n in atTop, 0 < t n)
    (hCap : ∀ᶠ n in atTop, (K n).ActualTrialIndexCap (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d)
    (hFast : ∀ᶠ n : ℕ in atTop, (3/4 : ℝ)*Real.pi*(n : ℝ) ≤ t n) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, (t n/2)*(K n).width x < 208 := by
  let e : ℝ := 1/100
  let m : ℕ := 1000000
  have he : 0 < e := by norm_num [e]
  have he₂ : e < 1/2 := by norm_num [e]
  have hm : m ≠ 0 := by norm_num [m]
  have hMesh : diamMeshStep e m/e^2 ≤ e := by norm_num [diamMeshStep,e,m]
  have hWE := hWidth (e^2/2) (div_pos (sq_pos_of_pos he) (by norm_num))
  have hNE : ∀ᶠ n : ℕ in atTop, 40000000 ≤ n := eventually_ge_atTop _
  filter_upwards [hWE,hFast,hNE,hT,hCap] with n hwn hfn hnn htn hCapn
  intro x hx
  by_contra hBad
  obtain ⟨q,_,hQ,hMax,hLo,_,_⟩ := (K n).width_trimmed_positive_and_lip e he
  have hMaxScale : (208 : ℝ) ≤ (t n/2)*(K n).width q :=
    (le_of_not_gt hBad).trans
      (mul_le_mul_of_nonneg_left (hMax x hx) (div_nonneg htn.le (by norm_num)))
  have hSlab (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 2*(K n).width z/e ≤ e := by
    apply (div_le_iff₀ he).2
    exact (mul_le_mul_of_nonneg_left (hwn z hz) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  obtain ⟨W,hFin,hCells,_,hAdmiss,hNeg,hAE⟩ :=
    (K n).actual_convex_uniform_mesh_D_count he he₂ hm he.le he₂.le htn hMesh hSlab
  have hIndex : (Module.finrank ℝ W : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hCapn W hFin hAdmiss hNeg hAE
  have hLarge (i : Fin m) :
      (2 : ℝ) ≤ (t n/(1+4*e))*(K n).cellHalf (diamMeshMid e i) := by
    have hc : diamMeshMid e i ∈ Icc e (1-e) :=
      (diamMesh_fields he₂ hm i).2.2.2.1
    have hW := mul_le_mul_of_nonneg_left (hLo _ hc) (show 0 ≤ t n/(2*(1+4*e)) from
      div_nonneg htn.le (by norm_num [e]))
    have heL : (t n/(2*(1+4*e)))*(e*(K n).width q) = ((t n/2)*(K n).width q)/104 := by
      dsimp only [e]
      ring
    have heR : (t n/(2*(1+4*e)))*(K n).width (diamMeshMid e i) =
        (t n/(1+4*e))*(K n).cellHalf (diamMeshMid e i) := by
      unfold cellHalf
      dsimp only [e]
      ring
    rw [heL,heR] at hW
    refine ((le_div_iff₀ (by norm_num : (0 : ℝ)<104)).2 ?_).trans hW
    simpa only [show (2 : ℝ)*104=208 by norm_num] using hMaxScale
  let A := diamMeshStep e m*(t n/(1+4*e))/Real.pi
  have hA : 0 ≤ A :=
    div_nonneg (mul_nonneg (diamMeshStep_positive he₂ hm).le
      (div_nonneg htn.le (by norm_num [e]))) Real.pi_pos.le
  have hSum : (∑ _i : Fin m, (A*(3/2 : ℝ)-2)) = (147/104 : ℝ)*(t n/Real.pi)-2*(m : ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [A,diamMeshStep,e,m]
    field_simp [Real.pi_ne_zero] <;> ring
  have hMeshLow : (147/104 : ℝ)*(t n/Real.pi)-2*(m : ℝ) ≤ (n : ℝ) := by
    rw [← hSum]
    refine ((Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      sub_le_sub_right (mul_le_mul_of_nonneg_left (stripCountProfile_ge_three_halves (hLarge i)) hA) 2)).trans
        hCells).trans hIndex
  have hTime : (3/4 : ℝ)*(n : ℝ) ≤ t n/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    have hOrder : (3/4 : ℝ)*(n : ℝ)*Real.pi = (3/4 : ℝ)*Real.pi*(n : ℝ) := by ring
    rw [hOrder]
    exact hfn
  have hTime' := mul_le_mul_of_nonneg_left hTime (by norm_num : (0 : ℝ) ≤ 147/104)
  have hBase : (441/416 : ℝ)*(n : ℝ)-2*(m : ℝ) ≤ (n : ℝ) := by
    calc
      _ = (147/104 : ℝ)*((3/4 : ℝ)*(n : ℝ))-2*(m : ℝ) := by ring
      _ ≤ _ := sub_le_sub_right hTime' _
      _ ≤ _ := hMeshLow
  have hGap : (25/416 : ℝ)*(n : ℝ) ≤ 2*(m : ℝ) := by
    have h := sub_le_sub_right hBase (n : ℝ)
    have heq : (441/416 : ℝ)*(n : ℝ)-2*(m : ℝ)-(n : ℝ) =
        (25/416 : ℝ)*(n : ℝ)-2*(m : ℝ) := by ring
    rw [heq,sub_self] at h
    exact sub_nonpos.mp h
  have hnnR : (40000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnn
  have hFalse := (mul_le_mul_of_nonneg_left hnnR (by norm_num : (0 : ℝ) ≤ 25/416)).trans hGap
  norm_num [m] at hFalse

theorem actual_thin_scaled_width_eventually_bounded_of_extremizing_eventual
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ᶠ n in atTop, 0 < t n)
    (hCap : ∀ᶠ n in atTop, (K n).ActualTrialIndexCap (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d)
    (hRate : Tendsto (fun n : ℕ => t n/(n : ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, (t n/2)*(K n).width x < 208 := by
  apply actual_thin_scaled_width_eventually_bounded_eventual K t hT hCap hWidth
  have hRateLo : (3/4 : ℝ)*Real.pi < Real.pi/stripAlpha := by
    apply (lt_div_iff₀ stripAlpha_positive).2
    calc
      _ < ((3/4 : ℝ)*Real.pi)*(5/4) :=
        mul_lt_mul_of_pos_left stripAlpha_lt_five_fourths (mul_pos (by norm_num) Real.pi_pos)
      _ = (15/16 : ℝ)*Real.pi := by ring
      _ < _ := by
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right (by norm_num : (15/16 : ℝ) < 1) Real.pi_pos
  have hE : ∀ᶠ n : ℕ in atTop, (3/4 : ℝ)*Real.pi < t n/(n : ℝ) :=
    hRate.eventually (Ioi_mem_nhds hRateLo)
  filter_upwards [hE,eventually_ge_atTop (1 : ℕ)] with n h hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  exact ((lt_div_iff₀ hnR).mp h).le

#print axioms actual_thin_scaled_width_eventually_bounded_of_extremizing_eventual

#print axioms actual_thin_scaled_width_eventually_bounded_eventual

end DiameterAlignedBody
end SharpSteklov
