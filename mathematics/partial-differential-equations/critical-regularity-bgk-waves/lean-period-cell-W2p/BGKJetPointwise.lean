import BGKJetBounds

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology SchwartzMap

theorem scaled_Djets_pointwise (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (v : ℝ) :
    ContinuousAt (fun z : ℝ×ℝ => signedBranchD g z.1 (z.2*v)) (0,1) ∧
    ContinuousAt (fun z : ℝ×ℝ => signedBranchDD g z.1 (z.2*v)) (0,1) := by
  let A := fun z : ℝ×ℝ => (z.2*v)^2/2-z.1
  have A_c : Continuous A := by dsimp [A]; fun_prop
  by_cases h : v=0
  · subst v
    have Ev : ∀ᶠ z in 𝓝 ((0,1):ℝ×ℝ), z ∈ A ⁻¹' Iio (q^2/2) :=
      (isOpen_Iio.preimage A_c).mem_nhds (by norm_num [A]; positivity)
    have E₁ : (fun _ : ℝ×ℝ => (0:ℝ)) =ᶠ[𝓝 (0,1)]
        (fun z => signedBranchD g z.1 (z.2*0)) := Ev.mono fun z hz =>
          (branchD_vanish_near_plateau hq hf (by split_ifs <;> norm_num) (show A z < _ from hz)).1.symm
    have E₂ : (fun _ : ℝ×ℝ => (0:ℝ)) =ᶠ[𝓝 (0,1)]
        (fun z => signedBranchDD g z.1 (z.2*0)) := Ev.mono fun z hz =>
          (branchD_vanish_near_plateau hq hf (by split_ifs <;> norm_num) (show A z < _ from hz)).2.symm
    exact ⟨continuousAt_const.congr E₁,continuousAt_const.congr E₂⟩
  · let s : ℝ := if v<0 then -1 else 1
    let R := fun z => Real.sqrt (2*A z)
    have HR : Continuous R := by dsimp [R]; fun_prop
    have Ah : 0 < A (0,1) := by simp [A]; positivity
    have Rh : R (0,1) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (by norm_num) Ah)).ne'
    have hg₁ := (g.smooth 1).continuous_deriv_one
    have hg₂ := ((g.smooth 2).deriv').continuous_deriv_one
    let D := fun z => deriv g (s*R z)*s/R z
    let DD := fun z => deriv (deriv g) (s*R z)*s^2/(2*A z)-deriv g (s*R z)*s/(R z)^3
    have cD : ContinuousAt D (0,1) := by
      exact ((hg₁.comp (continuous_const.mul HR)).continuousAt.mul continuousAt_const).div HR.continuousAt Rh
    have cDD : ContinuousAt DD (0,1) := by
      exact (((hg₂.comp (continuous_const.mul HR)).continuousAt.mul continuousAt_const).div
        ((continuous_const.mul A_c).continuousAt) (mul_ne_zero (by norm_num) Ah.ne')).sub
        (((hg₁.comp (continuous_const.mul HR)).continuousAt.mul continuousAt_const).div
          (HR.continuousAt.pow 3) (pow_ne_zero _ Rh))
    have N : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,1), 0<z.2 ∧ 0<A z :=
      (continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))).and
      (A_c.continuousAt.eventually (Ioi_mem_nhds Ah))
    have M (z : ℝ×ℝ) (h : 0<z.2) : z.2*v<0 ↔ v<0 :=
      ⟨fun h' => lt_of_not_ge (fun hh => h'.not_ge (mul_nonneg h.le hh)),mul_neg_of_pos_of_neg h⟩
    refine ⟨cD.congr ?_, cDD.congr ?_⟩
    · filter_upwards [N] with z hz
      simp only [D,s,R,A,signedBranchD,branchD,M _ hz.1,if_neg (show ¬(z.2*v)^2/2-z.1 ≤ 0 from hz.2.not_ge)]
    · filter_upwards [N] with z hz
      simp only [DD,s,R,A,signedBranchDD,branchDD,M _ hz.1,if_neg (show ¬(z.2*v)^2/2-z.1 ≤ 0 from hz.2.not_ge)]

end BGKEnergyOrbit
