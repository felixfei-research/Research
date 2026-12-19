import GinibreEdgeCriticalTailCutoff

open MeasureTheory Filter Set
open scoped Topology Real SchwartzMap ContDiff
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3000000

/-- Derivative and weighted-position trace control of each negative physical Hermite mode.
The constant comes from the actual cutoff and is independent of the mode and matrix size. -/
theorem edgeCritical_mode_right_energy (s : ℝ) : ∃ C ≥ (0:ℝ), ∀ n j : ℕ, j < n+1 →
    ∫ v in Ioi s, (deriv (edgeModeReal n j) v)^2 +
        (edgeDen n)⁻¹*v^2*(edgeModeReal n j v)^2 ≤
      C * ∫ v in Ioi (s-1), (edgeModeReal n j v)^2 := by
  obtain ⟨M,hM,hMb⟩ := edgeTailCut_deriv_bounded s
  let B := 2*Real.sqrt 2*|s-1|
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2*(2*M^2+B),by positivity,?_⟩
  intro n j hj
  have hD := (edgeDen_pos n).le
  let f := edgeModeReal n j
  let f₁ := SchwartzMap.derivCLM ℝ f
  let f₂ := SchwartzMap.derivCLM ℝ f₁
  let χ := edgeTailCut s
  let X (v : ℝ) := χ v^2*(f₁ v)^2
  let Y (v : ℝ) := χ v^2*((edgeDen n)⁻¹*v^2)*(f v)^2
  let Z (v : ℝ) := 2*χ v*deriv χ v*f v*f₁ v
  let W (v : ℝ) := χ v^2*f v*f₂ v
  have hχ (v : ℝ) : 0 ≤ χ v ∧ χ v ≤ 1 := edgeTailCut_bounds s v
  have hχC : Continuous χ := (edgeTailCut_contDiff s).continuous
  have hχd : Continuous (deriv χ) := edgeTailCut_deriv_continuous s
  have hiχ {g : ℝ → ℝ} (hg : Integrable g) :
      Integrable (fun v => χ v^2*g v) :=
    edgeTail_integrable_bounded_mul (hχC.pow 2) zero_le_one
      (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(hχ v).1,(hχ v).2]) hg
  have hbχ (v : ℝ) : |2*χ v*deriv χ v| ≤ 2*M := by
    have Hp : 0 ≤ 2*χ v := mul_nonneg (by norm_num) (hχ v).1
    rw [abs_mul,abs_of_nonneg Hp]
    calc
      _ ≤ (2*χ v)*M := mul_le_mul_of_nonneg_left (hMb v) Hp
      _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr (hχ v).2)]
  have hiZ : Integrable Z := by
    have hi := edgeTail_integrable_bounded_mul ((continuous_const.mul hχC).mul hχd)
      (by positivity) hbχ (edgeTail_realSchwartz_mul_integrable f f₁)
    convert hi using 1
    ext v
    unfold Z
    ring
  have hiW : Integrable W := by
    have hi := hiχ (edgeTail_realSchwartz_mul_integrable f f₂)
    convert hi using 1
    ext v
    unfold W
    ring
  have hiX : Integrable X := by
    have hi := hiχ (edgeTail_realSchwartz_mul_integrable f₁ f₁)
    simpa [X,pow_two] using hi
  obtain ⟨g,hg⟩ := edgeTail_schwartzWeight f
  have hiWeight : Integrable (fun v => (edgeDen n)⁻¹*v^2*(f v)^2) := by
    have hi := (edgeTail_realSchwartz_mul_integrable g g).const_mul (edgeDen n)⁻¹
    convert hi using 1
    funext v
    rw [hg]
    ring
  have hiY : Integrable Y := by
    have hi := hiχ hiWeight
    convert hi using 1
    ext v
    unfold Y
    ring
  have hIBP : (∫ v, W v) = -(∫ v, Z v+X v) := by
    let u (v : ℝ) := χ v^2*f v
    let u' (v : ℝ) := 2*χ v*deriv χ v*f v+χ v^2*f₁ v
    have hu (v : ℝ) : HasDerivAt u (u' v) v := by
      have ht := (((edgeTailCut_contDiff s).differentiable (by simp) v).hasDerivAt.pow 2).mul
        ((f.differentiable v).hasDerivAt)
      convert ht using 1 <;> simp [u,u',f₁] <;> ring
    have hv (v : ℝ) : HasDerivAt f₁ (f₂ v) v := (f₁.differentiable v).hasDerivAt
    have iuv : Integrable (u * ⇑f₁) := by
      have hi := hiχ (edgeTail_realSchwartz_mul_integrable f f₁)
      convert hi using 1
      funext v
      change χ v^2*f v*f₁ v = _
      ring
    have hi : Integrable (u'*⇑f₁) := by
      convert hiZ.add hiX using 1
      funext v
      change (2*χ v*deriv χ v*f v+χ v^2*f₁ v)*f₁ v = Z v+X v
      unfold Z X
      ring
    have it : Integrable (u*⇑f₂) := hiW
    have eq := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv it hi iuv
    change (∫ v, W v) = -(∫ v, u' v*f₁ v) at eq
    rw [eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    unfold u' Z X
    ring
  let T (v : ℝ) := (Ioi (s-1)).indicator (fun v => (2*M^2+B)*(f v)^2) v
  have hiT : Integrable T := by
    have h := (edgeTail_realSchwartz_mul_integrable f f).const_mul (2*M^2+B)
    simpa [T,pow_two] using h.indicator measurableSet_Ioi
  have hpt (v : ℝ) : Z v+W v ≥ Y v-X v/2-T v := by
    by_cases hv : v ≤ s-1
    · have hq : χ v = 0 := edgeTailCut_zero hv
      have hno : v ∉ Ioi (s-1) := by simpa using hv
      simp [Z,W,Y,X,T,hq,hno]
    · have hv' : v ∈ Ioi (s-1) := lt_of_not_ge hv
      have hf2 : f₂ v =
          (2*Real.sqrt 2*v+(edgeDen n)⁻¹*v^2-edgeShiftedEigen n j)*f v := by
        have h := edgeCritical_mode_equation n j v
        change -(f₂ v) + _ * f v = _ * f v at h
        linarith
      have hE : edgeShiftedEigen n j < 0 := (edgeShiftedEigen_negative n j).2 hj
      have hV : -B ≤ 2*Real.sqrt 2*v-edgeShiftedEigen n j := by
        have hlow : -|s-1| ≤ v := (neg_abs_le _).trans (le_of_lt hv')
        unfold B
        nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr hlow)]
      have hV' := mul_le_mul_of_nonneg_right hV (mul_nonneg (sq_nonneg (χ v)) (sq_nonneg (f v)))
      have hχsq : χ v^2 ≤ 1 := by nlinarith [(hχ v).1,(hχ v).2]
      have hχsq' := mul_le_mul_of_nonneg_right hχsq (mul_nonneg hB (sq_nonneg (f v)))
      have hd' : (deriv χ v)^2 ≤ M^2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hMb v) 2
        simpa only [sq_abs] using h
      have hder := mul_le_mul_of_nonneg_right hd' (sq_nonneg (f v))
      have hcross := sq_nonneg (χ v*f₁ v+2*deriv χ v*f v)
      unfold Z W X Y T
      rw [hf2,Set.indicator_of_mem hv']
      nlinarith
  have hall := integral_mono ((hiY.sub (hiX.div_const 2)).sub hiT) (hiZ.add hiW) hpt
  change (∫ v, Y v-X v/2-T v) ≤ (∫ v, Z v+W v) at hall
  have hsub₁ := integral_sub (hiY.sub (hiX.div_const 2)) hiT
  have hsub₂ := integral_sub hiY (hiX.div_const 2)
  simp only [Pi.sub_apply] at hsub₁ hsub₂
  rw [integral_add hiZ hiW,hIBP,integral_add hiZ hiX,hsub₁,hsub₂,integral_div] at hall
  have hT : (∫ v, T v) = (2*M^2+B) * ∫ v in Ioi (s-1), (f v)^2 := by
    unfold T
    rw [integral_indicator measurableSet_Ioi,integral_const_mul]
  have hiF : Integrable (fun v => (f₁ v)^2+(edgeDen n)⁻¹*v^2*(f v)^2) := by
    have h := edgeTail_realSchwartz_mul_integrable f₁ f₁
    simpa [pow_two] using h.add hiWeight
  have hcompare : (∫ v in Ioi s, (f₁ v)^2+(edgeDen n)⁻¹*v^2*(f v)^2) ≤
        (∫ v, X v+Y v) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_mono (hiF.indicator measurableSet_Ioi) (hiX.add hiY) ?_
    intro v
    by_cases hv : v ∈ Ioi s
    · rw [Set.indicator_of_mem hv]
      have hq : χ v = 1 := edgeTailCut_one (le_of_lt hv)
      simp [X,Y,hq,mul_assoc]
    · rw [Set.indicator_of_notMem hv]
      unfold X Y
      positivity
  rw [integral_add hiX hiY] at hcompare
  rw [hT] at hall
  have hYnon : 0 ≤ ∫ v, Y v := integral_nonneg (by intro v; unfold Y; positivity)
  change (∫ v in Ioi s, (f₁ v)^2+(edgeDen n)⁻¹*v^2*(f v)^2) ≤ _
  nlinarith only [hall,hcompare,hYnon]

#print axioms edgeCritical_mode_right_energy
end
end GinibreWall
