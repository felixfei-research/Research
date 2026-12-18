import GinibreGramSpectrum
import Mathlib.Topology.ContinuousMap.Weierstrass

open Matrix Set MeasureTheory Filter
open scoped Topology BigOperators Polynomial Matrix.Norms.L2Operator ComplexOrder

namespace GinibreWall

noncomputable def trueDiskRealGram (a L t θ : ℝ) : ℝ :=
  ∫ u in 0..L, Real.exp (-2*(a-(diskSymbol t θ).im)*u)

theorem trueDiskGram_real (a L t θ : ℝ) :
    trueDiskGram a L t θ = (trueDiskRealGram a L t θ : ℂ) := by
  rw [trueDiskGram,trueDiskRealGram]
  simp only [intervalIntegral,Complex.ofReal_sub,← integral_complex_ofReal]
  congr 1 <;> (apply integral_congr_ae; filter_upwards with u)
  all_goals
    let z := (-(u:ℂ)*Complex.I)*diskSymbol t θ
    change (Real.exp (-2*a*u):ℂ) * (star (Complex.exp z)*Complex.exp z) = _
    have he : star (Complex.exp z)*Complex.exp z = ((Real.exp (2*z.re):ℝ):ℂ) := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h : (starRingEnd ℂ) z + z = ((2*z.re:ℝ):ℂ) := by apply Complex.ext <;> simp <;> ring
      rw [h,Complex.ofReal_exp]
    rw [he,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    dsimp [z]
    simp [Complex.mul_re,Complex.mul_im]
    ring

theorem trueDiskRealGram_range (a L t θ : ℝ) (ha : 0 ≤ a) (hL : 1 ≤ L)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    trueDiskRealGram a L t θ ∈ Icc (lowerGramConstant a) (Real.exp (L*Real.sqrt 2)^2 * L) := by
  have hd := diskSymbol_norm t θ ht ht1
  have hi : |(diskSymbol t θ).im| ≤ Real.sqrt 2 := (Complex.abs_im_le_norm _).trans hd
  have hia := abs_le.mp hi
  constructor
  · unfold trueDiskRealGram
    have hcont : Continuous (fun u : ℝ => Real.exp (-2*(a-(diskSymbol t θ).im)*u)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (0:ℝ) 1) (hcont.intervalIntegrable (1:ℝ) L)]
    have hp : 0 ≤ ∫ u in (1:ℝ)..L, Real.exp (-2*(a-(diskSymbol t θ).im)*u) :=
      intervalIntegral.integral_nonneg_of_forall hL (fun u => Real.exp_nonneg _)
    have hl : lowerGramConstant a ≤ ∫ u in (0:ℝ)..1, Real.exp (-2*(a-(diskSymbol t θ).im)*u) := by
      have hm := intervalIntegral.integral_mono_on (f := fun _ : ℝ => lowerGramConstant a) zero_le_one intervalIntegrable_const
        (hcont.intervalIntegrable (μ := volume) _ _) (fun u hu => by
          change lowerGramConstant a ≤ _
          unfold lowerGramConstant
          apply Real.exp_le_exp.mpr
          have hAu : a*u ≤ a := by nlinarith [ha,hu.2]
          have hI : -(Real.sqrt 2) ≤ (diskSymbol t θ).im * u := by
            calc
              _ ≤ -(Real.sqrt 2)*u := by nlinarith [hu.2,Real.sqrt_nonneg 2]
              _ ≤ _ := mul_le_mul_of_nonneg_right hia.1 hu.1
          linarith)
      simpa using hm
    linarith
  · have hh := (true_and_tayDiskGram_bounded 0 a L t θ ha (zero_le_one.trans hL) ht ht1).1
    rw [trueDiskGram_real,Complex.norm_real,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh

theorem continuous_trueDiskRealGram (a L : ℝ) :
    Continuous (Function.uncurry (trueDiskRealGram a L)) := by
  have h := Complex.continuous_re.comp (continuous_trueDiskGram a L)
  change Continuous (fun p : ℝ × ℝ => (trueDiskGram a L p.1 p.2).re) at h
  simpa only [Function.uncurry, trueDiskGram_real,Complex.ofReal_re] using h

theorem trueGram_eig_upper (n : ℕ) (hn : 0 < n) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (i : Fin n) :
    (trueGramInt_hermitian n a L).eigenvalues i ≤ Real.exp (L*Real.sqrt 2)^2 * L := by
  let X := trueGramInt n a L
  let hh := trueGramInt_hermitian n a L
  let x := hh.eigenvectorBasis i
  have h := X.l2_opNorm_mulVec x
  change ‖(EuclideanSpace.equiv (Fin n) ℂ).symm
    (trueGramInt n a L *ᵥ WithLp.ofLp (hh.eigenvectorBasis i))‖ ≤ ‖X‖ * ‖x‖ at h
  rw [hh.mulVec_eigenvectorBasis i] at h
  change ‖((hh.eigenvalues i:ℝ):ℂ) • x‖ ≤ ‖X‖ * ‖x‖ at h
  have hnorm : ‖x‖ = 1 := hh.eigenvectorBasis.orthonormal.1 i
  rw [norm_smul,hnorm,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (true_and_taylor_gram_bounded n 0 hn a L ha hL).1)


theorem diskMean_finite_linear {ι : Type*} {s : Finset ι} (a : ι → ℂ) (F : ι → ℝ → ℝ → ℂ)
    (hF : ∀ j, Continuous (Function.uncurry (F j))) :
    diskMean (fun t θ => ∑ j ∈ s, a j * F j t θ) = ∑ j ∈ s, a j * diskMean (F j) := by
  have hθ (j : ι) (t : ℝ) : IntervalIntegrable (fun θ => a j * F j t θ) volume 0 (2*Real.pi) :=
    (continuous_const.mul ((hF j).comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have ht (j : ι) : IntervalIntegrable (fun t => ((2*Real.pi:ℝ):ℂ)⁻¹ *
      (∫ θ in (0:ℝ)..2*Real.pi, a j * F j t θ)) volume 0 1 := by
    simp_rw [intervalIntegral.integral_const_mul]
    exact (continuous_const.mul (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hF j) _ _))).intervalIntegrable _ _
  have hs (t : ℝ) : (∫ θ in (0:ℝ)..(2*Real.pi), ∑ j ∈ s, a j * F j t θ) =
      ∑ j ∈ s, ∫ θ in (0:ℝ)..(2*Real.pi), a j * F j t θ :=
    intervalIntegral.integral_finset_sum (fun j _ => hθ j t)
  unfold diskMean
  simp_rw [hs,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum (fun j _ => ht j)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [intervalIntegral.integral_const_mul,mul_left_comm ((↑(2*Real.pi):ℂ)⁻¹) (a j)]

theorem disk_log_continuousOn (a L : ℝ) (ha : 0 ≤ a) (hL : 1 ≤ L)
    (D : ℝ) (hD : D = Real.exp (L*Real.sqrt 2)^2 * L) :
    ContinuousOn Real.log (Icc (lowerGramConstant a) D) :=
  Real.continuousOn_log.mono (fun x hx => ne_of_gt ((Real.exp_pos _).trans_le hx.1))

theorem finite_logDet_limit (a L : ℝ) (ha : 0 ≤ a) (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ => Real.log ‖(trueGramInt n a L).det‖ / (n:ℝ)) atTop
      (𝓝 ((diskMean (fun t θ => (Real.log (trueDiskRealGram a L t θ):ℂ))).re)) := by
  let c := lowerGramConstant a
  let D := Real.exp (L*Real.sqrt 2)^2 * L
  let M : ℕ → ℝ := fun n => Real.log ‖(trueGramInt n a L).det‖ / (n:ℝ)
  let f : ℝ → ℝ → ℂ := fun t θ => (Real.log (trueDiskRealGram a L t θ):ℂ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn c D Real.log
    (disk_log_continuousOn a L ha hL D rfl) (ε/3) (by positivity)
  let d := P.natDegree+1
  have hPe (x : ℝ) : P.eval x = ∑ k ∈ Finset.range d, P.coeff k * x^k := by
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree) x
  let g : ℝ → ℝ → ℂ := fun t θ => ((P.eval (trueDiskRealGram a L t θ):ℝ):ℂ)
  let N : ℕ → ℝ := fun n =>
    (∑ k ∈ Finset.range d, P.coeff k * (trueGramInt n a L ^ k).trace.re) / (n:ℝ)
  have hN : Tendsto N atTop (𝓝 (diskMean g).re) := by
    have hterm (k : ℕ) := (Complex.continuous_re.tendsto _).comp
      (trueGram_power_trace_disk k a L ha (zero_le_one.trans hL))
    have htermR (k : ℕ) : Tendsto (fun n : ℕ => (trueGramInt n a L ^ k).trace.re/(n:ℝ)) atTop
      (𝓝 (diskMean (fun t θ => trueDiskGram a L t θ ^ k)).re) := by
      convert hterm k using 1
      funext n
      change _ = ((trueGramInt n a L ^ k).trace / (n:ℂ)).re
      have hn : (((n:ℝ)⁻¹:ℝ):ℂ) = ((n:ℂ)⁻¹) := by push_cast; rfl
      rw [div_eq_mul_inv,div_eq_mul_inv,← hn,Complex.mul_re]
      simp
    have hs := tendsto_finset_sum (Finset.range d) (fun k _ => (htermR k).const_mul (P.coeff k))
    have hfe (t θ : ℝ) : g t θ =
        ∑ k ∈ Finset.range d, (P.coeff k:ℂ) * trueDiskGram a L t θ ^ k := by
      simp_rw [g,hPe,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,trueDiskGram_real]
    have hm : diskMean g = ∑ k ∈ Finset.range d,
        (P.coeff k:ℂ) * diskMean (fun t θ => trueDiskGram a L t θ ^ k) := by
      rw [show g = _ from funext (fun t => funext (hfe t))]
      exact diskMean_finite_linear _ _ (fun k => (continuous_trueDiskGram a L).pow k)
    rw [hm,Complex.re_sum]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    convert hs using 1
    funext n
    dsimp [N]
    simp_rw [Finset.sum_div,mul_div_assoc]
  have hMN (n : ℕ) (hn : 0 < n) : |M n - N n| ≤ ε/3 := by
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let hx := trueGramInt_posDef n hn a L ha hL
    have hE : ∀ i : Fin n, |Real.log (hx.isHermitian.eigenvalues i) -
        ∑ k ∈ Finset.range d, P.coeff k * (hx.isHermitian.eigenvalues i)^k| ≤ ε/3 := by
      intro i
      rw [← hPe, abs_sub_comm]
      apply (hP _ ⟨?_,?_⟩).le
      · exact trueGramInt_eigenvalue_lower n hn a L ha hL i
      · exact trueGram_eig_upper n hn a L ha (zero_le_one.trans hL) i
    simpa [M,N] using normalized_logDet_power_approx hx d P.coeff (ε/3) hE
  have hlog_on : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*Real.pi)) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    apply Real.continuousOn_log.comp (continuous_trueDiskRealGram a L).continuousOn
    intro x hx
    exact ne_of_gt ((Real.exp_pos _).trans_le
      (trueDiskRealGram_range a L x.1 x.2 ha hL hx.1.1 hx.1.2).1)
  -- Extend log continuously to the whole plane by clipping below the common positive endpoint.
  let f₀ : ℝ → ℝ → ℂ := fun t θ => (Real.log (max c (trueDiskRealGram a L t θ)):ℂ)
  have hf₀ : Continuous (Function.uncurry f₀) := by
    apply Complex.continuous_ofReal.comp
    apply Continuous.log ((continuous_const).max (continuous_trueDiskRealGram a L))
    intro x
    exact ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _))
  have hfEq : diskMean f₀ = diskMean f := by
    unfold diskMean
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, f₀ t θ) =
      ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, f t θ)
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp [f₀,f]
    rw [max_eq_right (trueDiskRealGram_range a L t θ ha hL ht.1 ht.2).1]
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (Complex.ofReal ∘ (fun x => P.eval x) ∘ Function.uncurry (trueDiskRealGram a L))
    exact Complex.continuous_ofReal.comp (P.continuous.comp (continuous_trueDiskRealGram a L))
  have hDlog : ‖diskMean f - diskMean g‖ ≤ ε/3 := by
    rw [← hfEq, ← diskMean_sub hf₀ hg]
    apply diskMean_norm_le
    intro t ht θ hθ
    dsimp [f₀,g]
    have hr := trueDiskRealGram_range a L t θ ha hL ht.1.le ht.2
    rw [max_eq_right hr.1, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (hP _ hr).le
  have hDlogRe : |(diskMean f).re - (diskMean g).re| ≤ ε/3 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hDlog
  have hh := (Metric.tendsto_nhds.mp hN) (ε/3) (by positivity)
  filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with n hn hn1
  rw [Real.dist_eq] at hn ⊢
  have hA := hMN n (by omega)
  calc
    |M n - (diskMean f).re| ≤ |M n - N n| + |N n - (diskMean g).re| +
        |(diskMean g).re - (diskMean f).re| := by
      rw [show M n-(diskMean f).re = (M n-N n + (N n-(diskMean g).re)) +
        ((diskMean g).re-(diskMean f).re) by ring]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ < _ := by rw [abs_sub_comm (diskMean g).re]; linarith

#print axioms finite_logDet_limit
end GinibreWall
