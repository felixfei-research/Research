import GinibreBulkOscillatorCore
import GinibreBulkMultipliers

open MeasureTheory Filter Set
open scoped SchwartzMap FourierTransform ENNReal Topology Real InnerProductSpace ContDiff

namespace GinibreWall

noncomputable def bulkOscEigen (N : ℝ) (k : ℕ) : ℝ := (2*(k:ℝ)+1)/N

noncomputable def bulkEnergy (y₀ p : ℝ) : ℝ := (2 * π * p)^2 + y₀^2

lemma bulkFiniteCoeff_bound (N : ℝ) (hN : 0 < N) (k : ℕ) :
    ‖(((1 + bulkOscEigen N k)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  have h : 0 ≤ bulkOscEigen N k := by unfold bulkOscEigen; positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

lemma bulkLimitCoeff_bound (y₀ p : ℝ) :
    ‖(((1 + bulkEnergy y₀ p)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  have h : 0 ≤ bulkEnergy y₀ p := by unfold bulkEnergy; positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

lemma bulkLimitCoeff_meas (y₀ : ℝ) : Measurable (fun p => (((1 + bulkEnergy y₀ p)⁻¹ : ℝ) : ℂ)) := by
  unfold bulkEnergy
  fun_prop

noncomputable def bulkResolventFinite (N : ℝ) (hN : 0 < N) (y₀ : ℝ) : BulkL2 →L[ℂ] BulkL2 :=
  let B := (bulkPhysicalBasis N hN y₀).repr
  B.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkSeqMul (fun k => (((1 + bulkOscEigen N k)⁻¹ : ℝ) : ℂ))
      (bulkFiniteCoeff_bound N hN)).comp B.toContinuousLinearEquiv.toContinuousLinearMap)

noncomputable def bulkResolventLimit (y₀ : ℝ) : BulkL2 →L[ℂ] BulkL2 :=
  let F := bulkFourierL2Unitary
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((bulkLpMul (fun p => (((1 + bulkEnergy y₀ p)⁻¹ : ℝ) : ℂ))
      (bulkLimitCoeff_meas y₀) (bulkLimitCoeff_bound y₀)).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

theorem bulkResolventFinite_contracts (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (v : BulkL2) :
    ‖bulkResolventFinite N hN y₀ v‖ ≤ ‖v‖ := by
  unfold bulkResolventFinite
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]
  exact (bulkSeqMul_contraction _ (bulkFiniteCoeff_bound N hN) _).trans (le_of_eq (LinearIsometryEquiv.norm_map _ _))

theorem bulkResolventLimit_contracts (y₀ : ℝ) (v : BulkL2) :
    ‖bulkResolventLimit y₀ v‖ ≤ ‖v‖ := by
  unfold bulkResolventLimit
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]
  exact (bulkLpMul_contraction _ (bulkLimitCoeff_meas y₀) (bulkLimitCoeff_bound y₀) _).trans (le_of_eq (LinearIsometryEquiv.norm_map _ _))

theorem bulkResolventFinite_core (N : ℝ) (hN : 0 < N) (y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    bulkResolventFinite N hN y₀ (bulkSchwartzLp (bulkOscillatorSchwartz N y₀ f + f)) =
      bulkSchwartzLp f := by
  let B := (bulkPhysicalBasis N hN y₀).repr
  apply B.injective
  ext k
  unfold bulkResolventFinite
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  change B (B.symm _) k = _
  rw [B.apply_symm_apply]
  change (((1 + bulkOscEigen N k)⁻¹ : ℝ) : ℂ) *
      B (bulkSchwartzLp (bulkOscillatorSchwartz N y₀ f + f)) k = _
  rw [map_add, map_add]
  change ((↑((1 + bulkOscEigen N k)⁻¹) : ℂ) *
    ((bulkPhysicalBasis N hN y₀).repr (bulkSchwartzLp (bulkOscillatorSchwartz N y₀ f)) k + B (bulkSchwartzLp f) k)) = _
  rw [bulkOscillator_actual_coeff N hN y₀ k f]
  unfold bulkOscEigen
  have hh : (1+ (2*(k:ℝ)+1)/N : ℝ) ≠ 0 := by positivity
  have hh' : (1+ (2*(k:ℂ)+1)/(N:ℂ) : ℂ) ≠ 0 := by exact_mod_cast hh
  push_cast
  change (1 + (2*(k:ℂ)+1)/(N:ℂ))⁻¹ *
      (((2*(k:ℂ)+1)/(N:ℂ))*B (bulkSchwartzLp f) k + B (bulkSchwartzLp f) k) = _
  let lam := (2*(k:ℂ)+1)/(N:ℂ)
  let z := B (bulkSchwartzLp f) k
  change (1 + lam)⁻¹ * (lam*z + z) = z
  rw [show lam*z + z = (1+lam)*z by ring, ← mul_assoc, inv_mul_cancel₀ hh', one_mul]

lemma bulkSchwartzFourier_deriv (f : 𝓢(ℝ, ℂ)) (p : ℝ) :
    bulkSchwartzFourier (bulkD f) p =
      ((2 : ℂ)*Real.pi*Complex.I*p) * bulkSchwartzFourier f p := by
  change 𝓕 (deriv f) p = ((2 : ℂ)*Real.pi*Complex.I*p) * 𝓕 f p
  rw [Real.fourierIntegral_deriv f.integrable f.differentiable
    (show Integrable (deriv f) from (bulkD f).integrable)]
  rfl

theorem bulkSchwartzFourier_energy (f : 𝓢(ℝ, ℂ)) (y₀ p : ℝ) :
    bulkSchwartzFourier (bulkOscillatorSchwartz 0 y₀ f + f) p =
      ((1 + bulkEnergy y₀ p : ℝ) : ℂ) * bulkSchwartzFourier f p := by
  have hx : bulkOscillatorSchwartz 0 y₀ f + f =
      -bulkD (bulkD f) + (y₀^2 : ℝ) • f + f := by simp [bulkOscillatorSchwartz]
  rw [hx]
  have hscalar : (y₀^2 : ℝ) • f = ((y₀^2 : ℝ) : ℂ) • f := by
    ext x
    simp [Complex.real_smul]
  rw [hscalar, map_add,map_add,map_neg,map_smul]
  simp only [SchwartzMap.add_apply, SchwartzMap.neg_apply, SchwartzMap.smul_apply, smul_eq_mul,
    bulkSchwartzFourier_deriv]
  unfold bulkEnergy
  push_cast
  have hi : Complex.I^2 = -(1 : ℂ) := Complex.I_sq
  linear_combination -((2:ℂ) * Real.pi * p)^2 * bulkSchwartzFourier f p * hi

theorem bulkResolventLimit_core (y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    bulkResolventLimit y₀ (bulkSchwartzLp (bulkOscillatorSchwartz 0 y₀ f + f)) =
      bulkSchwartzLp f := by
  let F := bulkFourierL2Unitary
  apply F.injective
  unfold bulkResolventLimit
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  change F (F.symm _) = F _
  rw [F.apply_symm_apply]
  change bulkLpMulLM _ (bulkLimitCoeff_meas y₀) (bulkLimitCoeff_bound y₀) (bulkFourierL2 (bulkSchwartzLp _)) = bulkFourierL2 (bulkSchwartzLp f)
  rw [bulkFourierL2_schwartz, bulkFourierL2_schwartz]
  apply Lp.ext
  filter_upwards [bulkLpMulLM_ae _ (bulkLimitCoeff_meas y₀) (bulkLimitCoeff_bound y₀)
      (bulkSchwartzLp (bulkSchwartzFourier (bulkOscillatorSchwartz 0 y₀ f + f))),
    SchwartzMap.coeFn_toLp (bulkSchwartzFourier (bulkOscillatorSchwartz 0 y₀ f + f)) 2 volume,
    SchwartzMap.coeFn_toLp (bulkSchwartzFourier f) 2 volume] with p hp hq hr
  rw [hp]
  change bulkSchwartzLp _ p = _ at hq
  change bulkSchwartzLp _ p = _ at hr
  rw [hq, hr, bulkSchwartzFourier_energy f y₀ p]
  have hs : ((1 + bulkEnergy y₀ p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (1 + bulkEnergy y₀ p : ℝ) ≠ 0 by unfold bulkEnergy; positivity)
  rw [Complex.ofReal_inv]
  change ((↑(1 + bulkEnergy y₀ p) : ℂ)⁻¹ *
    (↑(1 + bulkEnergy y₀ p) * bulkSchwartzFourier f p)) = _
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

theorem bulkSchwartz_compactLp_dense :
    Dense {v : BulkL2 | ∃ f : 𝓢(ℝ, ℂ), HasCompactSupport (⇑f) ∧ bulkSchwartzLp f = v} := by
  intro f
  rw [EMetric.mem_closure_iff]
  intro ε hε
  let d : ℝ≥0∞ := min 1 (ε/3)
  have hd : 0 < d := lt_min (by norm_num) (ENNReal.div_pos hε.ne' (by norm_num))
  obtain ⟨g, hgc, hfg, hcont, hmg⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hd.ne'
  obtain ⟨p, hp, hgp⟩ := bulk_smooth_compact_eLp_approx g hcont hgc d hd.ne'
  refine ⟨bulkSchwartzLp p, ⟨p, hp, rfl⟩, ?_⟩
  have h1 : edist f (hmg.toLp g) ≤ d := by
    have h1 := Lp.edist_toLp_toLp f g (Lp.memLp f) hmg
    simpa only [Lp.toLp_coeFn] using (h1.le.trans hfg)
  have h2 : edist (hmg.toLp g) (bulkSchwartzLp p) ≤ d := by
    exact (Lp.edist_toLp_toLp g p hmg (p.memLp 2 volume)).le.trans hgp
  calc
    edist f (bulkSchwartzLp p) ≤ edist f (hmg.toLp g) + edist (hmg.toLp g) (bulkSchwartzLp p) :=
      edist_triangle _ _ _
    _ ≤ d+d := add_le_add h1 h2
    _ < ε := by
      rcases eq_or_ne ε ⊤ with h | h
      · rw [h]
        exact ENNReal.add_lt_top.2 ⟨(min_le_left _ _).trans_lt ENNReal.one_lt_top,
          (min_le_left _ _).trans_lt ENNReal.one_lt_top⟩
      · have hfin : d + d ≠ ⊤ := ENNReal.add_ne_top.2
          ⟨ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top),
            ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top)⟩
        apply (ENNReal.toReal_lt_toReal hfin h).mp
        rw [ENNReal.toReal_add (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))
          (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))]
        have hdε := ENNReal.toReal_mono (ENNReal.div_ne_top h (by norm_num)) (min_le_right 1 (ε/3))
        rw [ENNReal.toReal_div] at hdε
        have hp := ENNReal.toReal_pos hε.ne' h
        norm_num at hdε
        linarith

lemma bulkLimitGraph_range_dense (y₀ : ℝ) :
    DenseRange (fun f : 𝓢(ℝ, ℂ) => bulkSchwartzLp (bulkOscillatorSchwartz 0 y₀ f + f)) := by
  let F := bulkFourierL2Unitary
  let E := fun f : 𝓢(ℝ, ℂ) => bulkSchwartzLp (bulkOscillatorSchwartz 0 y₀ f + f)
  let S := {v : BulkL2 | ∃ f : 𝓢(ℝ, ℂ), HasCompactSupport (⇑f) ∧ bulkSchwartzLp f = v}
  have hS : Dense S := bulkSchwartz_compactLp_dense
  have hI : F.symm '' S ⊆ range E := by
    rintro v ⟨w, ⟨g, hg, rfl⟩, rfl⟩
    let h : ℝ → ℂ := fun p => (((1 + bulkEnergy y₀ p)⁻¹ : ℝ) : ℂ) * g p
    have hDen (p : ℝ) : (1 + bulkEnergy y₀ p) ≠ 0 := by unfold bulkEnergy; positivity
    have hc : ContDiff ℝ ∞ h := by
      unfold h bulkEnergy
      have ht : ContDiff ℝ ∞ (fun p : ℝ => (1 + ((2 * π * p)^2 + y₀^2))⁻¹) := by
        apply ContDiff.inv (by fun_prop)
        exact hDen
      have htc : ContDiff ℝ ∞ (fun p : ℝ => (((1 + ((2 * π * p)^2 + y₀^2))⁻¹ : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ht
      exact htc.mul (g.smooth _)
    have hs : HasCompactSupport h := by
      change HasCompactSupport ((fun p : ℝ => (((1 + bulkEnergy y₀ p)⁻¹ : ℝ) : ℂ)) * ⇑g)
      exact hg.mul_left
    let q := hs.toSchwartzMap hc
    let f := bulkSchwartzFourier.symm q
    refine ⟨f, ?_⟩
    apply F.injective
    change bulkFourierL2 (E f) = F (F.symm (bulkSchwartzLp g))
    rw [F.apply_symm_apply]
    unfold E
    rw [bulkFourierL2_schwartz]
    congr 1
    ext p
    rw [bulkSchwartzFourier_energy]
    have hfg : bulkSchwartzFourier f = q := bulkSchwartzFourier.apply_symm_apply q
    rw [hfg]
    change ((1 + bulkEnergy y₀ p : ℝ) : ℂ) *
      ((((1 + bulkEnergy y₀ p)⁻¹ : ℝ) : ℂ) * g p) = g p
    rw [← mul_assoc]
    simp only [← Complex.ofReal_mul, mul_inv_cancel₀ (hDen p), Complex.ofReal_one, one_mul]
  intro v
  have hD : Dense (F.symm '' S) := F.symm.surjective.denseRange.dense_image F.symm.continuous hS
  exact closure_mono hI (hD v)

theorem bulkOscillator_core_convergence (y₀ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n : ℕ => bulkSchwartzLp (bulkOscillatorSchwartz ((n:ℝ)+1) y₀ f + f))
      atTop (𝓝 (bulkSchwartzLp (bulkOscillatorSchwartz 0 y₀ f + f))) := by
  let z := bulkSchwartzLp (-bulkD (bulkD f) + (y₀^2 : ℝ) • f)
  let x := bulkSchwartzLp (bulkWeightX f)
  let y := bulkSchwartzLp (bulkWeightX (bulkWeightX f))
  have hi : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ => (2 * y₀ / ((n:ℝ)+1) : ℝ) • x) atTop (𝓝 (0 : BulkL2)) := by
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_const_nhds.mul hi).smul (tendsto_const_nhds (x := x))
  have h2 : Tendsto (fun n : ℕ => (((n:ℝ)+1)⁻¹)^2 • y) atTop (𝓝 (0 : BulkL2)) := by
    simpa using (hi.pow 2).smul (tendsto_const_nhds (x := y))
  have hz : Tendsto (fun n : ℕ => z + (2 * y₀ / ((n:ℝ)+1) : ℝ) • x +
      (((n:ℝ)+1)⁻¹)^2 • y + bulkSchwartzLp f) atTop (𝓝 (z + bulkSchwartzLp f)) := by
    simpa using (((tendsto_const_nhds (x := z)).add h1).add h2).add
      (tendsto_const_nhds (x := bulkSchwartzLp f))
  have he : (fun n : ℕ => bulkSchwartzLp (bulkOscillatorSchwartz ((n:ℝ)+1) y₀ f + f)) =
      (fun n : ℕ => z + (2 * y₀ / ((n:ℝ)+1) : ℝ) • x +
         (((n:ℝ)+1)⁻¹)^2 • y + bulkSchwartzLp f) := by
    funext n
    unfold bulkOscillatorSchwartz
    simp [z,x,y,map_add]
  rw [he]
  simpa [bulkOscillatorSchwartz,z,map_add] using hz

#print axioms bulkResolventFinite_core
#print axioms bulkResolventLimit_core

end GinibreWall
