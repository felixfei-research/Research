import LiebActualMultiMarginalGlobalMass

/-! Literal weak derivative pairing for one-coordinate Hilbert norm.
First use ordinary smooth integration by parts, then remove the actual
norm regularization and pass through actual L² Sobolev approximation. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing

theorem actual_smooth_real_line_weak_pair
    (a b φ ψ : ℝ→ℝ)
    (haD : ∀ t,HasDerivAt a (b t) t) (hφD : ∀ t,HasDerivAt φ (ψ t) t)
    (ha : MemLp a 2) (hb : MemLp b 2) (hφ : MemLp φ 2) (hψ : MemLp ψ 2)
    (hKφ : HasCompactSupport φ) (hKψ : HasCompactSupport ψ) :
    (∫ t,ψ t*a t)+(∫ t,φ t*b t)=0 := by
  obtain ⟨R,hR⟩ := (hKφ.isCompact.union hKψ.isCompact).isBounded.exists_norm_le
  let L := max 0 R+1
  have hL : 0<L := by dsimp [L]; positivity
  have hRL : R<L := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hOut (t : ℝ) (ht : L≤|t|) : φ t=0 ∧ ψ t=0 := by
    have hn : t∉tsupport φ∪tsupport ψ := by
      intro h
      have he := hR t h
      rw [Real.norm_eq_abs] at he
      exact (not_le_of_gt hRL) (ht.trans he)
    constructor
    · by_contra h; exact hn (Or.inl (subset_closure h))
    · by_contra h; exact hn (Or.inr (subset_closure h))
  have hφL : φ (-L)=0 := (hOut (-L) (by rw [abs_neg,abs_of_pos hL])).1
  have hφR : φ L=0 := (hOut L (by rw [abs_of_pos hL])).1
  letI : IsFiniteMeasure (volume.restrict (Icc (-L) L)) := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hbi : IntervalIntegrable b volume (-L) L := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
    have hi : IntegrableOn b (Icc (-L) L) := (hb.restrict (Icc (-L) L)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
    exact hi.mono_set Ioc_subset_Icc_self
  have hψi : IntervalIntegrable ψ volume (-L) L := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
    have hi : IntegrableOn ψ (Icc (-L) L) := (hψ.restrict (Icc (-L) L)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
    exact hi.mono_set Ioc_subset_Icc_self
  have h := intervalIntegral.integral_deriv_mul_eq_sub (a:=(-L)) (b:=L)
    (fun t _=>haD t) (fun t _=>hφD t) hbi hψi
  rw [hφR,hφL,mul_zero,mul_zero,sub_zero,intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc] at h
  have h1 : Integrable (fun t=>b t*φ t) := hb.integrable_mul hφ
  have h2 : Integrable (fun t=>a t*ψ t) := ha.integrable_mul hψ
  rw [integral_add h1.integrableOn h2.integrableOn] at h
  have hbφ : (∫ t in Icc (-L) L,b t*φ t)=∫ t,b t*φ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have he : L≤|t| := by
      by_contra hn
      apply ht
      exact abs_le.mp (lt_of_not_ge hn).le
    rw [(hOut t he).1,mul_zero]
  have haψ : (∫ t in Icc (-L) L,a t*ψ t)=∫ t,a t*ψ t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have he : L≤|t| := by
      by_contra hn
      apply ht
      exact abs_le.mp (lt_of_not_ge hn).le
    rw [(hOut t he).2,mul_zero]
  rw [hbφ,haψ] at h
  simpa only [mul_comm,add_comm] using h

theorem actual_real_line_weak_pair_strong_limit
    (A B : ℕ→ℝ→ℝ) (a b φ ψ : ℝ→ℝ)
    (hA : ∀ n,MemLp (A n) 2) (hB : ∀ n,MemLp (B n) 2)
    (ha : MemLp a 2) (hb : MemLp b 2) (hφ : MemLp φ 2) (hψ : MemLp ψ 2)
    (hS : Tendsto (fun n=>∫ t,(A n t-a t)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,(B n t-b t)^2) atTop (𝓝 0))
    (hPair : ∀ n,(∫ t,ψ t*A n t)+(∫ t,φ t*B n t)=0) :
    (∫ t,ψ t*a t)+(∫ t,φ t*b t)=0 := by
  have h := actual_scalar_weak_pair_strong_limit (d:=1) volume (fun _ : Unit=>φ) (fun _ _=>ψ)
    (fun _=>hφ) (fun _ _=>hψ) A (fun n _=>B n) a (fun _=>b) hA (fun n _=>hB n) ha (fun _=>hb) hS
    (fun _=>hSd) (fun n _ _=>hPair n)
  exact h (0:Fin 1) ()

theorem actual_differentiable_Hilbert_norm_weak_pair
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U W : ℝ→H) (hD : ∀ t,HasDerivAt U (W t) t) (hU : MemLp U 2) (hW : MemLp W 2)
    (φ ψ : ℝ→ℝ) (hφD : ∀ t,HasDerivAt φ (ψ t) t) (hφ : MemLp φ 2) (hψ : MemLp ψ 2)
    (hKφ : HasCompactSupport φ) (hKψ : HasCompactSupport ψ) :
    (∫ t,ψ t*‖U t‖)+(∫ t,φ t*inner ℝ (actualHilbertDirection (U t)) (W t))=0 := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n) : 0<ε n := by unfold ε; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (n : ℕ) (t : ℝ) := actualRegularizedHilbertNorm (ε n) (U t)
  let B (n : ℕ) (t : ℝ) := inner ℝ (actualRegularizedHilbertDirection (ε n) (U t)) (W t)
  let a (t : ℝ) := ‖U t‖
  let b (t : ℝ) := inner ℝ (actualHilbertDirection (U t)) (W t)
  have hA (n) : MemLp (A n) 2 := by
    have hQ : AEStronglyMeasurable (fun t=>‖U t‖^2+(ε n)^2) volume :=
      (hU.aestronglyMeasurable.norm.pow 2).add aestronglyMeasurable_const
    have hM : AEStronglyMeasurable (A n) volume :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hQ).sub aestronglyMeasurable_const
    apply hU.of_le_mul hM (c:=1)
    filter_upwards [] with t
    have h := actual_Hilbert_norm_regularized_value (ε n) (hε n).le (U t)
    change ‖actualRegularizedHilbertNorm (ε n) (U t)‖≤1*‖U t‖
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1,one_mul] using h.2.1
  have hB (n) : MemLp (B n) 2 :=
    actual_Hilbert_unit_slot_memLp volume _ W
      (actual_regularized_Hilbert_direction_measurable volume U hU.aestronglyMeasurable (ε n))
      (fun t=>actual_regularized_Hilbert_direction_bound (ε n) (hε n) (U t)) hW
  have hb : MemLp b 2 := actual_Hilbert_unit_slot_memLp volume _ W
      (actual_Hilbert_direction_measurable volume U hU.aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (U t)) hW
  have hV := actual_Hilbert_regularized_value_L2 volume U hU.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU) ε hε hεL
  have hG := actual_Hilbert_regularized_gradient_L2 volume U W hU.aestronglyMeasurable hW.aestronglyMeasurable
    ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW) ε hε hεL
  exact actual_real_line_weak_pair_strong_limit A B a b φ ψ hA hB hU.norm hb hφ hψ hV hG
    (fun n=>actual_smooth_real_line_weak_pair (A n) (B n) φ ψ
      (fun t=>actual_regularized_Hilbert_norm_hasDerivAt U W hD (ε n) t (hε n)) hφD (hA n) (hB n) hφ hψ hKφ hKψ)

theorem actual_Hilbert_Sobolev_norm_weak_pair
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U W : ℕ→ℝ→H) (u w : ℝ→H)
    (hU : ∀ n,MemLp (U n) 2) (hu : MemLp u 2)
    (hW : ∀ n,MemLp (W n) 2) (hw : MemLp w 2)
    (hD : ∀ n t,HasDerivAt (U n) (W n t) t)
    (hS : Tendsto (fun n=>∫ t,‖U n t-u t‖^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,‖W n t-w t‖^2) atTop (𝓝 0))
    (φ ψ : ℝ→ℝ) (hφD : ∀ t,HasDerivAt φ (ψ t) t) (hφ : MemLp φ 2) (hψ : MemLp ψ 2)
    (hKφ : HasCompactSupport φ) (hKψ : HasCompactSupport ψ) :
    (∫ t,ψ t*‖u t‖)+(∫ t,φ t*inner ℝ (actualHilbertDirection (u t)) (w t))=0 := by
  let A (n : ℕ) (t : ℝ) := ‖U n t‖
  let B (n : ℕ) (t : ℝ) := inner ℝ (actualHilbertDirection (U n t)) (W n t)
  let a (t : ℝ) := ‖u t‖
  let b (t : ℝ) := inner ℝ (actualHilbertDirection (u t)) (w t)
  have hB (n) : MemLp (B n) 2 :=
    actual_Hilbert_unit_slot_memLp volume _ (W n) (actual_Hilbert_direction_measurable volume (U n) (hU n).aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (U n t)) (hW n)
  have hb : MemLp b 2 :=
    actual_Hilbert_unit_slot_memLp volume _ w (actual_Hilbert_direction_measurable volume u hu.aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (u t)) hw
  have hLoc := actual_Hilbert_Sobolev_approximation_locality_general U W u w hU hu hW hw hD hS hSd
  have hF := actual_Hilbert_norm_value_strong volume U u (fun n=>(hU n).aestronglyMeasurable) hu.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hU n).sub hu).aestronglyMeasurable).mp ((hU n).sub hu)) hS
  have hG := actual_Hilbert_norm_gradient_strong_without_pointwise volume U u W w hU hu hW hw hS hSd hLoc
  exact actual_real_line_weak_pair_strong_limit A B a b φ ψ (fun n=>(hU n).norm) hB hu.norm hb hφ hψ hF hG
    (fun n=>actual_differentiable_Hilbert_norm_weak_pair (U n) (W n) (hD n) (hU n) (hW n) φ ψ hφD hφ hψ hKφ hKψ)

#print axioms actual_smooth_real_line_weak_pair
#print axioms actual_real_line_weak_pair_strong_limit
#print axioms actual_differentiable_Hilbert_norm_weak_pair
#print axioms actual_Hilbert_Sobolev_norm_weak_pair
end LiebFiniteSpinSewing

