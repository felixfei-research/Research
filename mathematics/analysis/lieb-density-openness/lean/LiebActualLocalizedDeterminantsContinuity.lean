import LiebActualFillerStrongTails

/-! The actual square-partition tail and determinant energy bounds are
combined with strong one-body H¹ convergence. This formalizes the
countable-vector continuity argument in Lemma 3 with its spatial-support
and per-determinant Sobolev realization inputs explicit. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_tail_integral_from_local_and_global_error
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (μ : Measure X) (T : Set X) (τ : ℝ) (f g : X→V)
    (hf : Integrable (fun x=>‖f x‖^2) μ)
    (hg : Integrable (fun x=>‖g x‖^2) μ)
    (hD : Integrable (fun x=>‖f x-g x‖^2) μ)
    (hgT : (∫ x in T,‖g x‖^2 ∂μ)<τ)
    (hDT : (∫ x,‖f x-g x‖^2 ∂μ)<τ) :
    (∫ x in T,‖f x‖^2 ∂μ)<4*τ := by
  have hBound (x : X) : ‖f x‖^2≤2*‖f x-g x‖^2+2*‖g x‖^2 := by
    have h := actual_squared_energy_triangle (f x-g x) (-g x)
    simpa only [sub_neg_eq_add,sub_add_cancel,norm_neg] using h
  have h1 := integral_mono (μ:=μ.restrict (T)) hf.restrict ((hD.const_mul 2).add (hg.const_mul 2)).restrict hBound
  change (∫ x in T,‖f x‖^2 ∂μ)≤∫ x in T,2*‖f x-g x‖^2+2*‖g x‖^2 ∂μ at h1
  rw [integral_add (hD.const_mul 2).restrict (hg.const_mul 2).restrict,integral_const_mul,integral_const_mul] at h1
  have h2 : (∫ x in T,‖f x-g x‖^2 ∂μ)≤∫ x,‖f x-g x‖^2 ∂μ :=
    setIntegral_le_integral hD (Filter.Eventually.of_forall fun _=>sq_nonneg _)
  linarith only [h1,h2,hgT,hDT]

set_option maxHeartbeats 400000 in
theorem actual_localized_determinants_countable_H1_continuity
    {ι X G H : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H]
    (μ : Measure X) (A : ℕ→Finset ι) (S : ℕ→Set X)
    (hSm : ∀ k,MeasurableSet (S k))
    (hEscape : ∀ᵐ x ∂μ,∀ᶠ k in atTop,x∉S k)
    (η : Option ℕ→ι→X→ℝ) (dη : Option ℕ→ι→X→G)
    (w : Option ℕ→X→ℝ) (dw : Option ℕ→X→G)
    (D : Option ℕ→ι→H) (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (hP : ∀ p (B : Finset ι) x,(∑ i∈B,(η p i x)^2)≤1)
    (hG : ∀ p (B : Finset ι) x,(∑ i∈B,‖dη p i x‖^2)≤L)
    (hSupport : ∀ p k i,i∉A k→∀ x∉S k,η p i x=0 ∧ dη p i x=0)
    (hw : ∀ p,Integrable (fun x=>(w p x)^2) μ)
    (hdw : ∀ p,Integrable (fun x=>‖dw p x‖^2) μ)
    (hm : ∀ p i,Integrable (fun x=>(η p i x*w p x)^2) μ)
    (hd : ∀ p i,Integrable (fun x=>‖η p i x • dw p x+w p x • dη p i x‖^2) μ)
    (hOrb : ∀ p i,‖D p i‖^2≤C*((∫ x,(η p i x*w p x)^2 ∂μ)+
      (∫ x,‖η p i x • dw p x+w p x • dη p i x‖^2 ∂μ)))
    (hDiffw : ∀ n,Integrable (fun x=>‖w (some n) x-w none x‖^2) μ)
    (hDiffdw : ∀ n,Integrable (fun x=>‖dw (some n) x-dw none x‖^2) μ)
    (hsw : Tendsto (fun n=>∫ x,‖w (some n) x-w none x‖^2 ∂μ) atTop (𝓝 0))
    (hsdw : Tendsto (fun n=>∫ x,‖dw (some n) x-dw none x‖^2 ∂μ) atTop (𝓝 0))
    (hD : ∀ i,Tendsto (fun n=>D (some n) i) atTop (𝓝 (D none i))) :
    (∀ p,Summable (fun i=>‖D p i‖^2)) ∧
      (∀ n,Summable (fun i=>‖D (some n) i-D none i‖^2)) ∧
      Tendsto (fun n=>∑' i,‖D (some n) i-D none i‖^2) atTop (𝓝 0) := by
  have hSum (p) : Summable (fun i=>‖D p i‖^2) := by
    apply summable_of_sum_le (c:=C*((1+2*L)*(∫ x,(w p x)^2 ∂μ)+
      2*(∫ x,‖dw p x‖^2 ∂μ))) (fun i=>sq_nonneg _)
    intro B
    have h := actual_partition_tail_determinant_budget μ B Set.univ MeasurableSet.univ
      (η p) (dη p) (w p) (dw p) L C hL hC (hP p B) (hG p B)
      (fun i hi x hx=>False.elim (hx (Set.mem_univ x))) (hw p) (hdw p)
      (fun i _=>hm p i) (fun i _=>hd p i) (D p) (fun i _=>hOrb p i)
    simpa only [Measure.restrict_univ] using h
  have hwN (p) : Integrable (fun x=>‖w p x‖^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using hw p
  have hMassTail := actual_spatial_tail_integral_vanish μ S hSm hEscape (w none) (hwN none)
  have hGradTail := actual_spatial_tail_integral_vanish μ S hSm hEscape (dw none) (hdw none)
  have hUniform : ∀ ε>0,∃ B : Finset ι,∀ᶠ n in atTop,∀ F : Finset ι,
      (∀ i∈F,i∉B)→(∑ i∈F,‖D (some n) i‖^2)<ε ∧ (∑ i∈F,‖D none i‖^2)<ε := by
    intro ε hε
    let τ : ℝ := ε/(4*(1+C*(3+2*L)))
    have hden : 0<1+C*(3+2*L) := by positivity
    have hτ : 0<τ := div_pos hε (mul_pos (by norm_num) hden)
    have hLimW : ∀ᶠ k in atTop,(∫ x in S k,‖w none x‖^2 ∂μ)<τ :=
      hMassTail.eventually (Iio_mem_nhds hτ)
    have hLimD : ∀ᶠ k in atTop,(∫ x in S k,‖dw none x‖^2 ∂μ)<τ :=
      hGradTail.eventually (Iio_mem_nhds hτ)
    obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (hLimW.and hLimD)
    have hlim := hk k le_rfl
    have hDiffW : ∀ᶠ n in atTop,(∫ x,‖w (some n) x-w none x‖^2 ∂μ)<τ :=
      hsw.eventually (Iio_mem_nhds hτ)
    have hDiffD : ∀ᶠ n in atTop,(∫ x,‖dw (some n) x-dw none x‖^2 ∂μ)<τ :=
      hsdw.eventually (Iio_mem_nhds hτ)
    refine ⟨A k,?_⟩
    filter_upwards [hDiffW,hDiffD] with n hnW hnD F hF
    have hWn := actual_tail_integral_from_local_and_global_error μ (S k) τ (w (some n)) (w none) (hwN (some n)) (hwN none) (hDiffw n) hlim.1 hnW
    have hDn := actual_tail_integral_from_local_and_global_error μ (S k) τ (dw (some n)) (dw none) (hdw (some n)) (hdw none) (hDiffdw n) hlim.2 hnD
    have hBoundP (p : Option ℕ) :=
      actual_partition_tail_determinant_budget μ F (S k) (hSm k) (η p) (dη p) (w p) (dw p)
        L C hL hC (hP p F) (hG p F) (fun i hi=>hSupport p k i (hF i hi))
        (hw p) (hdw p) (fun i _=>hm p i) (fun i _=>hd p i) (D p) (fun i _=>hOrb p i)
    have hMajor (p : Option ℕ)
        (hpW : (∫ x in S k,‖w p x‖^2 ∂μ)≤4*τ)
        (hpD : (∫ x in S k,‖dw p x‖^2 ∂μ)≤4*τ) :
        (∑ i∈F,‖D p i‖^2)<ε := by
      have hW' : (∫ x in S k,(w p x)^2 ∂μ)≤4*τ := by
        simpa only [Real.norm_eq_abs,sq_abs] using hpW
      have hB' := hBoundP p
      have hU := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hW' (by positivity : 0≤1+2*L))
          (mul_le_mul_of_nonneg_left hpD (by norm_num : (0:ℝ)≤2))) hC
      have hτEq : 4*(1+C*(3+2*L))*τ=ε := by
        unfold τ
        field_simp [hden.ne']
      have hFin : C*((1+2*L)*(4*τ)+2*(4*τ))<ε := by
        nlinarith only [hτEq,hτ]
      exact lt_of_le_of_lt (hB'.trans hU) hFin
    exact ⟨hMajor (some n) hWn.le hDn.le,hMajor none
      (hlim.1.le.trans (by linarith only [hτ])) (hlim.2.le.trans (by linarith only [hτ]))⟩
  exact ⟨hSum,actual_countable_filler_strong_from_uniform_tails (fun n=>D (some n)) (D none)
    (fun n=>hSum (some n)) (hSum none) hD hUniform⟩

#print axioms actual_tail_integral_from_local_and_global_error
#print axioms actual_localized_determinants_countable_H1_continuity
end
end LiebFiniteSpinSewing
