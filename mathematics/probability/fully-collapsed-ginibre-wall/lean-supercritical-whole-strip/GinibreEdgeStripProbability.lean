import GinibreEdgeStripCount

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

theorem bulkOriginalChartExpectation_mono (n : ℕ) (y₀ a : ℝ)
    (F G : (Fin (n+1) → ℝ × ℝ) → ℝ) (hF : Measurable F) (hG : Measurable G)
    (B C : ℝ) (hb : ∀ x, |F x| ≤ B) (hc : ∀ x, |G x| ≤ C) (h : ∀ x, F x ≤ G x) :
    (bulkOriginalChartExpectation n y₀ a (fun x => (F x:ℂ))).re ≤
      (bulkOriginalChartExpectation n y₀ a (fun x => (G x:ℂ))).re := by
  let d (x : Fin (n+1) → ℝ × ℝ) := dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i))
  let μ := bulkPhysicalMu (n+1)
  let c : ℂ := (∏ i : Fin (n+1), (bulkModeRowScale n a i:ℂ))^2 *
    (wallGramExp (n+1) (bulkN n) a).det
  have hd (x : Fin (n+1) → ℝ × ℝ) : 0 ≤ d x := by
    unfold d dens
    positivity
  have hconst (x : Fin (n+1) → ℝ × ℝ) : (d x:ℂ) =
        c * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x := by
    unfold d
    rw [bulk_actual_wall_density_identity]
    unfold c bulkCorrDet bulkPhysicalK
    ring
  have hcn : c ≠ 0 := by
    unfold c
    apply mul_ne_zero
    · apply pow_ne_zero
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact Complex.ofReal_ne_zero.mpr (bulkKernel_officialDensity_factor_pos n a i).ne'
    · exact ((Matrix.isUnit_iff_isUnit_det _).mp (bulkOfficialMatrix_isUnit n y₀ a)).ne_zero
  have hI : Integrable (fun x => c * bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x) μ := by
    have hh := bulkCorrDet_integrable n (n+1) y₀ a (fun _ => 1) measurable_const (by simp)
    simpa only [one_mul] using hh.const_mul c
  simp_rw [← hconst] at hI
  have hId : Integrable d μ := by simpa only [Complex.ofReal_re] using hI.re
  have hm (f : (Fin (n+1) → ℝ × ℝ) → ℝ) (hf : Measurable f) (Q : ℝ)
      (hq : ∀ x, |f x| ≤ Q) : Integrable (fun x => f x * d x) μ := by
    refine (hId.const_mul Q).mono' (hf.aestronglyMeasurable.mul hId.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hd x)]
    exact mul_le_mul_of_nonneg_right (hq x) (hd x)
  have hden : 0 ≤ ∫ x, d x ∂μ := integral_nonneg hd
  have he (f : (Fin (n+1) → ℝ × ℝ) → ℝ) :
      (bulkOriginalChartExpectation n y₀ a (fun x => (f x:ℂ))).re =
        (∫ x, f x*d x ∂μ)/(∫ x,d x ∂μ) := by
    unfold bulkOriginalChartExpectation
    change ((∫ x, (f x:ℂ)*(d x:ℂ) ∂μ)/(∫ x,(d x:ℂ) ∂μ)).re = _
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal (f := fun x => f x*d x),integral_complex_ofReal (f := d),← Complex.ofReal_div,Complex.ofReal_re]
  rw [he F,he G]
  exact div_le_div_of_nonneg_right (integral_mono (hm F hF B hb) (hm G hG C hc)
    (fun x => mul_le_mul_of_nonneg_right (h x) (hd x))) hden

def edgeExistsPoint (n : ℕ) (a : ℝ) (A : Set (ℝ × ℝ)) : ℝ :=
  (edgeOriginalChartExpectation n a
    ({x : Fin (n+1) → ℝ × ℝ | ∃ i, x i ∈ A}.indicator (fun _ => (1:ℂ)))).re

theorem edgeActual_markov_tail (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    ENNReal.ofReal (edgeExistsPoint n a A) ≤ edgeDiagMeasure n a A := by
  let M := edgeChartProductEquiv n (n+1)
  let Y := {x : Fin (n+1) → ℝ × ℝ | ∃ i, x i ∈ A}
  let F := Y.indicator (fun _ => (1:ℝ))
  let g := A.indicator (fun _ => (1:ℝ))
  let G : (Fin (n+1) → ℝ × ℝ) → ℝ := fun x => ∑ i, g (x i)
  have hg : Measurable g := measurable_const.indicator hA
  have hY : MeasurableSet Y := by
    have hy : Y = ⋃ i : Fin (n+1), (fun x : Fin (n+1) → ℝ × ℝ => x i) ⁻¹' A := by
      ext; simp [Y]
    rw [hy]
    exact MeasurableSet.iUnion (fun i => measurable_pi_apply i hA)
  have hp (z : ℝ × ℝ) : 0 ≤ g z := by unfold g; by_cases h : z ∈ A <;> simp [h]
  have h1 (z : ℝ × ℝ) : g z ≤ 1 := by unfold g; by_cases h : z ∈ A <;> simp [h]
  have habF (x : Fin (n+1) → ℝ × ℝ) : |F x| ≤ 1 := by unfold F; by_cases h : x ∈ Y <;> simp [h]
  have habG (x : Fin (n+1) → ℝ × ℝ) : |G x| ≤ (n+1:ℕ) := by
    have hpG : 0 ≤ G x := Finset.sum_nonneg (fun i _ => hp (x i))
    rw [abs_of_nonneg hpG]
    exact (Finset.sum_le_sum (fun i _ => h1 (x i))).trans_eq (by simp)
  have hFG (x : Fin (n+1) → ℝ × ℝ) : F x ≤ G x := by
    by_cases hxy : x ∈ Y
    · have hFx : F x = 1 := Set.indicator_of_mem hxy _
      obtain ⟨i,hi⟩ := hxy
      have hs : g (x i) ≤ G x := Finset.single_le_sum (fun j _ => hp (x j)) (Finset.mem_univ i)
      rw [hFx]; simpa [g,hi] using hs
    · rw [show F x = 0 by simp [F,hxy]]
      exact Finset.sum_nonneg (fun i _ => hp (x i))
  have hGm : Measurable G := Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))
  have hmono := bulkOriginalChartExpectation_mono n (Real.sqrt 2) a (F ∘ M) (G ∘ M)
    ((measurable_const.indicator hY).comp M.measurable) (hGm.comp M.measurable)
    1 (n+1:ℕ) (fun x => habF _) (fun x => habG _) (fun x => hFG _)
  let h : ℝ × ℝ → ℂ := A.indicator (fun _ => 1)
  have hb (z : ℝ × ℝ) : ‖h z‖ ≤ 1 := by unfold h; by_cases z ∈ A <;> simp [*]
  have hcount := edgeOriginalChart_expected_count n a ha h (measurable_const.indicator hA) hb
  have hE (x : Fin (n+1) → ℝ × ℝ) : ((G x:ℝ):ℂ) = ∑ i,h (x i) := by
    unfold G
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold g h
    by_cases hi : x i ∈ A <;> simp [hi]
  have hF (x : Fin (n+1) → ℝ × ℝ) : ((F x:ℝ):ℂ) = Y.indicator (fun _ => (1:ℂ)) x := by
    unfold F
    by_cases hi : x ∈ Y <;> simp [hi]
  have hineq : edgeExistsPoint n a A ≤ (∫ x, h x * edgePhysicalK n a x x ∂bulkHalfPlane).re := by
    unfold edgeOriginalChartExpectation at hcount
    rw [← hcount]
    simp_rw [← hE]
    simpa [edgeExistsPoint,edgeOriginalChartExpectation,Function.comp_def,Y,hF,M] using hmono
  refine (ENNReal.ofReal_le_ofReal hineq).trans ?_
  have hEq (x : ℝ × ℝ) :
      h x * edgePhysicalK n a x x = A.indicator (fun y => edgePhysicalK n a y y) x := by
    unfold h
    by_cases hi : x ∈ A <;> simp [hi]
  simp_rw [hEq]
  rw [integral_indicator hA]
  refine (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans ?_
  unfold edgeDiagMeasure
  rw [withDensity_apply _ hA]
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  apply lintegral_congr
  intro x
  have hR : edgePhysicalK n a x x = ((edgePhysicalK n a x x).re : ℂ) := by
    unfold edgePhysicalK
    rw [edgeKernel_actual_scaled n a _ _ _ _ ha,bulkKernelFinite_pairing]
    have hh := (bulkKernelPairing n (Real.sqrt 2) a).diagonal_real
      (bulkWeightedEval n (Real.sqrt 2) a x.1 (edgeScale n*x.2))
    conv_lhs => rw [hh]
    rw [Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.ofReal_mul]
  conv_lhs => rw [hR]
  rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (edgeKernel_diag_nonneg n a ha x)]

theorem edge_strip_actual_noescape (a s : ℝ) (ha : Real.sqrt 2 < a) (H : EdgeHermiteStripInput s)
    (ε : ℝ) (he : 0 < ε) :
    ∃ U ≥ 0, ∃ V ≥ s, ∀ᶠ n in (atTop : Filter ℕ),
      edgeExistsPoint n a (edgeStrip s \ edgeStripWindow s U V) ≤ ε := by
  obtain ⟨U,hU,V,hV,h⟩ := edgeStrip_diag_noescape a s ha H ε he
  refine ⟨U,hU,V,hV,?_⟩
  have hs : MeasurableSet (edgeStrip s \ edgeStripWindow s U V) :=
    (measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [h] with n hn
  have h := (edgeActual_markov_tail n a ha _ hs).trans hn
  exact (ENNReal.ofReal_le_ofReal_iff he.le).mp h

#print axioms edge_strip_actual_noescape
end
end GinibreWall
