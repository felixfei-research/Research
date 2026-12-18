import GinibreEdgeStripProbability

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

theorem bulkOriginalChartExpectation_ofReal (n : ℕ) (y₀ a : ℝ)
    (F : (Fin (n+1) → ℝ × ℝ) → ℝ) :
    bulkOriginalChartExpectation n y₀ a (fun x => (F x:ℂ)) =
      ((bulkOriginalChartExpectation n y₀ a (fun x => (F x:ℂ))).re:ℂ) := by
  let d (x : Fin (n+1) → ℝ × ℝ) := dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i))
  unfold bulkOriginalChartExpectation
  change (∫ x, (F x:ℂ)*(d x:ℂ) ∂bulkPhysicalMu (n+1))/(∫ x,(d x:ℂ) ∂bulkPhysicalMu (n+1)) =
    ((((∫ x, (F x:ℂ)*(d x:ℂ) ∂bulkPhysicalMu (n+1))/(∫ x,(d x:ℂ) ∂bulkPhysicalMu (n+1))).re):ℂ)
  simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re]

theorem bulkOriginalChartExpectation_sub (n : ℕ) (y₀ a : ℝ)
    (F G : (Fin (n+1) → ℝ × ℝ) → ℂ) (hF : Measurable F) (hG : Measurable G)
    (hFb : ∀ x, ‖F x‖ ≤ 1) (hGb : ∀ x, ‖G x‖ ≤ 1) :
    bulkOriginalChartExpectation n y₀ a (fun x => F x-G x) =
      bulkOriginalChartExpectation n y₀ a F - bulkOriginalChartExpectation n y₀ a G := by
  simp only [bulkOriginalChartExpectation_det]
  simp_rw [sub_mul]
  rw [integral_sub (bulkCorrDet_integrable n (n+1) y₀ a F hF hFb)
    (bulkCorrDet_integrable n (n+1) y₀ a G hG hGb),mul_sub]

theorem edgeActualMicroscopicLaplace_exponential_expectation (n : ℕ) (a : ℝ) (f : ℝ × ℝ → ℝ) :
    edgeActualMicroscopicLaplace n a f =
      edgeOriginalChartExpectation n a (fun x => ((Real.exp (-∑ i, f (x i)) : ℝ):ℂ)) := by
  have hE : edgeOfficialLaplace n a (bulkPhysicalLaplaceWeight f) =
      edgeActualMicroscopicLaplace n a f := by
    unfold edgeOfficialLaplace bulkOfficialConditionedLaPlace edgeActualMicroscopicLaplace
    simp_rw [Function.comp_def,edge_actual_physical_coordinates]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    simp only [bulkPhysicalLaplaceWeight,Complex.ofReal_sub,Complex.ofReal_one,← add_sub_assoc,add_sub_cancel_left]
    rw [← Complex.ofReal_prod,← Real.exp_sum, Finset.sum_neg_distrib]
  rw [← hE]
  unfold edgeOfficialLaplace edgeOriginalChartExpectation
  rw [← bulk_actual_conditioned_chart_identity]
  unfold bulkConditionalChartLaplace bulkOriginalChartExpectation
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  simp only [Function.comp_def,bulkPhysicalLaplaceWeight,Complex.ofReal_sub,Complex.ofReal_one,
    ← add_sub_assoc,add_sub_cancel_left]
  rw [← Complex.ofReal_prod,← Real.exp_sum, Finset.sum_neg_distrib]
  rfl

theorem edgeActual_strip_clip_distance (n : ℕ) (a s U V : ℝ) (f : ℝ × ℝ → ℝ)
    (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hs : ∀ x ∉ edgeStrip s, f x = 0) :
    ‖edgeActualMicroscopicLaplace n a ((edgeStripWindow s U V).indicator f) -
      edgeActualMicroscopicLaplace n a f‖ ≤
      edgeExistsPoint n a (edgeStrip s \ edgeStripWindow s U V) := by
  let D := edgeStrip s \ edgeStripWindow s U V
  let W := edgeStripWindow s U V
  let M := edgeChartProductEquiv n (n+1)
  let Y := {x : Fin (n+1) → ℝ × ℝ | ∃ i, x i ∈ D}
  let X := fun x : Fin (n+1) → ℝ × ℝ => Real.exp (-∑ i, f (x i))
  let Z := fun x : Fin (n+1) → ℝ × ℝ => Real.exp (-∑ i, W.indicator f (x i))
  let I := Y.indicator (fun _ => (1:ℝ))
  have hW : MeasurableSet W := measurableSet_Icc.prod measurableSet_Icc
  have hD : MeasurableSet D := (measurableSet_Ici.prod measurableSet_Ici).diff hW
  have hY : MeasurableSet Y := by
    have hy : Y = ⋃ i : Fin (n+1), (fun x : Fin (n+1) → ℝ × ℝ => x i) ⁻¹' D := by
      ext; simp [Y]
    rw [hy]
    exact MeasurableSet.iUnion (fun i => measurable_pi_apply i hD)
  have hx (x) : 0 ≤ X x ∧ X x ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => hp _)))⟩
  have hN (q : ℝ × ℝ) : 0 ≤ W.indicator f q ∧ W.indicator f q ≤ f q := by
    by_cases hq : q ∈ W <;> simp [hq,hp]
  have hz (x) : 0 ≤ Z x ∧ Z x ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => (hN _).1)))⟩
  have hX (x) : X x ≤ Z x := by
    unfold X Z
    exact Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum (fun _ _ => (hN _).2)))
  have hZ (x) : Z x-X x ≤ I x := by
    by_cases hxY : x ∈ Y
    · rw [show I x = 1 from Set.indicator_of_mem hxY _]
      linarith [(hz x).2,(hx x).1]
    · rw [show I x = 0 from Set.indicator_of_notMem hxY _]
      have he (i : Fin (n+1)) : W.indicator f (x i) = f (x i) := by
        by_cases hw : x i ∈ W
        · exact Set.indicator_of_mem hw _
        · have hh : x i ∉ edgeStrip s := fun h => hxY ⟨i,h,hw⟩
          rw [Set.indicator_of_notMem hw _,hs _ hh]
      unfold Z X
      simp_rw [he,sub_self]
      exact le_rfl
  have hmX : Measurable X := by
    unfold X
    exact (Finset.measurable_sum _ (fun i _ => hm.comp (measurable_pi_apply i))).neg.exp
  have hmZ : Measurable Z := by
    unfold Z
    exact (Finset.measurable_sum _ (fun i _ => (hm.indicator hW).comp (measurable_pi_apply i))).neg.exp
  have hmI : Measurable I := measurable_const.indicator hY
  have hI (x) : |I x| ≤ 1 := by unfold I; by_cases x ∈ Y <;> simp [*]
  have hZX (x) : |Z x-X x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hX x))]
    linarith [(hz x).2,(hx x).1]
  have hmono := bulkOriginalChartExpectation_mono n (Real.sqrt 2) a ((fun x => Z x-X x) ∘ M) (I ∘ M)
    ((hmZ.sub hmX).comp M.measurable) (hmI.comp M.measurable)
    1 1 (fun _ => hZX _) (fun _ => hI _) (fun _ => hZ _)
  have hLin := bulkOriginalChartExpectation_sub n (Real.sqrt 2) a
    (fun x => (Z (M x):ℂ)) (fun x => (X (M x):ℂ))
    (Complex.continuous_ofReal.measurable.comp (hmZ.comp M.measurable))
    (Complex.continuous_ofReal.measurable.comp (hmX.comp M.measurable))
    (fun x => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hz _).1]; exact (hz _).2)
    (fun x => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx _).1]; exact (hx _).2)
  simp only [Function.comp_def,Complex.ofReal_sub] at hmono
  rw [hLin] at hmono
  have hXZ := bulkOriginalChartExpectation_mono n (Real.sqrt 2) a (X ∘ M) (Z ∘ M)
    (hmX.comp M.measurable) (hmZ.comp M.measurable) 1 1
    (fun x => by change |X (M x)| ≤ 1; rw [abs_of_nonneg (hx _).1]; exact (hx _).2)
    (fun x => by change |Z (M x)| ≤ 1; rw [abs_of_nonneg (hz _).1]; exact (hz _).2) (fun _ => hX _)
  simp only [Function.comp_def] at hXZ
  have hgate (x) : (I x:ℂ) = Y.indicator (fun _ => (1:ℂ)) x := by
    unfold I
    by_cases x ∈ Y <;> simp [*]
  rw [edgeActualMicroscopicLaplace_exponential_expectation,edgeActualMicroscopicLaplace_exponential_expectation]
  unfold edgeOriginalChartExpectation edgeExistsPoint
  change ‖bulkOriginalChartExpectation n (Real.sqrt 2) a (fun x => (Z (M x):ℂ)) -
      bulkOriginalChartExpectation n (Real.sqrt 2) a (fun x => (X (M x):ℂ))‖ ≤ _
  conv_lhs =>
    arg 1
    rw [bulkOriginalChartExpectation_ofReal n (Real.sqrt 2) a (fun x => Z (M x)),
      bulkOriginalChartExpectation_ofReal n (Real.sqrt 2) a (fun x => X (M x)),← Complex.ofReal_sub]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hXZ)]
  simp_rw [hgate] at hmono
  simpa [Y,Complex.sub_re] using hmono

#print axioms edgeActual_strip_clip_distance
end
end GinibreWall
