import NashGaugeFields
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def clipCoordinate (R : ℝ) (x : EReal) : ℝ :=
  EReal.toReal (max (↑(-R):EReal) (min x (↑R:EReal)))

lemma clipCoordinate_continuous (R : ℝ) : Continuous (clipCoordinate R) := by
  apply EReal.continuousOn_toReal.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
  intro x
  have Hlo : (↑(-R):EReal) ≤ max (↑(-R):EReal) (min x (↑R:EReal)) := le_max_left ..
  have Hhi : max (↑(-R):EReal) (min x (↑R:EReal)) ≤ ↑(max (-R) R) := by
    apply max_le
    · exact EReal.coe_le_coe_iff.mpr (le_max_left ..)
    · exact (min_le_right ..).trans (EReal.coe_le_coe_iff.mpr (le_max_right ..))
  refine fun H=> ?_
  have He : max (↑(-R):EReal) (min x (↑R:EReal)) = ⊥ ∨
      max (↑(-R):EReal) (min x (↑R:EReal)) = ⊤ := by simpa using H
  rcases He with H | H
  · rw [H] at Hlo
    exact EReal.coe_ne_bot _ (le_bot_iff.mp Hlo)
  · rw [H] at Hhi
    exact EReal.coe_ne_top _ (top_le_iff.mp Hhi)

lemma clipCoordinate_eq_of_inRange (R : ℝ) {x : EReal} (lo : (↑(-R):EReal)≤x) (hi : x≤(↑R:EReal)) :
    clipCoordinate R x=EReal.toReal x := by rw [clipCoordinate,min_eq_left hi,max_eq_right lo]

def finiteRealTest (S : Finset LineEdge) (A : Finset ℤ)
    (f : BoundedContinuousFunction ((S→ℝ)×(A→Bool)) ℝ) (p : CompactJoint) : ℝ :=
  f ((fun e : S=>EReal.toReal (p.1 e.val)),A.restrict p.2)

def finiteClippedTest (S : Finset LineEdge) (A : Finset ℤ)
    (f : BoundedContinuousFunction ((S→ℝ)×(A→Bool)) ℝ) (R : ℝ) : CTest :=
  ⟨⟨fun p=>f ((fun e : S=>clipCoordinate R (p.1 e.val)),A.restrict p.2),
    f.continuous.comp ((continuous_pi (fun e : S=>(clipCoordinate_continuous R).comp
      ((continuous_apply e.val).comp continuous_fst))).prodMk
      (continuous_pi (fun i : A=>(continuous_apply i.val).comp continuous_snd)))⟩,
    HasCompactSupport.of_compactSpace _⟩

def badClipping (S : Finset LineEdge) (R : ℝ) : Set (LineEdge→EReal) :=
  {J | ∃ e : S, ¬ ((↑(-R):EReal)≤J e.val ∧ J e.val≤(↑R:EReal))}

lemma badClipping_measurable (S : Finset LineEdge) (R : ℝ) : MeasurableSet (badClipping S R) := by
  unfold badClipping
  have HE : {J : LineEdge→EReal | ∃ e : S, ¬ ((↑(-R):EReal)≤J e.val ∧ J e.val≤(↑R:EReal))} =
      ⋃ e : S, {J | ¬ ((↑(-R):EReal)≤J e.val ∧ J e.val≤(↑R:EReal))} := by ext; simp
  rw [HE]
  exact MeasurableSet.iUnion fun e=>
    ((measurableSet_le measurable_const (measurable_pi_apply e.val)).inter
      (measurableSet_le (measurable_pi_apply e.val) measurable_const)).compl

lemma finiteClip_measurable (S : Finset LineEdge) (A : Finset ℤ)
    (f : BoundedContinuousFunction ((S→ℝ)×(A→Bool)) ℝ) : Measurable (finiteRealTest S A f) :=
  f.continuous.measurable.comp ((measurable_pi_lambda _ (fun e : S=>((measurable_pi_apply e.val).comp measurable_fst).ereal_toReal)).prodMk
    (measurable_pi_lambda _ (fun i : A=>(measurable_pi_apply i.val).comp measurable_snd)))

lemma clip_compare_integral (S : Finset LineEdge) (A : Finset ℤ)
    (f : BoundedContinuousFunction ((S→ℝ)×(A→Bool)) ℝ) (R : ℝ)
    (P : Measure CompactJoint) [IsProbabilityMeasure P] :
    |(∫ p,finiteRealTest S A f p ∂P) - ∫ p,finiteClippedTest S A f R p ∂P| ≤
      2*‖f‖*(P.map Prod.fst).real (badClipping S R) := by
  let F := finiteRealTest S A f
  let G := finiteClippedTest S A f R
  let bad : Set CompactJoint := Prod.fst ⁻¹' badClipping S R
  have hbad : MeasurableSet bad := measurable_fst (badClipping_measurable S R)
  have hF (p : CompactJoint) : ‖F p‖≤‖f‖ := BoundedContinuousFunction.norm_coe_le_norm f _
  have hG (p : CompactJoint) : ‖G p‖≤‖f‖ := BoundedContinuousFunction.norm_coe_le_norm f _
  have iF : Integrable F P := Integrable.of_bound (finiteClip_measurable S A f).aestronglyMeasurable _ (Eventually.of_forall hF)
  have iG : Integrable (⇑G) P := Integrable.of_bound G.continuous.measurable.aestronglyMeasurable _ (Eventually.of_forall hG)
  have H (p : CompactJoint) : ‖F p-G p‖ ≤ bad.indicator (fun _=>2*‖f‖) p := by
    by_cases h : p∈bad
    · rw [indicator_of_mem h]
      linarith [(norm_sub_le _ _).trans (add_le_add (hF p) (hG p))]
    · rw [indicator_of_notMem h]
      have E : F p=G p := by
        apply congrArg f
        apply Prod.ext
        · funext e
          have hh : (↑(-R):EReal)≤p.1 e.val ∧ p.1 e.val≤(↑R:EReal) :=
            not_not.mp (fun hn=>h ⟨e,hn⟩)
          exact (clipCoordinate_eq_of_inRange R hh.1 hh.2).symm
        · rfl
      simp [E]
  let I := (integrable_const (2*‖f‖) (μ:=P)).indicator hbad
  have L := integral_mono (iF.sub iG).norm I H
  change (∫ p,‖F p-G p‖ ∂P) ≤ ∫ p,bad.indicator (fun _=>2*‖f‖) p ∂P at L
  rw [integral_indicator hbad,integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm,
    ← Measure.map_apply measurable_fst (badClipping_measurable S R)] at L
  change |(∫ p,F p ∂P)-∫ p,G p ∂P|≤_
  rw [← integral_sub iF iG,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans L

lemma clipping_bad_tends_to_zero (α β : ℝ) (S : Finset LineEdge) :
    Tendsto (fun R : ℕ => ((disorderLaw α β).map compactDisorder).real (badClipping S R)) atTop (𝓝 0) := by
  let g (R : ℕ) (J : Disorder) := (compactDisorder ⁻¹' badClipping S R).indicator (fun _=> (1:ℝ)) J
  have mg R : MeasurableSet (compactDisorder ⁻¹' badClipping S R) :=
    compactDisorder_continuous.measurable (badClipping_measurable S R)
  have hB R J : ‖g R J‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    unfold g
    by_cases h : J ∈ compactDisorder ⁻¹' badClipping S R <;> simp [h]
  have HH (J : Disorder) : Tendsto (fun R=>g R J) atTop (𝓝 0) := by
    let K := S.sup (fun e=>⌈|J e|⌉₊)
    apply (tendsto_congr' _).mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop K] with R hR
    apply indicator_of_notMem
    rintro ⟨e,he⟩
    have H₀ : ⌈|J e.val|⌉₊ ≤ K := Finset.le_sup (f:=fun e=>⌈|J e|⌉₊) e.property
    have Hp : |J e.val| ≤ (R:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast H₀.trans hR)
    exact he ⟨EReal.coe_le_coe_iff.mpr (abs_le.mp Hp).1,EReal.coe_le_coe_iff.mpr (abs_le.mp Hp).2⟩
  have H := tendsto_integral_of_dominated_convergence (μ:=disorderLaw α β) (fun _ : Disorder=>(1:ℝ))
    (fun n=>((measurable_const.indicator (mg n))).aestronglyMeasurable)
    (integrable_const 1) (fun n=>Eventually.of_forall (hB n))
    (Eventually.of_forall HH)
  simp only [integral_zero] at H
  apply H.congr
  intro n
  rw [integral_indicator (mg n),integral_const,smul_eq_mul,mul_one,measureReal_def,
      Measure.restrict_apply_univ]
  rw [measureReal_def,Measure.map_apply compactDisorder_continuous.measurable (badClipping_measurable S n)]

#print axioms clip_compare_integral
#print axioms clipping_bad_tends_to_zero

theorem actual_translated_weak_real_cylinders (α β : ℝ)
    {P : Measure CompactJoint} [IsProbabilityMeasure P] {F : Ultrafilter ℕ}
    (hD : P.map Prod.fst=(disorderLaw α β).map compactDisorder)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P)))
    (S : Finset LineEdge) (A : Finset ℤ)
    (f : BoundedContinuousFunction ((S→ℝ)×(A→Bool)) ℝ) :
    Tendsto (fun k=>∫ p,finiteRealTest S A f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,finiteRealTest S A f p ∂P)) := by
  let δ := (disorderLaw α β).map compactDisorder
  let μ k := shiftedAverage (compactNishimoriJoint (length k) α β) (length k)
  let I (Q : Measure CompactJoint) := ∫ p,finiteRealTest S A f p ∂Q
  let Iclip (R : ℕ) (Q : Measure CompactJoint) := ∫ p,finiteClippedTest S A f R p ∂Q
  have E : Tendsto (fun R : ℕ=>2*‖f‖*δ.real (badClipping S R)) atTop (𝓝 0) := by
    simpa using (clipping_bad_tends_to_zero α β S).const_mul (2*‖f‖)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hr⟩ := (E.eventually (gt_mem_nhds (show 0<ε/4 by positivity))).exists
  have Hclip := Metric.tendsto_nhds.mp (h (finiteClippedTest S A f R)) (ε/4) (by positivity)
  filter_upwards [Hclip] with k hk
  have Hk := clip_compare_integral S A f R (μ k)
  have HP := clip_compare_integral S A f R P
  have hdk : (μ k).map Prod.fst=δ := shiftedAverage_fst α β (length k)
  rw [hD] at HP
  rw [hdk] at Hk
  have A₁ : |I (μ k)-Iclip R (μ k)|<ε/4 := Hk.trans_lt hr
  have A₂ : |Iclip R (μ k)-Iclip R P|<ε/4 := by simpa [Real.dist_eq,Iclip,μ] using hk
  have A₃ : |Iclip R P-I P|<ε/4 := by rw [abs_sub_comm]; exact HP.trans_lt hr
  rw [Real.dist_eq]
  change |I (μ k)-I P|<ε
  have H₁ := abs_le.mp A₁.le
  have H₂ := abs_le.mp A₂.le
  have H₃ := abs_le.mp A₃.le
  exact abs_lt.mpr ⟨by linarith [H₁.1,H₂.1,H₃.1],by linarith [H₁.2,H₂.2,H₃.2]⟩

#print axioms actual_translated_weak_real_cylinders
end NishimoriCoexistence
