import OpenBallAllPre24

namespace ChenDokovic
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
open Filter Polynomial
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

lemma continuous_arc_sectionsOpen24 {V : Type*} [TopologicalSpace V]
    (f : ℝ → ℝ → V) (h : Continuous fun z : ℝ × ℝ => f z.1 z.2) :
    (Continuous fun t : ℝ => f t 0) ∧ (∀ t, Continuous (f t)) := by
  constructor
  · have he : Continuous (fun t : ℝ => (t,(0:ℝ))) := continuous_id.prodMk continuous_const
    exact h.comp he
  · intro t
    have he : Continuous (fun s : ℝ => (t,s)) := continuous_const.prodMk continuous_id
    exact h.comp he

set_option maxHeartbeats 700000 in
theorem qCross_nearReferenceOpen24 {Q₀ : QMat24 X}
    (h₀ : Q₀ ∈ normalizedProductRays24 X)
    (E : ProbeMat24 →ₗ[ℝ] QMat24 X)
    (hE : ∀ a b, (E (qPlaneState24 a b)).IsHermitian ∧ realTrace24 (E (qPlaneState24 a b)) = 1)
    (hS : ∀ a b, E (qPlaneState24 a b) ∈ traceOneSeparableOpen24 X ↔
      qPlaneState24 a b ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool))
    (hC : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → ∀ S,
      groupedCutCone24 S X (E (qPlaneState24 a b)))
    {U : Set (DensityChartIdx24 X → ℝ)} (hU : IsOpen U)
    (hUc : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht
        (E (qPlaneState24 (cdArcA24 qCrossCenter24) (cdArcB24 qCrossCenter24))) ∈ U)
    {κ : Type*} [Fintype κ] (p : κ → MvPolynomial (DensityChartIdx24 X) ℝ)
    (hp : ∀ j, ∃ x, MvPolynomial.eval x (p j) ≠ 0)
    (hT : ∀ x ∈ U ∩ interior (chartSeparableOpen24 Q₀), ∀ j, 0 ≤ MvPolynomial.eval x (p j)) :
    ∃ O : Set (DensityChartIdx24 X → ℝ), IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∧
      ∀ x ∈ O, x ∉ chartSeparableOpen24 Q₀ ∧
        (∀ j, 0 < MvPolynomial.eval x (p j)) ∧
        ∀ S, x ∈ interior (chartGroupedOpen24 Q₀ S) ∧
          (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  classical
  have hH := normalizedProductRays_herm24 h₀
  have htT : realTrace24 Q₀ = 1 := h₀.choose_spec.choose_spec.2.2.2
  let B := densityChartCoordinates24 Q₀ hH htT
  let A (t s : ℝ) := B (E (qPlaneState24 (cdArcA24 t) (cdArcB24 t+s)))
  have hA (t s : ℝ) : densityChartPoint24 Q₀ (A t s) =
      E (qPlaneState24 (cdArcA24 t) (cdArcB24 t+s)) := by
    have he := hE (cdArcA24 t) (cdArcB24 t+s)
    have hh : E (qPlaneState24 (cdArcA24 t) (cdArcB24 t+s)) ∈ Set.range (densityChartPoint24 Q₀) := by
      rw [densityChartPoint_image24 hH htT]
      exact he
    obtain ⟨v,hv⟩ := hh
    change densityChartPoint24 Q₀ (B (E (qPlaneState24 (cdArcA24 t) (cdArcB24 t+s)))) = _
    rw [← hv,densityChartPoint_leftInverse24 hH htT]
  have hSep (t s : ℝ) : A t s ∈ chartSeparableOpen24 Q₀ ↔
      qPlaneState24 (cdArcA24 t) (cdArcB24 t+s) ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
    change densityChartPoint24 Q₀ (A t s) ∈ traceOneSeparableOpen24 X ↔ _
    rw [hA]
    exact hS _ _
  have hAcont : Continuous fun z : ℝ × ℝ => A z.1 z.2 := by
    letI : Module.Finite ℝ (QPlane24 → ℂ) := Module.Finite.pi
    letI : Module.Finite ℝ ProbeMat24 := Module.Finite.pi
    letI : Module.Finite ℝ (FullIdx24 X → ℂ) := Module.Finite.pi
    letI : Module.Finite ℝ (QMat24 X) := Module.Finite.pi
    have hc : Continuous fun z : ℝ × ℝ => qPlaneState24 (cdArcA24 z.1) (cdArcB24 z.1+z.2) := by
      have ht : (fun z : ℝ × ℝ => qPlaneState24 (cdArcA24 z.1) (cdArcB24 z.1+z.2)) =
          fun z => qPlaneState24 0 0 + cdArcA24 z.1 • (qPlaneState24 1 0 - qPlaneState24 0 0) +
            (cdArcB24 z.1+z.2) • (qPlaneState24 0 1 - qPlaneState24 0 0) := by
        funext z
        exact qPlane_linear_coordinatesOpen24 _ _
      rw [ht]
      have hAn : Continuous (fun t : ℝ => 2*t) := by fun_prop
      have hBn : Continuous (fun t : ℝ => 4*t*(1-t^2)) := by fun_prop
      have hD : Continuous (fun t : ℝ => 1+t^2) := by fun_prop
      have ha : Continuous cdArcA24 := hAn.div hD (fun _ => ne_of_gt (by positivity))
      have hb : Continuous cdArcB24 := hBn.div (hD.pow 2) (fun _ => ne_of_gt (by positivity))
      exact (continuous_const.add ((ha.comp continuous_fst).smul continuous_const)).add
        (((hb.comp continuous_fst).add continuous_snd).smul continuous_const)
    exact B.continuous_of_finiteDimensional.comp (E.continuous_of_finiteDimensional.comp hc)
  have ⟨hA0,hAt⟩ := continuous_arc_sectionsOpen24 A hAcont
  have hc0 : A qCrossCenter24 0 ∈ U := by simpa [A,B] using hUc hH htT
  have hnear : (fun t => A t 0) ⁻¹' U ∈ 𝓝 qCrossCenter24 :=
    hA0.continuousAt.preimage_mem_nhds (hU.mem_nhds hc0)
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hnear
  let η := min (ε/2) (min (qCrossCenter24/2) ((1-qCrossCenter24)/2))
  have hη : 0 < η := by
    exact lt_min (by positivity) (lt_min (by linarith [qCrossCenter_interval24.1])
      (by linarith [qCrossCenter_interval24.2]))
  have hηε : η ≤ ε/2 := min_le_left _ _
  have hηL : η ≤ qCrossCenter24/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηR : η ≤ (1-qCrossCenter24)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hu (t : ℝ) (ht : |t-qCrossCenter24| < η) :
      ∀ᶠ s in 𝓝 (0:ℝ), A t s ∈ U := by
    have ht₀ : A t 0 ∈ U := hεU (by simpa [Metric.mem_ball,Real.dist_eq] using
      (show |t-qCrossCenter24| < ε by linarith))
    exact (hAt t).continuousAt.preimage_mem_nhds (hU.mem_nhds ht₀)
  obtain ⟨r,hr,hpr⟩ := chartSeparable_chooseGenericOpen24 h₀ p hp
  let W (t s τ : ℝ) := (1-τ) • A t s + τ • r
  let T (j : κ) (t s τ : ℝ) := MvPolynomial.eval (W t s τ) (p j)
  have hrat (j : κ) := qMixedArc_linear_poly_nonzeroOpen24
    (fun i => (LinearMap.proj i).comp (B.comp E)) r (p j) (hpr j)
  choose D N hD hN hEval using hrat
  have hEval' (j : κ) (t s τ : ℝ) : cdMixedArcEval24 t s τ (N j) =
      (D j).eval t * T j t s τ := hEval j t s τ
  have hW_U {t s : ℝ} (h : A t s ∈ U) : ∀ᶠ τ in 𝓝 (0:ℝ), W t s τ ∈ U := by
    have hcon : Continuous (W t s) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact hcon.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [W] using h))
  have hbound : ∀ᶠ τ in 𝓝 (0:ℝ), τ < 1 :=
    continuousAt_id.eventually_lt continuousAt_const (by norm_num)
  have testNonneg {t s : ℝ} (hAin : A t s ∈ U) (hsep : A t s ∈ chartSeparableOpen24 Q₀) :
      ∀ᶠ τ in 𝓝 (0:ℝ), 0 < τ → ∀ j, 0 ≤ T j t s τ := by
    filter_upwards [hW_U hAin,hbound] with τ hWU hτ ht j
    exact hT _ ⟨hWU,chartSeparable_mixedInteriorOpen24 hsep hr ht hτ.le⟩ j
  have hLeft (t : ℝ) (ht : t ∈ Set.Ioo (qCrossCenter24-η) qCrossCenter24) :
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ τ in 𝓝 (0:ℝ), 0 < τ → ∀ j, 0 ≤ T j t s τ := by
    have ha : |t-qCrossCenter24| < η := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hl := qCrossCenter_left24 t ⟨by linarith [ht.1,qCrossCenter_interval24.1],ht.2⟩
    filter_upwards [hu t ha,hl] with s hsu hss
    exact testNonneg hsu ((hSep t s).mpr hss)
  have hRight (t : ℝ) (ht : t ∈ Set.Ioo qCrossCenter24 (qCrossCenter24+η)) :
      ∀ᶠ s in 𝓝 (0:ℝ), s < 0 → ∀ᶠ τ in 𝓝 (0:ℝ), 0 < τ → ∀ j, 0 ≤ T j t s τ := by
    have ha : |t-qCrossCenter24| < η := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hl := qCrossCenter_right24 t ⟨ht.1,by linarith [ht.2,qCrossCenter_interval24.2]⟩
    filter_upwards [hu t ha,hl] with s hsu hss hn
    exact testNonneg hsu ((hSep t s).mpr ((hss hn.ne).mpr hn))
  let G (t s : ℝ) := A t s ∈ U ∧
    (s > 0 → A t s ∉ chartSeparableOpen24 Q₀) ∧ ∀ S, A t s ∈ chartGroupedOpen24 Q₀ S
  have hG (t : ℝ) (ht : t ∈ Set.Ioo qCrossCenter24 (qCrossCenter24+η)) :
      ∀ᶠ s in 𝓝 (0:ℝ), G t s := by
    have ha : |t-qCrossCenter24| < η := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have ht0 : 0 < t := qCrossCenter_interval24.1.trans ht.1
    have ht1 : t < 1 := by linarith [ht.2,qCrossCenter_interval24.2]
    have hl := qCrossCenter_right24 t ⟨ht.1,ht1⟩
    have hamin : 0 ≤ cdArcA24 t := by unfold cdArcA24; positivity
    have ha1 : |cdArcA24 t| < 1 := by
      rw [abs_of_nonneg hamin]
      exact (sq_lt_sq₀ hamin zero_le_one).1 (by simpa using cdArcA24_sq_lt_one t ht0 ht1)
    have hAc : cdArcA24 t ^ 2 ≠ 1/2 := by
      have hm := qCrossCenter_strictMonoA24
        ⟨qCrossCenter_interval24.1.le,qCrossCenter_interval24.2.le⟩ ⟨ht0.le,ht1.le⟩ ht.1
      have hb : 0 ≤ cdArcA24 qCrossCenter24 := by have hh := qCrossCenter_interval24.1; unfold cdArcA24; positivity
      have hh := (sq_lt_sq₀ hb hamin).2 hm
      rw [qCrossCenter_sq24] at hh
      exact hh.ne'
    have hb1 := cdArcB24_lt_one_of_off_center t ht0 ht1 hAc
    have hb0 := cdArcB24_pos t ht0 ht1
    have hbu : ∀ᶠ s in 𝓝 (0:ℝ), cdArcB24 t+s < 1 :=
      (continuous_const.add continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using hb1)
    have hbl : ∀ᶠ s in 𝓝 (0:ℝ), -1 < cdArcB24 t+s :=
      continuousAt_const.eventually_lt (continuous_const.add continuous_id).continuousAt
        (by simpa using (show -1<cdArcB24 t by linarith))
    filter_upwards [hu t ha,hl,hbu,hbl] with s hsu hss hbs hbs'
    refine ⟨hsu,fun hn hh => (not_lt_of_ge hn.le) ((hss hn.ne').mp ((hSep t s).mp hh)),?_⟩
    intro S
    change groupedCutCone24 S X (densityChartPoint24 Q₀ (A t s))
    rw [hA]
    exact hC _ _ ha1.le ((abs_lt.mpr ⟨hbs',hbs⟩).le) S
  obtain ⟨t,ht,s,hs,hG',hTest⟩ := strictMixedArcTests24 D N hD hN T hEval'
    (show qCrossCenter24-η<qCrossCenter24 by linarith)
    (show qCrossCenter24<qCrossCenter24+η by linarith) hLeft hRight G hG
  have hout := chartSeparable_mixedExteriorOpen24 (r:=r) h₀ (hG'.2.1 hs)
  obtain ⟨τ,hτ,hh⟩ := exists_small_positive24
    (hTest.and ((hW_U hG'.1).and (hout.and hbound)))
  let O := (U ∩ (chartSeparableOpen24 Q₀)ᶜ) ∩
    ((⋂ j, {x | 0 < MvPolynomial.eval x (p j)}) ∩ ⋂ S : Finset P, interior (chartGroupedOpen24 Q₀ S))
  have hO : IsOpen O := (hU.inter (chartSeparable_closedOpen24 h₀).isOpen_compl).inter
    ((isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_qPolynomial24 (p j)))).inter
      (isOpen_iInter_of_finite (fun S : Finset P => isOpen_interior)))
  have hmem : W t s τ ∈ O := by
    refine ⟨⟨hh.2.1,hh.2.2.1⟩,Set.mem_iInter.mpr (hh.1 hτ),Set.mem_iInter.mpr ?_⟩
    intro S
    exact (chartGrouped_convexOpen24 Q₀ S).combo_self_interior_mem_interior (hG'.2.2 S)
      ((interior_mono (chartSep_subset_groupedOpen24 S)) hr)
      (sub_nonneg.mpr hh.2.2.2.le) hτ (sub_add_cancel 1 τ)
  refine ⟨O,hO,⟨W t s τ,hmem⟩,fun x hx => hx.1.1,?_⟩
  intro x hx
  exact ⟨hx.1.2,Set.mem_iInter.mp hx.2.1,fun S =>
    ⟨Set.mem_iInter.mp hx.2.2 S,chartGroupedInterior_strictOpen24 hH htT S (Set.mem_iInter.mp hx.2.2 S)⟩⟩

end
end ChenDokovic


namespace ChenDokovic
open scoped Matrix BigOperators Matrix.Norms.Elementwise ComplexOrder
noncomputable section
variable {A : Type*} [Fintype A]
variable (Y : Fin 3 ⊕ A → Type*) [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)]
variable [∀ i,Nonempty (Y i)]
variable (e : (i : Fin 3) → Bool ↪ Y (.inl i))
variable (w : (i : A) → Y (.inr i))
attribute [local instance] Classical.propDecidable

def actualArcLocalEmbedding24 (i : Fin 3 ⊕ A) : AncQubit24 A i ↪ Y i :=
  match i with
  | .inl j => e j
  | .inr a => ⟨fun _ => w a,fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩

def actualArcEmbeddingOpen24 : ProbeMat24 →ₗ[ℝ] QMat24 Y where
  toFun M := localEmbed24 (actualArcLocalEmbedding24 Y e w) (ancEmbed24 M)
  map_add' M N := by
    ext x y
    simp only [Matrix.add_apply,localEmbed24]
    split_ifs <;> simp [ancEmbed24,Matrix.submatrix,Matrix.add_apply]
  map_smul' r M := by
    ext x y
    simp only [Matrix.smul_apply,localEmbed24]
    split_ifs <;> simp [ancEmbed24,Matrix.submatrix,Matrix.smul_apply]


theorem actualArcEmbedding_traceHermOpen24 (a b : ℝ) :
    (actualArcEmbeddingOpen24 Y e w (qPlaneState24 a b)).IsHermitian ∧
      realTrace24 (actualArcEmbeddingOpen24 Y e w (qPlaneState24 a b)) = 1 := by
  let F := actualArcLocalEmbedding24 Y e w
  let Q := qPlaneState24 a b
  change (localEmbed24 F (ancEmbed24 Q)).IsHermitian ∧
    realTrace24 (localEmbed24 F (ancEmbed24 Q)) = 1
  refine ⟨localEmbed24_hermitian F _ ?_,?_⟩
  · ext x y
    exact (qPlaneState24_hermitian a b).apply _ _
  · unfold realTrace24
    rw [LinearMap.comp_apply,Matrix.traceLinearMap_apply,localEmbed24_trace]
    letI : DecidableEq (Fin 3 ⊕ A) := fun a b => Classical.propDecidable (a = b)
    have ht : (ancEmbed24 (A:=A) Q).trace = 1 := by
      change (∑ i, Q (ancEquiv24 i) (ancEquiv24 i)) = 1
      exact (Equiv.sum_comp ancEquiv24 (fun i => Q i i)).trans
        (qXState24_trace _)
    have hT : Complex.reLm ((ancEmbed24 (A:=A) Q).trace) = 1 := by rw [ht]; rfl
    convert hT using 1 <;> rfl

theorem actualArcEmbedding_coneOpen24 (a b : ℝ) :
    actualArcEmbeddingOpen24 Y e w (qPlaneState24 a b) ∈ traceOneSeparableOpen24 Y ↔
      qPlaneState24 a b ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  let F := actualArcLocalEmbedding24 Y e w
  let Q := qPlaneState24 a b
  rw [show actualArcEmbeddingOpen24 Y e w Q ∈ traceOneSeparableOpen24 Y ↔
      localEmbed24 F (ancEmbed24 Q) ∈ multiSeparableCone24 Y from
      and_iff_right (actualArcEmbedding_traceHermOpen24 Y e w a b).2]
  refine ⟨fun h => ?_,fun h => localEmbed_cone24 F (ancEmbed_cone24 (A:=A) h)⟩
  have hn := localCompress_cone24 F h
  rw [localCompress_embed24] at hn
  exact (ancEmbed_cone_iff24 Q).mp hn

theorem actualArcEmbedding_cutOpen24 (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (S : Finset (Fin 3 ⊕ A)) :
    groupedCutCone24 S Y (actualArcEmbeddingOpen24 Y e w (qPlaneState24 a b)) := by
  let Q := qPlaneState24 a b
  have hcut : ∀ σ, qFixedCutCone σ Q := by
    apply qXState_all_fixed_cuts24
    intro j
    fin_cases j <;> simp [ha,hb]
  exact localEmbed24_groupedCone _ _ (ancEmbed_groupedCone24 S (qFixed_all_grouped24 Q hcut _))

theorem qCD_open_nearEmbeddedReference24 {Q₀ : QMat24 Y}
    (h₀ : Q₀ ∈ normalizedProductRays24 Y)
    {U : Set (DensityChartIdx24 Y → ℝ)} (hU : IsOpen U)
    (hUc : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht
        (actualArcEmbeddingOpen24 Y e w
          (qPlaneState24 (cdArcA24 qCrossCenter24) (cdArcB24 qCrossCenter24))) ∈ U)
    {κ : Type*} [Fintype κ] (p : κ → MvPolynomial (DensityChartIdx24 Y) ℝ)
    (hp : ∀ j, ∃ x, MvPolynomial.eval x (p j) ≠ 0)
    (hT : ∀ x ∈ U ∩ interior (chartSeparableOpen24 Q₀), ∀ j, 0 ≤ MvPolynomial.eval x (p j)) :
    ∃ O : Set (DensityChartIdx24 Y → ℝ), IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∧
      ∀ x ∈ O, x ∉ chartSeparableOpen24 Q₀ ∧
        (∀ j, 0 < MvPolynomial.eval x (p j)) ∧
        ∀ S, x ∈ interior (chartGroupedOpen24 Q₀ S) ∧
          (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef :=
  qCross_nearReferenceOpen24 h₀ (actualArcEmbeddingOpen24 Y e w)
    (actualArcEmbedding_traceHermOpen24 Y e w) (actualArcEmbedding_coneOpen24 Y e w)
    (actualArcEmbedding_cutOpen24 Y e w) hU hUc p hp hT

end
end ChenDokovic
#print axioms ChenDokovic.qCD_open_nearEmbeddedReference24

#print axioms ChenDokovic.qCross_nearReferenceOpen24
#print axioms ChenDokovic.actualArcEmbedding_traceHermOpen24
