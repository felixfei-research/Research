import AnyPureProductTarget24

namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
open Filter
variable {P : Type*} [Fintype P] [DecidableEq P] {Y : P → Type*}
variable [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (Y i)]

theorem qCD_open_anyPureProduct_fromArc24 {Q₀ : QMat24 Y}
    (h₀ : Q₀ ∈ normalizedProductRays24 Y)
    (Em : ProbeMat24 →ₗ[ℝ] QMat24 Y)
    (hE : ∀ a b, (Em (qPlaneState24 a b)).IsHermitian ∧ realTrace24 (Em (qPlaneState24 a b)) = 1)
    (hS : ∀ a b, Em (qPlaneState24 a b) ∈ traceOneSeparableOpen24 Y ↔
      qPlaneState24 a b ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool))
    (hC : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → ∀ S,
      groupedCutCone24 S Y (Em (qPlaneState24 a b)))
    (v : ∀ i, EuclideanSpace ℂ (Y i)) (hv : ∀ i, ‖v i‖ = 1)
    {U : Set (ChartVec24 Y)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht (multiProductRankOne24 (fun i x => v i x)) ∈ U)
    {κ : Type*} [Fintype κ] (p : κ → MvPolynomial (DensityChartIdx24 Y) ℝ)
    (hp : ∀ j, ∃ x, MvPolynomial.eval x (p j) ≠ 0)
    (hT : ∀ x ∈ U ∩ interior (chartSeparableOpen24 Q₀), ∀ j, 0 ≤ MvPolynomial.eval x (p j)) :
    ∃ (z : ChartVec24 Y) (ε : ℝ), 0<ε ∧ Metric.ball z ε ⊆ U ∧
      ∀ x ∈ Metric.ball z ε, x ∉ chartSeparableOpen24 Q₀ ∧
        (∀ j, 0 < MvPolynomial.eval x (p j)) ∧
        ∀ S, x ∈ interior (chartGroupedOpen24 Q₀ S) ∧
          (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  classical
  have hH := normalizedProductRays_herm24 h₀
  have ht : realTrace24 Q₀ = 1 := h₀.choose_spec.choose_spec.2.2.2
  let xref := densityChartCoordinates24 Q₀ hH ht
    (Em (qPlaneState24 (cdArcA24 qCrossCenter24) (cdArcB24 qCrossCenter24)))
  obtain ⟨V,a,δ,hδ,hL,hR,hDx,hUx⟩ :=
    productMotion_toPureOpen24 Q₀ hH ht xref v hv hU (hUπ hH ht)
  let E := productMotionLinearOpen24 V a δ
  let E' := productMotionInverseOpen24 V a δ
  let F := projectiveChart24 Q₀ hH ht E
  let D := projectiveDen24 Q₀ E
  let W := {x | 0 < D x ∧ F x ∈ U}
  have hMoveH := productMotion_hermOpen24 V a δ
  have hE' := productMotionInv_hermOpen24 V a δ
  have hl : Function.LeftInverse E' E := productMotion_leftInverseOpen24 V a hL hR hδ
  have hr : Function.LeftInverse E E' := productMotion_rightInverseOpen24 V a hL hR hδ
  have hDen {x : ChartVec24 Y} (hx : x ∈ W) : 0 < D x := hx.1
  have hWx : xref ∈ W := ⟨hDx,hUx⟩
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hDx,hFx⟩
    have hd : Continuous D := projectiveDen_continuousOpen24 Q₀ E
    have hf : ContinuousAt F x := projectiveChart_continuousAtOpen24 Q₀ hH ht E x hDx.ne'
    exact (continuousAt_const.eventually_lt (hd.continuousAt (x:=x)) hDx).and
      (hf.preimage_mem_nhds (hU.mem_nhds hFx))
  have hPull (j : κ) := projectiveChart_pullbackNonzeroOpen24 Q₀ hH ht E E' hMoveH hE' hl hr hW
    ⟨xref,hWx⟩ (fun _ h => hDen h) (p j) (hp j)
  choose n q hq hEval using hPull
  have sep_iff (x : ChartVec24 Y) (hx : x ∈ W) :
      F x ∈ chartSeparableOpen24 Q₀ ↔ x ∈ chartSeparableOpen24 Q₀ :=
    productMotion_projectiveSep_iffOpen24 Q₀ hH ht V a hL hR hδ x (hDen hx)
  have cut_hold (x : ChartVec24 Y) (hx : x ∈ W) (S : Finset P)
      (hc : x ∈ chartGroupedOpen24 Q₀ S) : F x ∈ chartGroupedOpen24 Q₀ S :=
    productMotion_projectiveCutOpen24 Q₀ hH ht V a x (hDen hx) S hc
  let Ugood := W ∩ interior (chartSeparableOpen24 Q₀)
  have ho : IsOpen (F '' Ugood) := projectiveChart_imageOpen24 Q₀ hH ht E E' hMoveH hE' hl hr
    (hW.inter isOpen_interior) (fun _ hx => hDen hx.1)
  have hsub : F '' Ugood ⊆ chartSeparableOpen24 Q₀ := by
    rintro y ⟨x,hx,rfl⟩
    exact (sep_iff x hx.1).mpr (interior_subset hx.2)
  have hqNonneg (x : ChartVec24 Y) (hx : x ∈ W ∩ interior (chartSeparableOpen24 Q₀)) (j : κ) :
      0 ≤ MvPolynomial.eval x (q j) := by
    have hi : F x ∈ interior (chartSeparableOpen24 Q₀) :=
      mem_interior.mpr ⟨F '' Ugood,hsub,ho,⟨x,hx,rfl⟩⟩
    rw [hEval j x (hDen hx.1)]
    exact mul_nonneg (pow_nonneg (hDen hx.1).le _) (hT _ ⟨hx.1.2,hi⟩ j)
  obtain ⟨O,hO,hOn,hOW,hOut⟩ := qCross_nearReferenceOpen24 h₀ Em hE hS hC hW
    (fun _ _ => hWx) q hq hqNonneg
  let OF := F '' O
  have hOF : IsOpen OF := projectiveChart_imageOpen24 Q₀ hH ht E E' hMoveH hE' hl hr hO
    (fun _ hx => hDen (hOW hx))
  have hOFSub : OF ⊆ U := by
    rintro y ⟨x,hx,rfl⟩
    exact (hOW hx).2
  have hOcut (S : Finset (P)) : OF ⊆ chartGroupedOpen24 Q₀ S := by
    rintro y ⟨x,hx,rfl⟩
    exact cut_hold x (hOW hx) S (interior_subset ((hOut x hx).2.2 S).1)
  obtain ⟨z,hz⟩ := hOn.image F
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOF z hz
  refine ⟨z,ε,hε,hball.trans hOFSub,?_⟩
  intro y hy
  have hyo := hball hy
  obtain ⟨x,hx,rfl⟩ := hyo
  have hX := hOut x hx
  have hWx' := hOW hx
  refine ⟨fun hs => hX.1 ((sep_iff x hWx').mp hs),?_,?_⟩
  · intro j
    have hqpos := hX.2.1 j
    rw [hEval j x (hDen hWx')] at hqpos
    exact pos_of_mul_pos_right hqpos (pow_pos (hDen hWx') _).le
  · intro S
    have hi : F x ∈ interior (chartGroupedOpen24 Q₀ S) :=
      mem_interior.mpr ⟨OF,hOcut S,hOF,⟨x,hx,rfl⟩⟩
    exact ⟨hi,chartGroupedInterior_strictOpen24 hH ht S hi⟩

end
end ChenDokovic
#print axioms ChenDokovic.qCD_open_anyPureProduct_fromArc24

namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {Y : P → Type*}
variable [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] [∀ i,Nonempty (Y i)]

def unReindexLinearOpen24 (d : Q ≃ P) : QMat24 (fun i => Y (d i)) →ₗ[ℝ] QMat24 Y where
  toFun M := M.submatrix (Equiv.piCongrLeft Y d).symm (Equiv.piCongrLeft Y d).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma unReindexLinear_hermOpen24 (d : Q ≃ P) (M : QMat24 (fun i => Y (d i)))
    (hM : M.IsHermitian) : (unReindexLinearOpen24 d M).IsHermitian := by
  ext x y
  exact hM.apply _ _

lemma unReindexLinear_traceOpen24 (d : Q ≃ P) (M : QMat24 (fun i => Y (d i))) :
    realTrace24 (unReindexLinearOpen24 d M) = realTrace24 M := by
  rw [realTrace_constEqOpen24 _ inferInstance,realTrace_constEqOpen24 _ inferInstance]
  congr 1
  exact (Equiv.piCongrLeft Y d).symm.sum_comp (fun i => M i i)

lemma unReindexLinear_cone_iffOpen24 (d : Q ≃ P) {M : QMat24 (fun i => Y (d i))} :
    unReindexLinearOpen24 d M ∈ multiSeparableCone24 Y ↔
      M ∈ multiSeparableCone24 (fun i => Y (d i)) := by
  refine ⟨fun h => ?_, unReindexCone24 Y d⟩
  have hh := reindexCone24 Y d h
  have hE : (unReindexLinearOpen24 d M).submatrix (Equiv.piCongrLeft Y d) (Equiv.piCongrLeft Y d) = M := by
    ext i j
    simp [unReindexLinearOpen24,Matrix.submatrix]
  rwa [hE] at hh

lemma unReindexLinear_traceOneCone_iffOpen24 (d : Q ≃ P) {M : QMat24 (fun i => Y (d i))} :
    unReindexLinearOpen24 d M ∈ traceOneSeparableOpen24 Y ↔
      M ∈ traceOneSeparableOpen24 (fun i => Y (d i)) := by
  change (realTrace24 _ = 1 ∧ _ ∈ multiSeparableCone24 Y) ↔ (_ ∧ _)
  rw [unReindexLinear_traceOpen24,unReindexLinear_cone_iffOpen24]

def cutIndexSplitOpen24 (j : Fin 3 ↪ P) : Fin 3 ⊕ {i : P // i ∉ Set.range j} ≃ P :=
  (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range j))

lemma cutIndexSplit_inlOpen24 (j : Fin 3 ↪ P) (i : Fin 3) :
    cutIndexSplitOpen24 j (.inl i) = j i := rfl

theorem qCD_OpenBall_multipartite24
    (j : Fin 3 ↪ P) (hj : ∀ i, Nontrivial (Y (j i)))
    {Q₀ : QMat24 Y} (h₀ : Q₀ ∈ normalizedProductRays24 Y)
    (v : ∀ i, EuclideanSpace ℂ (Y i)) (hv : ∀ i, ‖v i‖=1)
    {U : Set (ChartVec24 Y)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht (multiProductRankOne24 (fun i x => v i x)) ∈ U)
    {κ : Type*} [Fintype κ] (p : κ → MvPolynomial (DensityChartIdx24 Y) ℝ)
    (hT : ∀ x ∈ U ∩ interior (chartSeparableOpen24 Q₀), ∀ j, 0 ≤ MvPolynomial.eval x (p j)) :
    ∃ (z : ChartVec24 Y) (ε : ℝ), 0 < ε ∧ Metric.ball z ε ⊆ U ∧
      ∀ x ∈ Metric.ball z ε, x ∉ chartSeparableOpen24 Q₀ ∧
        (∀ j, (∃ y, MvPolynomial.eval y (p j) ≠ 0) → 0 < MvPolynomial.eval x (p j)) ∧
        ∀ S, x ∈ interior (chartGroupedOpen24 Q₀ S) ∧
          (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  classical
  let A := {i : P // i ∉ Set.range j}
  let d : Fin 3 ⊕ A ≃ P := cutIndexSplitOpen24 j
  let Z := fun i : Fin 3 ⊕ A => Y (d i)
  have hne (i : Fin 3) : Nontrivial (Z (.inl i)) := hj i
  let e : (i : Fin 3) → Bool ↪ Z (.inl i) := by
    intro i
    letI := hne i
    let hp := exists_pair_ne (Z (.inl i))
    let u := Classical.choose hp
    let v := Classical.choose (Classical.choose_spec hp)
    have hun : u ≠ v := Classical.choose_spec (Classical.choose_spec hp)
    refine ⟨fun b => if b then u else v,?_⟩
    intro b c h
    cases b <;> cases c <;> simp_all
  let w : (i : A) → Z (.inr i) := fun _ => Classical.choice inferInstance
  let Em : ProbeMat24 →ₗ[ℝ] QMat24 Y :=
    (unReindexLinearOpen24 d).comp (actualArcEmbeddingOpen24 Z e w)
  have he (a b : ℝ) : (Em (qPlaneState24 a b)).IsHermitian ∧
      realTrace24 (Em (qPlaneState24 a b)) = 1 := by
    obtain ⟨hH,ht⟩ := actualArcEmbedding_traceHermOpen24 Z e w a b
    refine ⟨unReindexLinear_hermOpen24 d _ hH,?_⟩
    change realTrace24 (unReindexLinearOpen24 d (actualArcEmbeddingOpen24 Z e w _)) = 1
    rwa [unReindexLinear_traceOpen24]
  have hs (a b : ℝ) : Em (qPlaneState24 a b) ∈ traceOneSeparableOpen24 Y ↔
      qPlaneState24 a b ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
    change unReindexLinearOpen24 d (actualArcEmbeddingOpen24 Z e w _) ∈ traceOneSeparableOpen24 Y ↔ _
    exact unReindexLinear_traceOneCone_iffOpen24 d |>.trans (actualArcEmbedding_coneOpen24 Z e w a b)
  have hc (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (S : Finset P) :
      groupedCutCone24 S Y (Em (qPlaneState24 a b)) :=
    unReindexGroupedCut24 Y d S (actualArcEmbedding_cutOpen24 Z e w a b ha hb (relabelCut24 d S))
  let I := {i : κ // ∃ y, MvPolynomial.eval y (p i) ≠ 0}
  letI : Fintype I := Fintype.ofFinite _
  obtain ⟨z,ε,hε,hU',h⟩ := qCD_open_anyPureProduct_fromArc24 h₀ Em he hs hc v hv hU hUπ
    (fun i : I => p i) (fun i => i.2) (fun x hx i => hT x hx i)
  refine ⟨z,ε,hε,hU',?_⟩
  intro x hx
  obtain ⟨hn,hp,hc⟩ := h x hx
  exact ⟨hn,fun i hi => hp ⟨i,hi⟩,hc⟩

end
end ChenDokovic
#print axioms ChenDokovic.qCD_OpenBall_multipartite24
