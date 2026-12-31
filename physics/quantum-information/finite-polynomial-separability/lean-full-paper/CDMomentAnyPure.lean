import CDMomentChartMap

namespace ChenDokovic
open Filter Set
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

theorem productMotion_projectiveStrictPPT (Q₀ : QMat24 X) (hH : Q₀.IsHermitian)
    (ht : realTrace24 Q₀=1) (U : LocalMaps24 X) (a : FullIdx24 X)
    (hL : ∀ i,(U i)ᴴ*U i=1) {δ : ℝ} (hδ : 0<δ)
    (x : ChartVec24 X) (hx : 0<projectiveDen24 Q₀ (productMotionLinearOpen24 U a δ) x)
    (hP : ∀ S, (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef) :
    ∀ S, (multiPartialTranspose24 S (densityChartPoint24 Q₀
      (projectiveChart24 Q₀ hH ht (productMotionLinearOpen24 U a δ) x))).PosDef := by
  intro S
  rw [projectiveChart_pointOpen24 Q₀ hH ht _ (productMotion_hermOpen24 U a δ) x hx.ne']
  change (multiPartialTranspose24 S (((projectiveDen24 Q₀ (productMotionLinearOpen24 U a δ) x)⁻¹:ℝ) •
    localCongruence24 U (filterRaw24 a (densityChartPoint24 Q₀ x) δ))).PosDef
  rw [show ∀ (r : ℝ) (M : QMat24 X), multiPartialTranspose24 S (r • M) =
    r • multiPartialTranspose24 S M from fun r M=>multiPT_smul24 S (r:ℂ) M]
  exact (localCongruence_unitary_strictPPT24 U hL ((filterRaw_strictPPT_iff24 a hδ _).mpr hP) S).smul
    (α:=ℝ) (inv_pos.mpr hx)

theorem chartMoment_anyPure_open {Q₀ : QMat24 X} (h₀ : Q₀∈normalizedProductRays24 X)
    (E₀ : CDBipartite.V25→ₗ[ℝ] QMat24 X)
    (hE₀ : ∀ m : CDBipartite.V25, m 0=1 → (E₀ m).IsHermitian ∧ realTrace24 (E₀ m)=1)
    (hS₀ : ∀ m : CDBipartite.V25, m 0=1 → (E₀ m∈traceOneSeparableOpen24 X ↔ m∈CDBipartite.moments))
    (v : ∀ i, EuclideanSpace ℂ (X i)) (hv : ∀ i, ‖v i‖=1)
    {U : Set (ChartVec24 X)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht (multiProductRankOne24 (fun i x=>v i x))∈U)
    {K : Type*} [Fintype K] (p : K→MvPolynomial (DensityChartIdx24 X) ℝ)
    (hp : ∀ j,∃ x,MvPolynomial.eval x (p j)≠0)
    (hT : ∀ x∈U∩interior (chartSeparableOpen24 Q₀),∀ j,0≤MvPolynomial.eval x (p j)) :
    ∃ (z : ChartVec24 X) (ε : ℝ), 0<ε ∧ Metric.ball z ε⊆U ∧
      ∀ x∈Metric.ball z ε, x∉chartSeparableOpen24 Q₀ ∧
        (∀ j,0<MvPolynomial.eval x (p j)) ∧
        ∀ S,(multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  classical
  have hH := normalizedProductRays_herm24 h₀
  have ht : realTrace24 Q₀=1 := h₀.choose_spec.choose_spec.2.2.2
  let xref := densityChartCoordinates24 Q₀ hH ht (E₀ CDBipartite.momentL)
  obtain ⟨V,a,δ,hδ,hL,hR,hDx,hUx⟩ :=
    productMotion_toPureOpen24 Q₀ hH ht xref v hv hU (hUπ hH ht)
  let E := productMotionLinearOpen24 V a δ
  let E' := productMotionInverseOpen24 V a δ
  let F := projectiveChart24 Q₀ hH ht E
  let D := projectiveDen24 Q₀ E
  let W := {x | 0<D x ∧ F x∈U}
  have hE := productMotion_hermOpen24 V a δ
  have hE' := productMotionInv_hermOpen24 V a δ
  have hl : Function.LeftInverse E' E := productMotion_leftInverseOpen24 V a hL hR hδ
  have hr : Function.LeftInverse E E' := productMotion_rightInverseOpen24 V a hL hR hδ
  have hDen {x : ChartVec24 X} (hx : x∈W) : 0<D x := hx.1
  have hWx : xref∈W := ⟨hDx,hUx⟩
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hDx,hFx⟩
    have hd : Continuous D := projectiveDen_continuousOpen24 Q₀ E
    have hf : ContinuousAt F x := projectiveChart_continuousAtOpen24 Q₀ hH ht E x hDx.ne'
    exact (continuousAt_const.eventually_lt (hd.continuousAt (x:=x)) hDx).and
      (hf.preimage_mem_nhds (hU.mem_nhds hFx))
  have hPull (j : K) := projectiveChart_pullbackNonzeroOpen24 Q₀ hH ht E E' hE hE' hl hr hW
    ⟨xref,hWx⟩ (fun _ h=>hDen h) (p j) (hp j)
  choose n q hq hEval using hPull
  have sep_iff (x : ChartVec24 X) (hx : x∈W) :
      F x∈chartSeparableOpen24 Q₀ ↔ x∈chartSeparableOpen24 Q₀ :=
    productMotion_projectiveSep_iffOpen24 Q₀ hH ht V a hL hR hδ x (hDen hx)
  let Ugood := W∩interior (chartSeparableOpen24 Q₀)
  have ho : IsOpen (F '' Ugood) := projectiveChart_imageOpen24 Q₀ hH ht E E' hE hE' hl hr
    (hW.inter isOpen_interior) (fun _ hx=>hDen hx.1)
  have hsub : F '' Ugood⊆chartSeparableOpen24 Q₀ := by
    rintro y ⟨x,hx,rfl⟩
    exact (sep_iff x hx.1).mpr (interior_subset hx.2)
  have hqNonneg (x : ChartVec24 X) (hx : x∈W∩interior (chartSeparableOpen24 Q₀)) (j : K) :
      0≤MvPolynomial.eval x (q j) := by
    have hi : F x∈interior (chartSeparableOpen24 Q₀) :=
      mem_interior.mpr ⟨F '' Ugood,hsub,ho,⟨x,hx,rfl⟩⟩
    rw [hEval j x (hDen hx.1)]
    exact mul_nonneg (pow_nonneg (hDen hx.1).le _) (hT _ ⟨hx.1.2,hi⟩ j)
  obtain ⟨O,hO,hOn,hOW,hOut⟩ := chartMoment_open_nearReference h₀ E₀ hE₀ hS₀ hW
    (fun _ _=>hWx) q hq hqNonneg
  let OF := F '' O
  have hOF : IsOpen OF := projectiveChart_imageOpen24 Q₀ hH ht E E' hE hE' hl hr hO
    (fun _ hx=>hDen (hOW hx))
  have hOFSub : OF⊆U := by
    rintro y ⟨x,hx,rfl⟩
    exact (hOW hx).2
  obtain ⟨z,hz⟩ := hOn.image F
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOF z hz
  refine ⟨z,ε,hε,hball.trans hOFSub,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hball hy
  have hX := hOut x hx
  have hWx' := hOW hx
  refine ⟨fun hs=>hX.1 ((sep_iff x hWx').mp hs),?_,?_⟩
  · intro j
    have hqpos := hX.2.1 j
    rw [hEval j x (hDen hWx')] at hqpos
    exact pos_of_mul_pos_right hqpos (pow_pos (hDen hWx') _).le
  · exact productMotion_projectiveStrictPPT Q₀ hH ht V a hL hδ x (hDen hWx') hX.2.2

theorem CD_bipartite_open_anyPure {Q₀ : QMat24 X} (h₀ : Q₀∈normalizedProductRays24 X)
    (e : Fin 2 ≃ CDBipartite.Active X) (r s : ℕ)
    (e0 : X (e 0).val ≃ Fin (r+1)) (e1 : X (e 1).val ≃ Fin (s+1)) (h : 2<r*s)
    (v : ∀ i, EuclideanSpace ℂ (X i)) (hv : ∀ i, ‖v i‖=1)
    {U : Set (ChartVec24 X)} (hU : IsOpen U)
    (hUπ : ∀ (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1),
      densityChartCoordinates24 Q₀ hH ht (multiProductRankOne24 (fun i x=>v i x))∈U)
    {K : Type*} [Fintype K] (p : K→MvPolynomial (DensityChartIdx24 X) ℝ)
    (hp : ∀ j,∃ x,MvPolynomial.eval x (p j)≠0)
    (hT : ∀ x∈U∩interior (chartSeparableOpen24 Q₀),∀ j,0≤MvPolynomial.eval x (p j)) :
    ∃ (z : ChartVec24 X) (ε : ℝ), 0<ε ∧ Metric.ball z ε⊆U ∧
      ∀ x∈Metric.ball z ε, x∉chartSeparableOpen24 Q₀ ∧
        (∀ j,0<MvPolynomial.eval x (p j)) ∧
        ∀ S,(multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  obtain ⟨E,hE,hS⟩ := actualMomentChartMap h₀ e r s e0 e1 h
  exact chartMoment_anyPure_open h₀ E (fun m hm=>⟨(hE m).1,(hE m).2.trans hm⟩)
    (fun m _=>hS m) v hv hU hUπ p hp hT

#print axioms CD_bipartite_open_anyPure
end
end ChenDokovic
