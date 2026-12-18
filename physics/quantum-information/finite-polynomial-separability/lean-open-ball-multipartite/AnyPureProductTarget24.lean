
import NearEmbeddedReference24
namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
open Filter
variable {P : Type*} [Fintype P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

abbrev ChartVec24 (X : P → Type*) [∀ i,Fintype (X i)] := DensityChartIdx24 X → ℝ

def projectiveDen24 (Q₀ : QMat24 X) (A : QMat24 X →ₗ[ℝ] QMat24 X) (x : ChartVec24 X) : ℝ :=
  realTrace24 (A (densityChartPoint24 Q₀ x))

def projectiveChart24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (A : QMat24 X →ₗ[ℝ] QMat24 X) (x : ChartVec24 X) : ChartVec24 X :=
  densityChartCoordinates24 Q₀ hH ht ((projectiveDen24 Q₀ A x)⁻¹ • A (densityChartPoint24 Q₀ x))

lemma densityChart_rightInverse_open24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    {M : QMat24 X} (hM : M.IsHermitian) (hMt : realTrace24 M=1) :
    densityChartPoint24 Q₀ (densityChartCoordinates24 Q₀ hH ht M) = M := by
  have h : M ∈ Set.range (densityChartPoint24 Q₀) := by
    rw [densityChartPoint_image24 hH ht]
    exact ⟨hM,hMt⟩
  obtain ⟨x,rfl⟩ := h
  rw [densityChartPoint_leftInverse24 hH ht]

lemma densityChart_hermitianTraceOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (x : ChartVec24 X) : (densityChartPoint24 Q₀ x).IsHermitian ∧ realTrace24 (densityChartPoint24 Q₀ x)=1 := by
  have hh : densityChartPoint24 Q₀ x ∈ Set.range (densityChartPoint24 Q₀) := ⟨x,rfl⟩
  rw [densityChartPoint_image24 hH ht] at hh
  exact hh

lemma projectiveChart_pointOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (A : QMat24 X →ₗ[ℝ] QMat24 X) (hA : ∀ M, M.IsHermitian → (A M).IsHermitian)
    (x : ChartVec24 X) (hx : projectiveDen24 Q₀ A x ≠ 0) :
    densityChartPoint24 Q₀ (projectiveChart24 Q₀ hH ht A x) =
      (projectiveDen24 Q₀ A x)⁻¹ • A (densityChartPoint24 Q₀ x) := by
  apply densityChart_rightInverse_open24 Q₀ hH ht
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,star_trivial,
      (hA _ (densityChart_hermitianTraceOpen24 Q₀ hH ht x).1).eq]
  · rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hx

lemma projectiveDen_continuousOpen24 (Q₀ : QMat24 X) (A : QMat24 X →ₗ[ℝ] QMat24 X) :
    Continuous (projectiveDen24 Q₀ A) := by
  letI : Module.Finite ℝ (FullIdx24 X → ℂ) := Module.Finite.pi
  letI : Module.Finite ℝ (QMat24 X) := Module.Finite.pi
  exact realTrace24.continuous_of_finiteDimensional.comp
    (A.continuous_of_finiteDimensional.comp (densityChartPoint_continuous24 Q₀))

lemma projectiveChart_continuousAtOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (A : QMat24 X →ₗ[ℝ] QMat24 X) (x : ChartVec24 X)
    (hx : projectiveDen24 Q₀ A x ≠ 0) : ContinuousAt (projectiveChart24 Q₀ hH ht A) x := by
  letI : Module.Finite ℝ (FullIdx24 X → ℂ) := Module.Finite.pi
  letI : Module.Finite ℝ (QMat24 X) := Module.Finite.pi
  have hd := (projectiveDen_continuousOpen24 Q₀ A).continuousAt (x:=x)
  have hA := (A.continuous_of_finiteDimensional.comp (densityChartPoint_continuous24 Q₀)).continuousAt (x:=x)
  exact (densityChartCoordinates24 Q₀ hH ht).continuous_of_finiteDimensional.continuousAt.comp
    ((hd.inv₀ hx).smul hA)

theorem projectiveChart_inverseOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (A B : QMat24 X →ₗ[ℝ] QMat24 X) (hA : ∀ M, M.IsHermitian → (A M).IsHermitian)
    (hB : Function.LeftInverse B A) (x : ChartVec24 X)
    (hx : 0 < projectiveDen24 Q₀ A x) :
    0 < projectiveDen24 Q₀ B (projectiveChart24 Q₀ hH ht A x) ∧
      projectiveChart24 Q₀ hH ht B (projectiveChart24 Q₀ hH ht A x) = x := by
  have hpt := projectiveChart_pointOpen24 Q₀ hH ht A hA x hx.ne'
  have hd : projectiveDen24 Q₀ B (projectiveChart24 Q₀ hH ht A x) = (projectiveDen24 Q₀ A x)⁻¹ := by
    unfold projectiveDen24
    rw [hpt,map_smul,hB _,map_smul,smul_eq_mul,(densityChart_hermitianTraceOpen24 Q₀ hH ht x).2,mul_one]
    rfl
  refine ⟨hd ▸ inv_pos.mpr hx,?_⟩
  unfold projectiveChart24
  change densityChartCoordinates24 Q₀ hH ht
    ((projectiveDen24 Q₀ B (projectiveChart24 Q₀ hH ht A x))⁻¹ •
      B (densityChartPoint24 Q₀ (projectiveChart24 Q₀ hH ht A x))) = x
  have he : B ((projectiveDen24 Q₀ A x)⁻¹ • A (densityChartPoint24 Q₀ x)) =
      (projectiveDen24 Q₀ A x)⁻¹ • densityChartPoint24 Q₀ x := by rw [map_smul,hB _]
  rw [hd,inv_inv,hpt,he,smul_smul,mul_inv_cancel₀ hx.ne',one_smul,
    densityChartPoint_leftInverse24 hH ht]

theorem projectiveChart_imageOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (A B : QMat24 X →ₗ[ℝ] QMat24 X)
    (hA : ∀ M, M.IsHermitian → (A M).IsHermitian) (hB : ∀ M, M.IsHermitian → (B M).IsHermitian)
    (hl : Function.LeftInverse B A) (hr : Function.LeftInverse A B)
    {S : Set (ChartVec24 X)} (hS : IsOpen S) (hSd : ∀ x ∈ S,0 < projectiveDen24 Q₀ A x) :
    IsOpen ((projectiveChart24 Q₀ hH ht A) '' S) := by
  have he : (projectiveChart24 Q₀ hH ht A) '' S =
      {y | 0 < projectiveDen24 Q₀ B y ∧ projectiveChart24 Q₀ hH ht B y ∈ S} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hp,he⟩ := projectiveChart_inverseOpen24 Q₀ hH ht A B hA hl x (hSd x hx)
      exact ⟨hp,he.symm ▸ hx⟩
    · rintro ⟨hp,hy⟩
      exact ⟨_,hy,(projectiveChart_inverseOpen24 Q₀ hH ht B A hB hr y hp).2⟩
  rw [he]
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hp,hy⟩
  have hd := continuousAt_const.eventually_lt ((projectiveDen_continuousOpen24 Q₀ B).continuousAt (x:=y)) hp
  have hT := (projectiveChart_continuousAtOpen24 Q₀ hH ht B y hp.ne').preimage_mem_nhds (hS.mem_nhds hy)
  exact hd.and hT

theorem projectiveChart_pullbackNonzeroOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (A B : QMat24 X →ₗ[ℝ] QMat24 X)
    (hA : ∀ M, M.IsHermitian → (A M).IsHermitian) (hB : ∀ M, M.IsHermitian → (B M).IsHermitian)
    (hl : Function.LeftInverse B A) (hr : Function.LeftInverse A B)
    {S : Set (ChartVec24 X)} (hS : IsOpen S) (hSn : S.Nonempty) (hSd : ∀ x ∈ S,0 < projectiveDen24 Q₀ A x)
    (p : MvPolynomial (DensityChartIdx24 X) ℝ) (hp : ∃ y, MvPolynomial.eval y p ≠ 0) :
    ∃ (n : ℕ) (q : MvPolynomial (DensityChartIdx24 X) ℝ), (∃ x, MvPolynomial.eval x q ≠ 0) ∧
      ∀ x, 0 < projectiveDen24 Q₀ A x →
        MvPolynomial.eval x q = (projectiveDen24 Q₀ A x)^n *
          MvPolynomial.eval (projectiveChart24 Q₀ hH ht A x) p := by
  obtain ⟨n,q,hq⟩ := densityChart_projective_test24 hH ht A p
  have he x (hx : 0 < projectiveDen24 Q₀ A x) :
      MvPolynomial.eval x q = (projectiveDen24 Q₀ A x)^n *
        MvPolynomial.eval (projectiveChart24 Q₀ hH ht A x) p := hq x hx.ne'
  obtain ⟨y,hy,hn⟩ := (qPolynomial_nonzero_dense24 p hp).inter_open_nonempty _
    (projectiveChart_imageOpen24 Q₀ hH ht A B hA hB hl hr hS hSd) (hSn.image _)
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨n,q,⟨x,he x (hSd x hx) ▸ mul_ne_zero (pow_ne_zero _ (hSd x hx).ne') hn⟩,he⟩

end
end ChenDokovic
#print axioms ChenDokovic.projectiveChart_pullbackNonzeroOpen24

namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
open Filter
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

def filterLinearOpen24 (a : FullIdx24 X) (δ : ℝ) : QMat24 X →ₗ[ℝ] QMat24 X where
  toFun M := filterRaw24 a M δ
  map_add' _ _ := filterRaw_add24 a δ _ _
  map_smul' r M := filterRaw_smul24 a δ (r:ℂ) M

def localUnitaryLinearOpen24 (A : LocalMaps24 X) : QMat24 X →ₗ[ℝ] QMat24 X where
  toFun := localCongruence24 A
  map_add' := localCongruence_add24 A
  map_smul' r M := localCongruence_smul24 A (r:ℂ) M

def productMotionLinearOpen24 (U : LocalMaps24 X) (a : FullIdx24 X) (δ : ℝ) :
    QMat24 X →ₗ[ℝ] QMat24 X :=
  (localUnitaryLinearOpen24 U).comp (filterLinearOpen24 a δ)

def productMotionInverseOpen24 (U : LocalMaps24 X) (a : FullIdx24 X) (δ : ℝ) :
    QMat24 X →ₗ[ℝ] QMat24 X :=
  (filterLinearOpen24 a δ⁻¹).comp (localUnitaryLinearOpen24 (fun i => (U i)ᴴ))

lemma rawCongruence_hermOpen24 {I : Type*} [Fintype I]
    (T M : Matrix I I ℂ) (h : M.IsHermitian) : (T*M*Tᴴ).IsHermitian := by
  change (T*M*Tᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,h.eq,
    Matrix.mul_assoc]

lemma filterLinear_hermOpen24 (a : FullIdx24 X) (δ : ℝ) {M : QMat24 X} (h : M.IsHermitian) :
    (filterLinearOpen24 a δ M).IsHermitian := by
  change (filterRaw24 a M δ).IsHermitian
  rw [filterRaw_congruence24]
  exact rawCongruence_hermOpen24 _ _ h

lemma productMotion_hermOpen24 (U : LocalMaps24 X) (a : FullIdx24 X) (δ : ℝ)
    (M : QMat24 X) (h : M.IsHermitian) : (productMotionLinearOpen24 U a δ M).IsHermitian :=
  rawCongruence_hermOpen24 _ _ (filterLinear_hermOpen24 a δ h)

lemma productMotionInv_hermOpen24 (U : LocalMaps24 X) (a : FullIdx24 X) (δ : ℝ)
    (M : QMat24 X) (h : M.IsHermitian) : (productMotionInverseOpen24 U a δ M).IsHermitian :=
  filterLinear_hermOpen24 a δ⁻¹ (rawCongruence_hermOpen24 _ _ h)

lemma productMotion_leftInverseOpen24 (U : LocalMaps24 X) (a : FullIdx24 X)
    (hL : ∀ i,(U i)ᴴ*U i=1) (hR : ∀ i,U i*(U i)ᴴ=1) {δ : ℝ} (hδ : 0 < δ) :
    Function.LeftInverse (productMotionInverseOpen24 U a δ) (productMotionLinearOpen24 U a δ) := by
  intro M
  change filterRaw24 a (localCongruence24 (fun i => (U i)ᴴ)
    (localCongruence24 U (filterRaw24 a M δ))) δ⁻¹ = M
  rw [localCongruence_unitary_inv24 U hL hR,filterRaw_inv24 a M hδ]

lemma productMotion_rightInverseOpen24 (U : LocalMaps24 X) (a : FullIdx24 X)
    (hL : ∀ i,(U i)ᴴ*U i=1) (hR : ∀ i,U i*(U i)ᴴ=1) {δ : ℝ} (hδ : 0 < δ) :
    Function.LeftInverse (productMotionLinearOpen24 U a δ) (productMotionInverseOpen24 U a δ) := by
  intro M
  change localCongruence24 U (filterRaw24 a (filterRaw24 a
    (localCongruence24 (fun i => (U i)ᴴ) M) δ⁻¹) δ) = M
  have hback : filterRaw24 a (filterRaw24 a (localCongruence24 (fun i => (U i)ᴴ) M) δ⁻¹) δ =
      localCongruence24 (fun i => (U i)ᴴ) M := by
    simpa only [inv_inv] using filterRaw_inv24 a (localCongruence24 (fun i => (U i)ᴴ) M) (inv_pos.mpr hδ)
  rw [hback]
  have hz := localCongruence_unitary_inv24 (fun i => (U i)ᴴ)
      (fun i => by simpa only [Matrix.conjTranspose_conjTranspose] using hR i)
      (fun i => by simpa only [Matrix.conjTranspose_conjTranspose] using hL i) M
  simpa only [Matrix.conjTranspose_conjTranspose] using hz

lemma localUnitary_sep_iffOpen24 (U : LocalMaps24 X)
    (hL : ∀ i,(U i)ᴴ*U i=1) (hR : ∀ i,U i*(U i)ᴴ=1) (M : QMat24 X) :
    localCongruence24 U M ∈ multiSeparableCone24 X ↔ M ∈ multiSeparableCone24 X := by
  refine ⟨fun h => ?_,localCongruence_sep24 U⟩
  have hn := localCongruence_sep24 (fun i => (U i)ᴴ) h
  rwa [localCongruence_unitary_inv24 U hL hR] at hn

lemma positiveScale_sep_iffOpen24 {r : ℝ} (hr : 0<r) {M : QMat24 X} :
    r • M ∈ multiSeparableCone24 X ↔ M ∈ multiSeparableCone24 X := by
  refine ⟨fun h => ?_,multiSeparableCone24_smul r hr.le⟩
  have hh := multiSeparableCone24_smul r⁻¹ (inv_nonneg.mpr hr.le) h
  change (r⁻¹:ℝ) • (r • M) ∈ multiSeparableCone24 X at hh
  rwa [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at hh

theorem productMotion_projectiveSep_iffOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian)
    (ht : realTrace24 Q₀=1) (U : LocalMaps24 X) (a : FullIdx24 X)
    (hL : ∀ i,(U i)ᴴ*U i=1) (hR : ∀ i,U i*(U i)ᴴ=1) {δ : ℝ} (hδ : 0 < δ)
    (x : ChartVec24 X) (hx : 0 < projectiveDen24 Q₀ (productMotionLinearOpen24 U a δ) x) :
    projectiveChart24 Q₀ hH ht (productMotionLinearOpen24 U a δ) x ∈ chartSeparableOpen24 Q₀ ↔
      x ∈ chartSeparableOpen24 Q₀ := by
  change (realTrace24 (densityChartPoint24 Q₀ _) = 1 ∧ densityChartPoint24 Q₀ _ ∈ multiSeparableCone24 X) ↔
    (realTrace24 (densityChartPoint24 Q₀ x) = 1 ∧ densityChartPoint24 Q₀ x ∈ multiSeparableCone24 X)
  rw [and_iff_right (densityChart_hermitianTraceOpen24 Q₀ hH ht _).2,
    and_iff_right (densityChart_hermitianTraceOpen24 Q₀ hH ht x).2,
    projectiveChart_pointOpen24 Q₀ hH ht _ (productMotion_hermOpen24 U a δ) x hx.ne',
    positiveScale_sep_iffOpen24 (inv_pos.mpr hx)]
  change localCongruence24 U (filterRaw24 a (densityChartPoint24 Q₀ x) δ) ∈ multiSeparableCone24 X ↔ _
  rw [localUnitary_sep_iffOpen24 U hL hR,filterRaw_separable_iff24 a hδ]

theorem productMotion_projectiveCutOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian)
    (ht : realTrace24 Q₀=1) (U : LocalMaps24 X) (a : FullIdx24 X)
    {δ : ℝ} (x : ChartVec24 X) (hx : 0 < projectiveDen24 Q₀ (productMotionLinearOpen24 U a δ) x)
    (S : Finset P) (h : x ∈ chartGroupedOpen24 Q₀ S) :
    projectiveChart24 Q₀ hH ht (productMotionLinearOpen24 U a δ) x ∈ chartGroupedOpen24 Q₀ S := by
  change groupedCutCone24 S X (densityChartPoint24 Q₀ _)
  rw [projectiveChart_pointOpen24 Q₀ hH ht _ (productMotion_hermOpen24 U a δ) x hx.ne']
  exact groupedCutCone24.scale _ (inv_nonneg.mpr hx.le)
    (localCongruence_grouped24 U S (filterRaw_grouped24 a δ S h))

end
end ChenDokovic

namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
open Filter
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

lemma trace_anyFintypeOpen24 {I : Type*} (M : Matrix I I ℂ) (FI FJ : Fintype I) :
    @Matrix.trace I ℂ FI inferInstance M = @Matrix.trace I ℂ FJ inferInstance M := by
  rw [Subsingleton.elim FI FJ]

lemma realTrace_constEqOpen24 (M : QMat24 X) (J : Fintype (FullIdx24 X)) :
    realTrace24 M = (@Matrix.trace (FullIdx24 X) ℂ J inferInstance M).re := by
  unfold realTrace24
  rw [LinearMap.comp_apply,Matrix.traceLinearMap_apply]
  simp only [Complex.reLm_coe]
  exact congrArg Complex.re (trace_anyFintypeOpen24 M _ _)

lemma density_positiveDiagOpen24 (σ : QMat24 X) (hσ : realTrace24 σ=1) :
    ∃ a, 0 < (σ a a).re := by
  by_contra! h
  have hh := realTrace_constEqOpen24 σ inferInstance
  rw [hσ] at hh
  unfold Matrix.trace at hh
  simp only [Matrix.diag_apply,Complex.re_sum] at hh
  linarith [Finset.sum_nonpos (s:=Finset.univ) (fun a _ => h a)]

theorem productMotion_denOpen24 (Q₀ : QMat24 X) (U : LocalMaps24 X) (a : FullIdx24 X)
    (δ : ℝ) (hL : ∀ i,(U i)ᴴ*U i=1) (x : ChartVec24 X) :
    projectiveDen24 Q₀ (productMotionLinearOpen24 U a δ) x =
      filterDenominator24 a (densityChartPoint24 Q₀ x) δ := by
  change realTrace24 (localCongruence24 U (filterRaw24 a (densityChartPoint24 Q₀ x) δ)) =
    (filterRaw24 a (densityChartPoint24 Q₀ x) δ).trace.re
  rw [realTrace_constEqOpen24 _ inferInstance,localCongruence_trace24 U hL]

theorem productMotion_toPureOpen24 (Q₀ : QMat24 X) (hH : Q₀.IsHermitian)
    (ht : realTrace24 Q₀=1) (xref : ChartVec24 X)
    (v : ∀ i, EuclideanSpace ℂ (X i)) (hv : ∀ i, ‖v i‖=1)
    {Uset : Set (ChartVec24 X)} (hU : IsOpen Uset)
    (hπ : densityChartCoordinates24 Q₀ hH ht
      (multiProductRankOne24 (fun i x => v i x)) ∈ Uset) :
    ∃ (U : LocalMaps24 X) (a : FullIdx24 X) (δ : ℝ), 0<δ ∧
      (∀ i,(U i)ᴴ*U i=1) ∧ (∀ i,U i*(U i)ᴴ=1) ∧
      0 < projectiveDen24 Q₀ (productMotionLinearOpen24 U a δ) xref ∧
      projectiveChart24 Q₀ hH ht (productMotionLinearOpen24 U a δ) xref ∈ Uset := by
  let σ := densityChartPoint24 Q₀ xref
  have hσ := densityChart_hermitianTraceOpen24 Q₀ hH ht xref
  obtain ⟨a,ha⟩ := density_positiveDiagOpen24 σ hσ.2
  have hre : σ a a = ((σ a a).re : ℂ) := by
    have he := hσ.1.apply a a
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im he
      simp only [Complex.star_def,Complex.conj_im] at hi
      simp only [Complex.ofReal_im]
      linarith
  obtain ⟨U,hL,hR,hTarget⟩ := localCongruence_productTarget24 a v hv
  have hT0 := filterNormalized_tendsto_product24 a σ hre ha
  let L := (densityChartCoordinates24 Q₀ hH ht).comp (localUnitaryLinearOpen24 U)
  letI : Module.Finite ℝ (FullIdx24 X → ℂ) := Module.Finite.pi
  letI : Module.Finite ℝ (QMat24 X) := Module.Finite.pi
  have hLT : Tendsto (fun δ => L (filterNormalized24 a σ δ)) (𝓝 0)
      (𝓝 (densityChartCoordinates24 Q₀ hH ht (multiProductRankOne24 (fun i x => v i x)))) := by
    have hh : L (Matrix.single a a (1:ℂ)) =
        densityChartCoordinates24 Q₀ hH ht (multiProductRankOne24 (fun i x => v i x)) := by
      change densityChartCoordinates24 Q₀ hH ht (localCongruence24 U (Matrix.single a a 1)) = _
      rw [hTarget]
    rw [← hh]
    exact L.continuous_of_finiteDimensional.continuousAt.tendsto.comp hT0
  have hDcont : Continuous (filterDenominator24 a σ) := by
    unfold filterDenominator24 Matrix.trace
    exact Complex.continuous_re.comp (continuous_finset_sum _ (fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp (continuous_filterRaw24 a σ))))
  have hp : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < filterDenominator24 a σ δ :=
    continuousAt_const.eventually_lt hDcont.continuousAt (by simpa [filterDenominator_zero24] using ha)
  have hUev := hLT (hU.mem_nhds hπ)
  have hfreq : ∃ᶠ δ : ℝ in 𝓝 0, 0 < δ := frequently_gt_nhds 0
  obtain ⟨δ,hδ,hD,hV⟩ := (hfreq.and_eventually (hp.and hUev)).exists
  refine ⟨U,a,δ,hδ,hL,hR,?_,?_⟩
  · simpa only [productMotion_denOpen24 Q₀ U a δ hL] using hD
  · have hE : projectiveChart24 Q₀ hH ht (productMotionLinearOpen24 U a δ) xref =
        L (filterNormalized24 a σ δ) := by
      unfold projectiveChart24
      rw [productMotion_denOpen24 Q₀ U a δ hL]
      change densityChartCoordinates24 Q₀ hH ht
        ((filterDenominator24 a σ δ)⁻¹ • localUnitaryLinearOpen24 U (filterRaw24 a σ δ)) =
          densityChartCoordinates24 Q₀ hH ht (localUnitaryLinearOpen24 U (filterNormalized24 a σ δ))
      have hh : filterNormalized24 a σ δ =
          (filterDenominator24 a σ δ)⁻¹ • filterRaw24 a σ δ := by
        ext i j
        simp [filterNormalized24,div_eq_mul_inv,mul_comm]
      rw [hh]
      simp only [map_smul]
    rwa [hE]

end
end ChenDokovic

namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
open Filter
variable {A : Type*} [Fintype A] [DecidableEq A]
variable (Y : Fin 3 ⊕ A → Type*) [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)]
variable [∀ i,Nonempty (Y i)]
variable (e : (i : Fin 3) → Bool ↪ Y (.inl i))
variable (w : (i : A) → Y (.inr i))

include e w in
theorem qCD_open_anyPureProduct_anc24 {Q₀ : QMat24 Y}
    (h₀ : Q₀ ∈ normalizedProductRays24 Y)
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
    (actualArcEmbeddingOpen24 Y e w (qPlaneState24 (cdArcA24 qCrossCenter24) (cdArcB24 qCrossCenter24)))
  obtain ⟨V,a,δ,hδ,hL,hR,hDx,hUx⟩ :=
    productMotion_toPureOpen24 Q₀ hH ht xref v hv hU (hUπ hH ht)
  let E := productMotionLinearOpen24 V a δ
  let E' := productMotionInverseOpen24 V a δ
  let F := projectiveChart24 Q₀ hH ht E
  let D := projectiveDen24 Q₀ E
  let W := {x | 0 < D x ∧ F x ∈ U}
  have hE := productMotion_hermOpen24 V a δ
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
  have hPull (j : κ) := projectiveChart_pullbackNonzeroOpen24 Q₀ hH ht E E' hE hE' hl hr hW
    ⟨xref,hWx⟩ (fun _ h => hDen h) (p j) (hp j)
  choose n q hq hEval using hPull
  have sep_iff (x : ChartVec24 Y) (hx : x ∈ W) :
      F x ∈ chartSeparableOpen24 Q₀ ↔ x ∈ chartSeparableOpen24 Q₀ :=
    productMotion_projectiveSep_iffOpen24 Q₀ hH ht V a hL hR hδ x (hDen hx)
  have cut_hold (x : ChartVec24 Y) (hx : x ∈ W) (S : Finset (Fin 3 ⊕ A))
      (hc : x ∈ chartGroupedOpen24 Q₀ S) : F x ∈ chartGroupedOpen24 Q₀ S :=
    productMotion_projectiveCutOpen24 Q₀ hH ht V a x (hDen hx) S hc
  let Ugood := W ∩ interior (chartSeparableOpen24 Q₀)
  have ho : IsOpen (F '' Ugood) := projectiveChart_imageOpen24 Q₀ hH ht E E' hE hE' hl hr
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
  obtain ⟨O,hO,hOn,hOW,hOut⟩ := qCD_open_nearEmbeddedReference24 Y e w h₀ hW
    (fun _ _ => hWx) q hq hqNonneg
  let OF := F '' O
  have hOF : IsOpen OF := projectiveChart_imageOpen24 Q₀ hH ht E E' hE hE' hl hr hO
    (fun _ hx => hDen (hOW hx))
  have hOFSub : OF ⊆ U := by
    rintro y ⟨x,hx,rfl⟩
    exact (hOW hx).2
  have hOcut (S : Finset (Fin 3 ⊕ A)) : OF ⊆ chartGroupedOpen24 Q₀ S := by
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
#print axioms ChenDokovic.qCD_open_anyPureProduct_anc24
