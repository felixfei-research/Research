import ThreeQubitAllCut24
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FunProp
import Mathlib.Order.Interval.Set.Infinite
import MultipartiteAllCut24
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional


namespace ChenDokovic

noncomputable section
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

def localCoordBasis24 {I : Type*} (a : I) : I → ℂ := fun x => if x=a then 1 else 0

def localFourRays24 {I : Type*} (a b : I) : Fin 4 → I → ℂ :=
  ![localCoordBasis24 a + localCoordBasis24 b,
    localCoordBasis24 a + (Complex.I:ℂ) • localCoordBasis24 b,
    localCoordBasis24 a,localCoordBasis24 b]

def localFourCoeff24 : Fin 4 → ℂ :=
  ![1/2, Complex.I/2,-(1+Complex.I)/2,-(1+Complex.I)/2]

set_option maxHeartbeats 1200000 in
lemma localSingle_fourRays24 {I : Type*} (a b x y : I) :
    (∑ k, localFourCoeff24 k * cutRankOne (localFourRays24 a b k) x y) =
      if x=a ∧ y=b then 1 else 0 := by
  rw [Fin.sum_univ_four]
  simp only [localFourCoeff24,localFourRays24,cutRankOne, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  calc
    _ = localCoordBasis24 a x * star (localCoordBasis24 b y) := by
      simp only [map_add,map_mul,Complex.star_def,Complex.conj_I]
      ring_nf
      simp [Complex.I_sq]
      ring
    _ = _ := by
      by_cases hx : x = a <;> by_cases hy : y = b <;> simp [localCoordBasis24,hx,hy]

variable {P : Type*} [Fintype P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

abbrev FullIdx24 (X : P → Type*) := (i : P) → X i

def productRaySpanSet24 (X : P → Type*) : Set (Matrix (FullIdx24 X) (FullIdx24 X) ℂ) :=
  Set.range (multiProductRankOne24 (X:=X))

lemma productRaySpanSet_hermitian24 {M : Matrix (FullIdx24 X) (FullIdx24 X) ℂ}
    (h : M ∈ productRaySpanSet24 X) : M.IsHermitian := by
  obtain ⟨u,rfl⟩ := h
  apply Matrix.IsHermitian.ext
  intro x y
  simp [multiProductRankOne24,star_mul]

lemma qSingle_productExpansion24 (a b : FullIdx24 X) :
    Matrix.single a b (1:ℂ) =
      ∑ k : P → Fin 4, (∏ i, localFourCoeff24 (k i)) •
        multiProductRankOne24 (fun i => localFourRays24 (a i) (b i) (k i)) := by
  classical
  apply Matrix.ext
  intro x y
  simp only [Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,multiProductRankOne24,tensorCoordinates24,
    star_prod]
  simp_rw [← Finset.prod_mul_distrib]
  try simp_rw [mul_assoc]
  change _ = ∑ k : P → Fin 4, ∏ i, localFourCoeff24 (k i) *
    (cutRankOne (localFourRays24 (a i) (b i) (k i)) (x i) (y i))
  rw [← Fintype.prod_sum (fun (i : P) (k : Fin 4) => localFourCoeff24 k *
    cutRankOne (localFourRays24 (a i) (b i) k) (x i) (y i))]
  simp_rw [localSingle_fourRays24]
  by_cases h : x=a ∧ y=b
  · obtain ⟨rfl,rfl⟩ := h
    simp [Matrix.single_apply_same]
  · have hab : ¬(a=x ∧ b=y) := fun hh => h ⟨hh.1.symm,hh.2.symm⟩
    rw [Matrix.single_apply_of_ne a b (1:ℂ) x y hab]
    have hn : ∃ i, ¬(x i=a i ∧ y i=b i) := by
      by_contra! hn
      exact h ⟨funext (fun i => (hn i).1),funext (fun i => (hn i).2)⟩
    obtain ⟨i,hi⟩ := hn
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

theorem productRaySpan_complex24 (M : Matrix (FullIdx24 X) (FullIdx24 X) ℂ) :
    M ∈ Submodule.span ℂ (productRaySpanSet24 X) := by
  classical
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.sum_mem
  intro y _
  rw [show Matrix.single x y (M x y) = (M x y) • Matrix.single x y 1 by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]]
  apply Submodule.smul_mem
  rw [qSingle_productExpansion24]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

def qHermitianPart24 (M : Matrix (FullIdx24 X) (FullIdx24 X) ℂ) :=
  (1/2:ℝ) • (M+Mᴴ)

lemma qHermitianPart_add24 (M N : Matrix (FullIdx24 X) (FullIdx24 X) ℂ) :
    qHermitianPart24 (M+N) = qHermitianPart24 M+qHermitianPart24 N := by
  simp [qHermitianPart24,Matrix.conjTranspose_add,smul_add,add_assoc,add_left_comm]

lemma qHermitianPart_scalar24 (z : ℂ) {M : Matrix (FullIdx24 X) (FullIdx24 X) ℂ}
    (hM : M.IsHermitian) : qHermitianPart24 (z • M) = z.re • M := by
  have h : Mᴴ=M := hM
  rw [qHermitianPart24, Matrix.conjTranspose_smul,h,← add_smul]
  have hc : (1/2:ℝ) • (z+star z) = (z.re:ℂ) := by
    apply Complex.ext <;> simp <;> ring
  calc
    _ = ((1/2:ℝ) • (z+star z)) • M := by rw [smul_assoc]
    _ = _ := by rw [hc]; rfl

theorem productRaySpan_real_hermitian24
    (M : Matrix (FullIdx24 X) (FullIdx24 X) ℂ) (hM : M.IsHermitian) :
    M ∈ Submodule.span ℝ (productRaySpanSet24 X) := by
  classical
  have hSpan := productRaySpan_complex24 M
  have hh : ∀ z : ℂ, qHermitianPart24 (z • M) ∈ Submodule.span ℝ (productRaySpanSet24 X) := by
    clear hM
    induction hSpan using Submodule.span_induction with
    | mem N hN =>
      intro z
      rw [qHermitianPart_scalar24 z (productRaySpanSet_hermitian24 hN)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hN)
    | zero =>
      intro z
      have he : qHermitianPart24 (z • (0 : Matrix (FullIdx24 X) (FullIdx24 X) ℂ)) = 0 := by
        simp [qHermitianPart24]
      rw [he]
      exact Submodule.zero_mem _
    | add A B _ _ ihA ihB =>
      intro z
      rw [smul_add,qHermitianPart_add24]
      exact Submodule.add_mem _ (ihA z) (ihB z)
    | smul a N _ ih =>
      intro z
      rw [smul_smul]
      exact ih (z*a)
  have h1 := hh 1
  rw [qHermitianPart_scalar24 1 hM,Complex.one_re,one_smul] at h1
  exact h1

abbrev QMat24 (X : P → Type*) := Matrix (FullIdx24 X) (FullIdx24 X) ℂ
def realTrace24 : QMat24 X →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (Matrix.traceLinearMap (FullIdx24 X) ℝ ℂ)

def normalizedProductRays24 (X : P → Type*) [∀ i, Fintype (X i)] : Set (QMat24 X) :=
  {M | ∃ (Q : QMat24 X) (r : ℝ), Q ∈ productRaySpanSet24 X ∧
    0 ≤ r ∧ M = r • Q ∧ realTrace24 M = 1}

lemma qRay_trace24 (u : ∀ i, X i → ℂ) :
    realTrace24 (multiProductRankOne24 u) =
      ∑ x : FullIdx24 X, Complex.normSq (tensorCoordinates24 u x) := by
  change (∑ x : FullIdx24 X, tensorCoordinates24 u x *
    star (tensorCoordinates24 u x)).re = _
  simp [Complex.mul_conj, Complex.re_sum]

lemma qRay_trace_pos24 {Q : QMat24 X} (hQ : Q ∈ productRaySpanSet24 X) (hn : Q ≠ 0) :
    0 < realTrace24 Q := by
  obtain ⟨u,rfl⟩ := hQ
  rw [qRay_trace24]
  have hw : ∃ x : FullIdx24 X, tensorCoordinates24 u x ≠ 0 := by
    by_contra! hz
    apply hn
    ext x y
    simp [multiProductRankOne24,hz]
  obtain ⟨x,hx⟩ := hw
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨x,Finset.mem_univ _,Complex.normSq_pos.mpr hx⟩

lemma normalizedProductRays_span24 {M : QMat24 X} (hM : M.IsHermitian) :
    M ∈ Submodule.span ℝ (normalizedProductRays24 X) := by
  apply (Submodule.span_le.mpr ?_) (productRaySpan_real_hermitian24 M hM)
  intro Q hQ
  by_cases hn : Q = 0
  · simpa [hn] using (Submodule.zero_mem (Submodule.span ℝ (normalizedProductRays24 X)))
  have ht := qRay_trace_pos24 hQ hn
  have hs : (realTrace24 Q)⁻¹ • Q ∈ normalizedProductRays24 X :=
    ⟨Q,_,hQ, inv_nonneg.mpr ht.le,rfl,by
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']⟩
  have hz := Submodule.smul_mem (Submodule.span ℝ (normalizedProductRays24 X))
    (realTrace24 Q) (Submodule.subset_span hs)
  rwa [smul_smul,mul_inv_cancel₀ ht.ne',one_smul] at hz

lemma normalizedProductRays_affine24 {M Q₀ : QMat24 X}
    (hQ₀ : Q₀ ∈ normalizedProductRays24 X)
    (hM : M.IsHermitian) (ht : realTrace24 M = 1) :
    M ∈ affineSpan ℝ (normalizedProductRays24 X) := by
  let A := affineSpan ℝ (normalizedProductRays24 X)
  have h₀ : Q₀ ∈ A := subset_affineSpan ℝ _ hQ₀
  let f : QMat24 X →ₗ[ℝ] QMat24 X := LinearMap.id -
    (LinearMap.id.smulRight Q₀).comp realTrace24
  have hS : Submodule.span ℝ (normalizedProductRays24 X) ≤ A.direction.comap f := by
    apply Submodule.span_le.mpr
    intro Q hQ
    have hQa : Q ∈ A := subset_affineSpan ℝ _ hQ
    obtain ⟨_,_,_,_,_,ht'⟩ := hQ
    have hv := AffineSubspace.vsub_mem_direction hQa h₀
    change Q - Q₀ ∈ A.direction at hv
    change Q - (realTrace24 Q) • Q₀ ∈ A.direction
    rw [show realTrace24 Q = 1 from ht',one_smul]
    exact hv
  have hv : M - Q₀ ∈ A.direction := by
    have hh := hS (normalizedProductRays_span24 hM)
    change M - (realTrace24 M) • Q₀ ∈ A.direction at hh
    simpa [ht] using hh
  have hfin := AffineSubspace.vadd_mem_of_mem_direction hv h₀
  change M - Q₀ + Q₀ ∈ A at hfin
  simpa using hfin
lemma normalizedProductRays_herm24 {Q : QMat24 X} (hQ : Q ∈ normalizedProductRays24 X) :
    Q.IsHermitian := by
  rcases hQ with ⟨A,r,hA,_,rfl,_⟩
  have hh := productRaySpanSet_hermitian24 hA
  apply Matrix.IsHermitian.ext
  intro i j
  have he := congrArg (fun N : QMat24 X => N i j) hh.eq
  change star (A j i) = A i j at he
  change star ((r:ℂ) * A j i) = (r:ℂ) * A i j
  rw [star_mul,he]
  simp [mul_comm (A i j)]

def hermitianTraceZero24 : Submodule ℝ (QMat24 X) where
  carrier := {M | M.IsHermitian ∧ realTrace24 M = 0}
  zero_mem' := ⟨by simp [Matrix.IsHermitian],by simp⟩
  add_mem' := by
    intro A B hA hB
    exact ⟨hA.1.add hB.1,by simp [hA.2,hB.2]⟩
  smul_mem' := by
    intro r A hA
    refine ⟨?_,by simp [hA.2]⟩
    apply Matrix.IsHermitian.ext
    intro i j
    have he := congrArg (fun N : QMat24 X => N i j) hA.1.eq
    change star (A j i) = A i j at he
    change star ((r:ℂ) * A j i) = (r:ℂ) * A i j
    rw [star_mul,he]
    simp [mul_comm (A i j)]

open scoped Matrix.Norms.Elementwise in
theorem normalizedProductRays_relativeInterior24
    {Q₀ : QMat24 X} (h₀ : Q₀ ∈ normalizedProductRays24 X) :
    let W := hermitianTraceZero24 (X:=X)
    (interior (convexHull ℝ {w : W | (w : QMat24 X) + Q₀ ∈ normalizedProductRays24 X})).Nonempty := by
  classical
  let W := hermitianTraceZero24 (X:=X)
  change (interior (convexHull ℝ {w : W | (w : QMat24 X) + Q₀ ∈ normalizedProductRays24 X})).Nonempty
  let S : Set W := {w : W | (w : QMat24 X) + Q₀ ∈ normalizedProductRays24 X}
  let f : W →ᵃ[ℝ] QMat24 X := W.subtype.toAffineMap + AffineMap.const ℝ W Q₀
  have hf (w : W) : f w = (w : QMat24 X) + Q₀ := rfl
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact add_right_cancel h
  have ht (Q : QMat24 X) (h : Q ∈ normalizedProductRays24 X) : realTrace24 Q = 1 :=
    h.choose_spec.choose_spec.2.2.2
  have hi : f '' S = normalizedProductRays24 X := by
    ext Q
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hQ
      have hmem : Q - Q₀ ∈ W := by
        change (Q-Q₀).IsHermitian ∧ realTrace24 (Q-Q₀) = 0
        exact ⟨(normalizedProductRays_herm24 hQ).sub (normalizedProductRays_herm24 h₀),
          by rw [map_sub,ht Q hQ,ht Q₀ h₀,sub_self]⟩
      exact ⟨⟨Q-Q₀,hmem⟩,by change Q-Q₀+Q₀ ∈ normalizedProductRays24 X; simpa using hQ,by simp [hf]⟩
  have htop : affineSpan ℝ S = ⊤ := by
    apply top_unique
    intro w _
    have hw : (w : QMat24 X).IsHermitian ∧ realTrace24 (w : QMat24 X)=0 := w.property
    have hfm : f w ∈ affineSpan ℝ (normalizedProductRays24 X) := by
      rw [hf]
      exact normalizedProductRays_affine24 h₀ (hw.1.add (normalizedProductRays_herm24 h₀))
        (by rw [map_add,hw.2,ht Q₀ h₀,zero_add])
    rw [← hi,← AffineSubspace.map_span] at hfm
    obtain ⟨z,hz,he⟩ := AffineSubspace.mem_map.mp hfm
    rwa [hinj he] at hz
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop

open scoped Matrix.Norms.Elementwise

abbrev DensityChartIdx24 (X : P → Type*) [∀ i,Fintype (X i)] :=
  Fin (Module.finrank ℝ (hermitianTraceZero24 (X:=X)))

def densityChartLinear24 : (hermitianTraceZero24 (X:=X)) ≃L[ℝ] (DensityChartIdx24 X → ℝ) :=
  (Module.finBasis ℝ (hermitianTraceZero24 (X:=X))).equivFun.toContinuousLinearEquiv

def densityChartPoint24 (Q₀ : QMat24 X) (x : DensityChartIdx24 X → ℝ) : QMat24 X :=
  (↑((densityChartLinear24 (X:=X)).symm x) : QMat24 X) + Q₀

theorem densityChartPoint_image24 {Q₀ : QMat24 X}
    (h₀ : Q₀.IsHermitian) (h₀t : realTrace24 Q₀ = 1) :
    Set.range (densityChartPoint24 Q₀) = {Q | Q.IsHermitian ∧ realTrace24 Q = 1} := by
  ext Q
  constructor
  · rintro ⟨x,rfl⟩
    have h := ((densityChartLinear24 (X:=X)).symm x).property
    change _ at h
    refine ⟨h.1.add h₀,?_⟩
    simp only [densityChartPoint24,map_add,h.2,h₀t,zero_add]
  · intro h
    obtain ⟨hQ,hQt⟩ := h
    have hmem : Q-Q₀ ∈ hermitianTraceZero24 (X:=X) :=
      ⟨hQ.sub h₀,by rw [map_sub,hQt,h₀t,sub_self]⟩
    refine ⟨densityChartLinear24 (X:=X) ⟨Q-Q₀,hmem⟩,?_⟩
    simp [densityChartPoint24]

theorem densityChartPoint_injective24 (Q₀ : QMat24 X) :
    Function.Injective (densityChartPoint24 Q₀) := by
  intro x y h
  apply (densityChartLinear24 (X:=X)).symm.injective
  apply Subtype.ext
  exact add_right_cancel h

theorem densityChartPoint_continuous24 (Q₀ : QMat24 X) :
    Continuous (densityChartPoint24 Q₀) :=
  (continuous_subtype_val.comp (densityChartLinear24 (X:=X)).symm.continuous).add continuous_const

end
end ChenDokovic

#print axioms ChenDokovic.productRaySpan_real_hermitian24

#print axioms ChenDokovic.normalizedProductRays_relativeInterior24

open Polynomial
noncomputable section
open scoped Topology
variable {ι : Type*} [Finite ι]
def linePolynomial24 (p : MvPolynomial ι ℝ) (x y : ι → ℝ) : ℝ[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (x i) + X * C (y i-x i)) p

theorem eval_linePolynomial24 (p : MvPolynomial ι ℝ) (x y : ι → ℝ) (t : ℝ) :
    (linePolynomial24 p x y).eval t =
      MvPolynomial.eval (fun i => x i + t * (y i - x i)) p := by
  change ((Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom C
    (fun i => C (x i) + X * C (y i-x i)))) p = _
  rw [MvPolynomial.comp_eval₂Hom]
  have hC : (Polynomial.evalRingHom t).comp (C (R:=ℝ)) = RingHom.id ℝ := by ext a; simp
  change MvPolynomial.eval₂ ((Polynomial.evalRingHom t).comp C)
    (fun i => (Polynomial.evalRingHom t) (C (x i) + X * C (y i-x i))) p = _
  rw [hC]
  have hg : (fun i => (Polynomial.evalRingHom t) (C (x i) + X * C (y i-x i))) =
    fun i => x i + t*(y i-x i) := by funext i; simp
  rw [hg]
  rfl

theorem qPolynomial_nonzero_dense24 (p : MvPolynomial ι ℝ)
    (hp : ∃ y : ι → ℝ, MvPolynomial.eval y p ≠ 0) :
    Dense {x : ι → ℝ | MvPolynomial.eval x p ≠ 0} := by
  obtain ⟨y, hy⟩ := hp
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  let q := linePolynomial24 p x y
  have hq : q ≠ 0 := by
    intro hz
    have h1 := eval_linePolynomial24 p x y 1
    rw [show (fun i => x i + 1 * (y i-x i)) = y by funext i; ring] at h1
    rw [show linePolynomial24 p x y = 0 from hz,eval_zero] at h1
    exact hy h1.symm
  let f : ℝ → ι → ℝ := fun t i => x i + t * (y i - x i)
  have hf : Continuous f := continuous_pi (fun i => by dsimp [f]; fun_prop)
  have h0 : f 0 = x := by funext i; simp [f]
  have hN : f ⁻¹' U ∈ 𝓝 (0:ℝ) := by
    apply hf.continuousAt.preimage_mem_nhds
    rwa [h0]
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨t,ht,htroot⟩ : ∃ t ∈ Set.Ioo (0:ℝ) ε, ¬q.IsRoot t := by
    by_contra! h
    exact (Set.Ioo_infinite hε) (q.finite_setOf_isRoot hq |>.subset h)
  refine ⟨f t, hεU ?_, ?_⟩
  · simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2
  · exact fun hz => htroot ((eval_linePolynomial24 p x y t).trans hz)

theorem continuous_qPolynomial24 (p : MvPolynomial ι ℝ) :
    Continuous fun x : ι → ℝ => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const (y:=a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (continuous_apply i)

theorem qPolynomial_choose_generic24 {κ : Type*} [Fintype κ]
    (p : κ → MvPolynomial ι ℝ)
    (hp : ∀ j, ∃ y : ι → ℝ, MvPolynomial.eval y (p j) ≠ 0)
    {U : Set (ι → ℝ)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, ∀ j, MvPolynomial.eval x (p j) ≠ 0 := by
  classical
  have h (S : Finset κ) (V : Set (ι → ℝ)) (hV : IsOpen V) (hNV : V.Nonempty) :
      ∃ x ∈ V, ∀ j ∈ S, MvPolynomial.eval x (p j) ≠ 0 := by
    induction S using Finset.induction_on generalizing V with
    | empty =>
      obtain ⟨x,hx⟩ := hNV
      exact ⟨x,hx,by simp⟩
    | insert i S hi ih =>
      let A := {x : ι → ℝ | MvPolynomial.eval x (p i) ≠ 0}
      have hA : IsOpen A := isOpen_ne_fun (continuous_qPolynomial24 (p i)) continuous_const
      have hVA : (V ∩ A).Nonempty := (qPolynomial_nonzero_dense24 _ (hp i)).inter_open_nonempty V hV hNV
      obtain ⟨x,hx,hs⟩ := ih (V ∩ A) (hV.inter hA) hVA
      refine ⟨x,hx.1,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hx.2
      · exact hs j hj
  obtain ⟨x,hx,hs⟩ := h Finset.univ U ho hn
  exact ⟨x,hx,fun j => hs j (Finset.mem_univ j)⟩

theorem qPolynomial_projective_pullback24 {ι : Type*} {κ : Type*}
    (p : MvPolynomial κ ℝ) (N : κ → MvPolynomial ι ℝ) (D : MvPolynomial ι ℝ) :
    ∃ (n : ℕ) (q : MvPolynomial ι ℝ),
      ∀ x : ι → ℝ, MvPolynomial.eval x D ≠ 0 →
        MvPolynomial.eval x q =
          (MvPolynomial.eval x D)^n *
          MvPolynomial.eval (fun i => MvPolynomial.eval x (N i) / MvPolynomial.eval x D) p := by
  induction p using MvPolynomial.induction_on with
  | C y =>
    refine ⟨0,MvPolynomial.C y,?_⟩
    intro x hx
    simp
  | add p q hp hq =>
    obtain ⟨n,P,hp⟩ := hp
    obtain ⟨m,Q,hq⟩ := hq
    refine ⟨n+m,D^m*P+D^n*Q,?_⟩
    intro x hx
    simp only [map_add,map_mul,map_pow,hp x hx,hq x hx,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,P,hp⟩ := hp
    refine ⟨n+1,P*N i,?_⟩
    intro x hx
    simp only [map_mul,hp x hx,MvPolynomial.eval_X,pow_succ]
    field_simp

def affineCoordinatePolynomial24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : (ι → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.C b + ∑ i, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i

lemma eval_affineCoordinatePolynomial24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : (ι → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (affineCoordinatePolynomial24 l b) = l x + b := by
  have hx : (∑ i : ι, x i • (Pi.single (M:=fun _ : ι => ℝ) i 1 : ι → ℝ)) = x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [mul_ite,eq_comm]
  have hb := congrArg l hx
  simp only [map_sum,map_smul,smul_eq_mul] at hb
  simp [affineCoordinatePolynomial24,map_sum,mul_comm,← hb,add_comm]



namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators
variable {P : Type*} [Fintype P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

def hermitianProjection24 : QMat24 X →ₗ[ℝ] QMat24 X where
  toFun := qHermitianPart24
  map_add' := qHermitianPart_add24
  map_smul' r M := by
    change qHermitianPart24 (r • M) = r • qHermitianPart24 M
    simp only [qHermitianPart24,Matrix.conjTranspose_smul,star_trivial, ← smul_add, smul_smul]
    rw [mul_comm]

lemma hermitianProjection_mem24 (M : QMat24 X) : (hermitianProjection24 M).IsHermitian := by
  change (qHermitianPart24 M)ᴴ = qHermitianPart24 M
  simp [qHermitianPart24,Matrix.conjTranspose_smul,add_comm]

lemma hermitianProjection_fix24 {M : QMat24 X} (hM : M.IsHermitian) :
    hermitianProjection24 M = M := by
  change (1/2:ℝ) • (M+Mᴴ) = M
  rw [hM.eq,← two_smul ℝ,smul_smul]
  norm_num

def densityChartCenter24 (Q₀ : QMat24 X) (h₀ : Q₀.IsHermitian) (ht : realTrace24 Q₀ = 1) :
    QMat24 X →ₗ[ℝ] hermitianTraceZero24 (X:=X) :=
  (hermitianProjection24 - (LinearMap.id.smulRight Q₀).comp
    (realTrace24.comp hermitianProjection24)).codRestrict _ (by
      intro M
      change (hermitianProjection24 M - realTrace24 (hermitianProjection24 M) • Q₀).IsHermitian ∧
        realTrace24 (hermitianProjection24 M - realTrace24 (hermitianProjection24 M) • Q₀) = 0
      constructor
      · apply (hermitianProjection_mem24 M).sub
        change (_ • Q₀)ᴴ = _
        rw [Matrix.conjTranspose_smul,star_trivial,h₀.eq]
      · simp [ht])

def densityChartCoordinates24 (Q₀ : QMat24 X) (h₀ : Q₀.IsHermitian) (ht : realTrace24 Q₀ = 1) :
    QMat24 X →ₗ[ℝ] (DensityChartIdx24 X → ℝ) :=
  (densityChartLinear24 (X:=X)).toLinearEquiv.toLinearMap.comp (densityChartCenter24 Q₀ h₀ ht)

lemma densityChartPoint_leftInverse24 {Q₀ : QMat24 X} (h₀ : Q₀.IsHermitian)
    (ht : realTrace24 Q₀ = 1) (x : DensityChartIdx24 X → ℝ) :
    densityChartCoordinates24 Q₀ h₀ ht (densityChartPoint24 Q₀ x) = x := by
  let w := (densityChartLinear24 (X:=X)).symm x
  have hW : (w:QMat24 X).IsHermitian ∧ realTrace24 (w:QMat24 X)=0 := w.property
  have hn : ((w:QMat24 X)+Q₀).IsHermitian := hW.1.add h₀
  have ht' : realTrace24 ((w:QMat24 X)+Q₀)=1 := by simp [hW.2,ht]
  suffices hc : densityChartCenter24 Q₀ h₀ ht (densityChartPoint24 Q₀ x) = w by
    change (densityChartLinear24 (X:=X)) (densityChartCenter24 Q₀ h₀ ht
      (densityChartPoint24 Q₀ x)) = x
    rw [hc]
    exact (densityChartLinear24 (X:=X)).apply_symm_apply x
  apply Subtype.ext
  change hermitianProjection24 ((w:QMat24 X)+Q₀) -
    realTrace24 (hermitianProjection24 ((w:QMat24 X)+Q₀)) • Q₀ = (w:QMat24 X)
  simp [hermitianProjection_fix24 hn,ht']

def rawChartInclusion24 : (DensityChartIdx24 X → ℝ) →ₗ[ℝ] QMat24 X :=
  (hermitianTraceZero24 (X:=X)).subtype.comp
      (densityChartLinear24 (X:=X)).symm.toLinearEquiv.toLinearMap

theorem densityChart_projective_test24 {Q₀ : QMat24 X} (h₀ : Q₀.IsHermitian)
    (ht : realTrace24 Q₀=1) (A : QMat24 X →ₗ[ℝ] QMat24 X)
    (p : MvPolynomial (DensityChartIdx24 X) ℝ) :
    ∃ (n : ℕ) (q : MvPolynomial (DensityChartIdx24 X) ℝ),
      ∀ x : DensityChartIdx24 X → ℝ,
        let M := A (densityChartPoint24 Q₀ x)
        let d := realTrace24 M
        d ≠ 0 → MvPolynomial.eval x q = d^n *
          MvPolynomial.eval (densityChartCoordinates24 Q₀ h₀ ht (d⁻¹ • M)) p := by
  let L := A.comp (rawChartInclusion24 (X:=X))
  let B := densityChartCoordinates24 Q₀ h₀ ht
  let D := affineCoordinatePolynomial24 (realTrace24.comp L) (realTrace24 (A Q₀))
  let N := fun i => affineCoordinatePolynomial24 ((LinearMap.proj i).comp (B.comp L)) (B (A Q₀) i)
  obtain ⟨n,q,hq⟩ := qPolynomial_projective_pullback24 p N D
  refine ⟨n,q,?_⟩
  intro x M d hd
  have hp : M = L x + A Q₀ := by
    change A ((rawChartInclusion24 (X:=X)) x + Q₀) = _
    rw [map_add]
    rfl
  have hD : MvPolynomial.eval x D = d := by
    rw [eval_affineCoordinatePolynomial24]
    change realTrace24 (L x) + realTrace24 (A Q₀) = realTrace24 M
    rw [hp,map_add]
  have hN (i : DensityChartIdx24 X) : MvPolynomial.eval x (N i) = B M i := by
    rw [eval_affineCoordinatePolynomial24]
    change B (L x) i + B (A Q₀) i = B M i
    rw [hp,map_add]
    rfl
  rw [hq x (hD ▸ hd),hD]
  have hfun : (fun i => MvPolynomial.eval x (N i) / d) = B (d⁻¹ • M) := by
    funext i
    rw [hN,map_smul]
    change B M i / d = d⁻¹ * B M i
    ring
  rw [hfun]
 
end
end ChenDokovic

namespace ChenDokovic
noncomputable section
open scoped Matrix BigOperators ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem localProductUnitary24 (a : I) (v : EuclideanSpace ℂ I) (hv : ‖v‖=1) :
    ∃ U : Matrix I I ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i, U i a = v i := by
  let f : I → EuclideanSpace ℂ I := fun _ => v
  have ho : Orthonormal ℂ (({a}:Set I).restrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have he : (⟨i,hi⟩ : ({a}:Set I)) = ⟨j,hj⟩ := by
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm
    rw [if_pos he]
    change inner ℂ v v = 1
    simp [inner_self_eq_norm_sq_to_K,hv]
  let ce := EuclideanSpace.basisFun I ℂ
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis ce.toBasis) ho
  refine ⟨ce.toBasis.toMatrix b,ce.toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    ce.toMatrix_orthonormalBasis_self_mul_conjTranspose b,?_⟩
  intro i
  have hba : b a = v := hb a (by simp)
  change ce.toBasis.repr (b a) i = _
  rw [hba]
  exact EuclideanSpace.basisFun_repr I ℂ v i
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
abbrev UIdx24 (X : P → Type*) := (i : P) → X i
abbrev UMat24 (X : P → Type*) := Matrix (UIdx24 X) (UIdx24 X) ℂ
abbrev LocalMaps24 (X : P → Type*) := (i : P) → Matrix (X i) (X i) ℂ

def tensorLocalMaps24 (A : LocalMaps24 X) : UMat24 X := fun x y => ∏ i, A i (x i) (y i)

theorem tensorLocalMaps_mul24 (A B : LocalMaps24 X) :
    tensorLocalMaps24 A * tensorLocalMaps24 B = tensorLocalMaps24 (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply,tensorLocalMaps24,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => A i (x i) k * B i k (y i))).symm

theorem tensorLocalMaps_star24 (A : LocalMaps24 X) :
    (tensorLocalMaps24 A)ᴴ = tensorLocalMaps24 (fun i => (A i)ᴴ) := by
  ext x y
  simp [tensorLocalMaps24,star_prod]

theorem tensorLocalMaps_one24 : tensorLocalMaps24 (X:=X) (fun i => 1) = 1 := by
  classical
  ext x y
  by_cases h : x=y
  · subst y
    simp [tensorLocalMaps24]
  · have hz : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := hz
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensorLocalMaps_unitary24 (A : LocalMaps24 X)
    (hA : ∀ i, (A i)ᴴ * A i = 1) (hA' : ∀ i, A i * (A i)ᴴ = 1) :
    (tensorLocalMaps24 A)ᴴ * tensorLocalMaps24 A = 1 ∧
      tensorLocalMaps24 A * (tensorLocalMaps24 A)ᴴ = 1 := by
  rw [tensorLocalMaps_star24,tensorLocalMaps_mul24,tensorLocalMaps_mul24]
  simp_rw [hA,hA',tensorLocalMaps_one24]
  trivial

theorem productUnitary_target24 (a : UIdx24 X) (v : ∀ i, EuclideanSpace ℂ (X i))
    (hv : ∀ i, ‖v i‖=1) :
    ∃ A : LocalMaps24 X, (∀ i, (A i)ᴴ * A i = 1) ∧ (∀ i, A i * (A i)ᴴ = 1) ∧
      ∀ x, tensorLocalMaps24 A x a = ∏ i, v i (x i) := by
  choose A hL hR hcol using fun i => localProductUnitary24 (a i) (v i) (hv i)
  refine ⟨A,hL,hR,?_⟩
  intro x
  simp [tensorLocalMaps24,hcol]

def localCongruence24 (A : LocalMaps24 X) (M : UMat24 X) : UMat24 X :=
  tensorLocalMaps24 A * M * (tensorLocalMaps24 A)ᴴ

theorem localCongruence_unitary_inv24 (A : LocalMaps24 X)
    (hA : ∀ i, (A i)ᴴ * A i = 1) (hA' : ∀ i, A i * (A i)ᴴ = 1) (M : UMat24 X) :
    localCongruence24 (fun i => (A i)ᴴ) (localCongruence24 A M) = M := by
  obtain ⟨hl,hr⟩ := tensorLocalMaps_unitary24 A hA hA'
  unfold localCongruence24
  rw [← tensorLocalMaps_star24,Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((tensorLocalMaps24 A)ᴴ * tensorLocalMaps24 A) * M *
      ((tensorLocalMaps24 A)ᴴ * tensorLocalMaps24 A) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hl]

theorem localCongruence_rankOne24 (A : LocalMaps24 X) (u : UIdx24 X → ℂ) :
    localCongruence24 A (cutRankOne u) = cutRankOne ((tensorLocalMaps24 A).mulVec u) := by
  ext i j
  simp only [localCongruence24,Matrix.mul_apply,Matrix.conjTranspose_apply,cutRankOne,
    Matrix.mulVec, dotProduct,star_sum,star_mul]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem localCongruence_productTarget24 (a : UIdx24 X)
    (v : ∀ i, EuclideanSpace ℂ (X i)) (hv : ∀ i, ‖v i‖=1) :
    ∃ A : LocalMaps24 X, (∀ i, (A i)ᴴ * A i = 1) ∧ (∀ i, A i * (A i)ᴴ = 1) ∧
      localCongruence24 A (Matrix.single a a (1:ℂ)) =
        multiProductRankOne24 (fun i x => v i x) := by
  classical
  obtain ⟨A,hl,hr,hc⟩ := productUnitary_target24 a v hv
  refine ⟨A,hl,hr,?_⟩
  let e : UIdx24 X → ℂ := fun x => if x=a then 1 else 0
  have he : Matrix.single a a (1:ℂ) = cutRankOne e := by
    ext i j
    by_cases hi : i=a <;> by_cases hj : j=a
    · subst i j; simp [cutRankOne,e]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hj h.2.symm)]
      simp [cutRankOne,e,hj]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hi h.1.symm)]
      simp [cutRankOne,e,hi]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hi h.1.symm)]
      simp [cutRankOne,e,hi]
  rw [he,localCongruence_rankOne24]
  congr 1
  funext x
  simpa [Matrix.mulVec,dotProduct,e,mul_ite] using hc x
theorem tensorLocalMaps_productVec24 (A : LocalMaps24 X) (u : ∀ i,X i → ℂ) :
    (tensorLocalMaps24 A).mulVec (tensorCoordinates24 u) =
      tensorCoordinates24 (fun i => (A i).mulVec (u i)) := by
  funext x
  simp only [Matrix.mulVec,dotProduct,tensorCoordinates24,tensorLocalMaps24,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => A i (x i) k * u i k)).symm

theorem localCongruence_productRay24 (A : LocalMaps24 X) (u : ∀ i,X i → ℂ) :
    localCongruence24 A (multiProductRankOne24 u) =
      multiProductRankOne24 (fun i => (A i).mulVec (u i)) := by
  change localCongruence24 A (cutRankOne (tensorCoordinates24 u)) = _
  rw [localCongruence_rankOne24,tensorLocalMaps_productVec24]
  rfl

lemma localCongruence_add24 (A : LocalMaps24 X) (M N : UMat24 X) :
    localCongruence24 A (M+N) = localCongruence24 A M + localCongruence24 A N := by
  simp [localCongruence24,Matrix.mul_add,Matrix.add_mul]

lemma localCongruence_smul24 (A : LocalMaps24 X) (r : ℂ) (M : UMat24 X) :
    localCongruence24 A (r • M) = r • localCongruence24 A M := by
  simp [localCongruence24,Matrix.mul_smul,Matrix.smul_mul]

theorem localCongruence_sep24 (A : LocalMaps24 X) {M : UMat24 X}
    (hM : M ∈ multiSeparableCone24 X) : localCongruence24 A M ∈ multiSeparableCone24 X := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 X) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem M hM =>
    obtain ⟨u,c,hc,rfl⟩ := hM
    rw [localCongruence_smul24,localCongruence_productRay24]
    exact AddSubmonoid.subset_closure ⟨_,c,hc,rfl⟩
  | zero =>
    simpa [localCongruence24] using (AddSubmonoid.zero_mem (AddSubmonoid.closure (multiSeparableGenerators24 X)))
  | add M N _ _ hM hN =>
    rw [localCongruence_add24]
    exact AddSubmonoid.add_mem _ hM hN

def cutConjVec24 (S : Finset P) (u : ∀ i,X i → ℂ) : (i : P) → X i → ℂ :=
  fun i x => if i ∈ S then star (u i x) else u i x

def cutConjMat24 (S : Finset P) (A : LocalMaps24 X) : LocalMaps24 X :=
  fun i x y => if i ∈ S then star (A i x y) else A i x y

theorem multiPT_productRay24 (S : Finset P) (u : ∀ i,X i → ℂ) :
    multiPartialTranspose24 S (multiProductRankOne24 u) =
      multiProductRankOne24 (cutConjVec24 S u) := by
  ext x y
  simp only [multiPartialTranspose24,multiProductRankOne24,tensorCoordinates24,star_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;>
    simp [multiCutSwap24,cutConjVec24,hi,mul_comm]

theorem cutConjVec_mulVec24 (S : Finset P) (A : LocalMaps24 X) (u : ∀ i,X i → ℂ) :
    cutConjVec24 S (fun i => (A i).mulVec (u i)) =
      fun i => (cutConjMat24 S A i).mulVec (cutConjVec24 S u i) := by
  funext i x
  by_cases hi : i ∈ S <;>
    simp [cutConjVec24,cutConjMat24,Matrix.mulVec,dotProduct,hi,star_sum,star_mul,mul_comm]
lemma multiPT_add24 (S : Finset P) (M N : UMat24 X) :
    multiPartialTranspose24 S (M+N) = multiPartialTranspose24 S M + multiPartialTranspose24 S N := rfl

lemma multiPT_smul24 (S : Finset P) (r : ℂ) (M : UMat24 X) :
    multiPartialTranspose24 S (r•M) = r • multiPartialTranspose24 S M := rfl

theorem localCongruence_PT24 (A : LocalMaps24 X) (S : Finset P) (M : UMat24 X) :
    multiPartialTranspose24 S (localCongruence24 A M) =
      localCongruence24 (cutConjMat24 S A) (multiPartialTranspose24 S M) := by
  have h := productRaySpan_complex24 M
  induction h using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨u,rfl⟩ := hQ
    rw [localCongruence_productRay24,multiPT_productRay24,multiPT_productRay24,
      localCongruence_productRay24,cutConjVec_mulVec24]
  | zero =>
    have hz : multiPartialTranspose24 S (0:UMat24 X) = 0 := rfl
    simp [localCongruence24,hz]
  | add B C _ _ hB hC =>
    rw [localCongruence_add24,multiPT_add24,multiPT_add24,localCongruence_add24,hB,hC]
  | smul r Q _ hQ =>
    rw [localCongruence_smul24,multiPT_smul24,multiPT_smul24,localCongruence_smul24,hQ]
set_option maxHeartbeats 800000 in
theorem localCongruence_grouped24 (A : LocalMaps24 X) (S : Finset P)
    {M : UMat24 X} (hM : groupedCutCone24 S X M) :
    groupedCutCone24 S X (localCongruence24 A M) := by
  classical
  induction hM with
  | zero => simpa [localCongruence24] using (groupedCutCone24.zero (S:=S) (X:=X))
  | add hB hC hB' hC' =>
    rw [localCongruence_add24]
    exact groupedCutCone24.add hB' hC'
  | scale r hr _ h =>
    rw [localCongruence_smul24]
    exact groupedCutCone24.scale r hr h
  | product u v =>
    letI FI : Fintype {i : P // i ∈ S} := Fintype.ofFinite _
    letI FJ : Fintype {i : P // i ∉ S} := Fintype.ofFinite _
    let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) X
    let u' := (tensorLocalMaps24 (fun i : {i // i ∈ S} => A i)).mulVec u
    let v' := (tensorLocalMaps24 (fun i : {i // i ∉ S} => A i)).mulVec v
    rw [localCongruence_rankOne24]
    convert groupedCutCone24.product (S:=S) u' v' using 2
    funext x
    let q (i : P) (y : X i) := A i (x i) y
    let f (y : (i : {i // i ∈ S}) → X i) : ℂ := (∏ i : {i // i ∈ S},q i (y i))*u y
    let g (y : (i : {i // i ∉ S}) → X i) : ℂ := (∏ i : {i // i ∉ S},q i (y i))*v y
    have hsplit (y : UIdx24 X) :
        tensorLocalMaps24 A x y * groupedCutTensor24 S u v y = f (e y).1 * g (e y).2 := by
      have hs := Finset.prod_subtype (p:=fun i => i ∈ S) (F:=FI)
        (Finset.univ.filter (fun i => i ∈ S)) (by simp) (fun i => q i (y i))
      have ht := Finset.prod_subtype (p:=fun i => i ∉ S) (F:=FJ)
        (Finset.univ.filter (fun i => i ∉ S)) (by simp) (fun i => q i (y i))
      have hh := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S) (fun i => q i (y i))
      change (∏ i,q i (y i)) * (u _ * v _) =
        (((∏ i : {i // i ∈ S}, q i (y i)) * u _) *
        ((∏ i : {i // i ∉ S}, q i (y i)) * v _))
      rw [show (e y).1 = (fun i : {i // i ∈ S} => y i) from rfl, show (e y).2 = (fun i : {i // i ∉ S} => y i) from rfl]
      rw [← hs,← ht,← hh]
      ring
    change (∑ y, tensorLocalMaps24 A x y * groupedCutTensor24 S u v y) =
      (∑ y,f y) * (∑ y,g y)
    simp_rw [hsplit]
    rw [e.sum_comp (fun y => f y.1 * g y.2)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem localCongruence_trace24 (A : LocalMaps24 X) (hA : ∀ i, (A i)ᴴ * A i = 1)
    (M : UMat24 X) : (localCongruence24 A M).trace = M.trace := by
  have hl : (tensorLocalMaps24 A)ᴴ * tensorLocalMaps24 A = 1 := by
    rw [tensorLocalMaps_star24,tensorLocalMaps_mul24]
    simp_rw [hA,tensorLocalMaps_one24]
  unfold localCongruence24
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hl,one_mul]

theorem cutConjMat_unitary24 (A : LocalMaps24 X) (S : Finset P)
    (hA : ∀ i, (A i)ᴴ * A i = 1) :
    ∀ i, (cutConjMat24 S A i)ᴴ * cutConjMat24 S A i = 1 := by
  classical
  intro i
  by_cases hi : i ∈ S
  · ext x y
    have he := congrArg (fun M : Matrix (X i) (X i) ℂ => star (M x y)) (hA i)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,star_sum,star_mul,cutConjMat24,
      hi,mul_comm,Matrix.one_apply] at he ⊢
    exact he
  · have hEq : cutConjMat24 S A i = A i := by ext x y; simp [cutConjMat24,hi]
    rw [hEq]
    exact hA i

theorem localCongruence_unitary_posDef24 (A : LocalMaps24 X) (hA : ∀ i, (A i)ᴴ * A i = 1)
    {M : UMat24 X} (hM : M.PosDef) : (localCongruence24 A M).PosDef := by
  apply hM.mul_mul_conjTranspose_same
  intro x y h
  have hl : (tensorLocalMaps24 A)ᴴ * tensorLocalMaps24 A = 1 := by
    rw [tensorLocalMaps_star24,tensorLocalMaps_mul24]
    simp_rw [hA,tensorLocalMaps_one24]
  have hr : tensorLocalMaps24 A * (tensorLocalMaps24 A)ᴴ = 1 :=
    Matrix.mul_eq_one_comm.mp hl
  have he := congrArg (fun v => v ᵥ* (tensorLocalMaps24 A)ᴴ) h
  simpa [Matrix.vecMul_vecMul,hr] using he

theorem localCongruence_unitary_strictPPT24 (A : LocalMaps24 X)
    (hA : ∀ i, (A i)ᴴ * A i = 1) {M : UMat24 X}
    (hM : ∀ S, (multiPartialTranspose24 S M).PosDef) :
    ∀ S, (multiPartialTranspose24 S (localCongruence24 A M)).PosDef := by
  intro S
  rw [localCongruence_PT24]
  exact localCongruence_unitary_posDef24 _ (cutConjMat_unitary24 A S hA) (hM S)
end
end ChenDokovic
#print axioms ChenDokovic.productUnitary_target24
#print axioms ChenDokovic.localCongruence_grouped24
#print axioms ChenDokovic.localCongruence_unitary_strictPPT24


namespace ChenDokovic
noncomputable section
open scoped Matrix BigOperators Topology ComplexOrder
open Filter
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

abbrev FilterIdx24 (X : P → Type*) := (i : P) → X i
abbrev FilterMat24 (X : P → Type*) := Matrix (FilterIdx24 X) (FilterIdx24 X) ℂ

def filterWeight24 (a v : FilterIdx24 X) (δ : ℝ) : ℝ :=
  ∏ i, if v i = a i then 1 else δ

def filterRaw24 (a : FilterIdx24 X) (M : FilterMat24 X) (δ : ℝ) : FilterMat24 X :=
  fun x y => (filterWeight24 a x δ : ℂ) * (filterWeight24 a y δ : ℂ) * M x y

def filterDiagonal24 (a : FilterIdx24 X) (δ : ℝ) : FilterMat24 X :=
  Matrix.diagonal (fun x => (filterWeight24 a x δ : ℂ))

lemma filterRaw_congruence24 (a : FilterIdx24 X) (M : FilterMat24 X) (δ : ℝ) :
    filterRaw24 a M δ = filterDiagonal24 a δ * M * (filterDiagonal24 a δ)ᴴ := by
  have he : (filterDiagonal24 a δ)ᴴ = filterDiagonal24 a δ := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [filterDiagonal24]
    · have h' : j ≠ i := Ne.symm h
      simp [filterDiagonal24,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ h']
  rw [he]
  ext i j
  simp only [filterDiagonal24,Matrix.mul_diagonal,Matrix.diagonal_mul,filterRaw24]
  ring

lemma filterWeights_cutSwap24 (S : Finset P) (a x y : FilterIdx24 X) (δ : ℝ) :
    filterWeight24 a (multiCutSwap24 S x y) δ * filterWeight24 a (multiCutSwap24 S y x) δ =
    filterWeight24 a x δ * filterWeight24 a y δ := by
  simp only [filterWeight24,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [multiCutSwap24,hi,mul_comm]
  · simp [multiCutSwap24,hi]

theorem filterRaw_partialTranspose24 (S : Finset P) (a : FilterIdx24 X)
    (M : FilterMat24 X) (δ : ℝ) :
    multiPartialTranspose24 S (filterRaw24 a M δ) =
      filterRaw24 a (multiPartialTranspose24 S M) δ := by
  ext i j
  change ((_ : ℂ) * (_ : ℂ)) * _ = ((_ : ℂ) * (_ : ℂ)) * _
  have hw := congrArg Complex.ofReal (filterWeights_cutSwap24 S a i j δ)
  simp only [Complex.ofReal_mul] at hw
  rw [hw]
  rfl

lemma filterWeight_zero24 (a x : FilterIdx24 X) :
    filterWeight24 a x 0 = if x=a then 1 else 0 := by
  by_cases h : x=a
  · subst x
    simp [filterWeight24]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ a i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma continuous_filterWeight24 (a x : FilterIdx24 X) :
    Continuous fun δ : ℝ => filterWeight24 a x δ := by
  apply continuous_finset_prod
  intro i _
  by_cases h : x i=a i
  · change Continuous (fun δ : ℝ => if x i = a i then 1 else δ)
    simpa [h] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  · change Continuous (fun δ : ℝ => if x i = a i then 1 else δ)
    simpa [h] using (continuous_id : Continuous (fun δ : ℝ => δ))

lemma continuous_filterRaw24 (a : FilterIdx24 X) (M : FilterMat24 X) :
    Continuous fun δ : ℝ => filterRaw24 a M δ := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((Complex.continuous_ofReal.comp (continuous_filterWeight24 a i)).mul
    (Complex.continuous_ofReal.comp (continuous_filterWeight24 a j))).mul continuous_const

def filterDenominator24 (a : FilterIdx24 X) (M : FilterMat24 X) (δ : ℝ) : ℝ :=
  (filterRaw24 a M δ).trace.re

def filterNormalized24 (a : FilterIdx24 X) (M : FilterMat24 X) (δ : ℝ) : FilterMat24 X :=
  fun x y => (filterRaw24 a M δ) x y / (filterDenominator24 a M δ : ℂ)

lemma filterDenominator_zero24 (a : FilterIdx24 X) (M : FilterMat24 X) :
    filterDenominator24 a M 0 = (M a a).re := by
  unfold filterDenominator24 Matrix.trace
  have hf (i : FilterIdx24 X) : filterRaw24 a M 0 i i = if i=a then M a a else 0 := by
    by_cases hi : i=a
    · subst i
      simp [filterRaw24,filterWeight_zero24]
    · simp [filterRaw24,filterWeight_zero24,hi]
  simp_rw [Matrix.diag_apply,hf]
  simp

theorem filterNormalized_tendsto_product24 (a : FilterIdx24 X) (M : FilterMat24 X)
    (hreal : M a a = ((M a a).re : ℂ)) (hpos : 0 < (M a a).re) :
    Tendsto (filterNormalized24 a M) (𝓝 0) (𝓝 (Matrix.single a a (1:ℂ))) := by
  have hD : Continuous (filterDenominator24 a M) := by
    unfold filterDenominator24 Matrix.trace
    exact Complex.continuous_re.comp (continuous_finset_sum _ (fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp (continuous_filterRaw24 a M))))
  have hn : (filterDenominator24 a M 0 : ℂ) ≠ 0 := by
    simpa [filterDenominator_zero24] using hpos.ne'
  have hc : ContinuousAt (filterNormalized24 a M) 0 := by
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    exact ((continuous_apply j).comp ((continuous_apply i).comp (continuous_filterRaw24 a M))).continuousAt.div
      (Complex.continuous_ofReal.comp hD).continuousAt hn
  have he : filterNormalized24 a M 0 = Matrix.single a a (1:ℂ) := by
    ext i j
    by_cases hi : i=a <;> by_cases hj : j=a
    · subst i j
      have hp : ((M a a).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      simpa only [filterNormalized24,filterRaw24,filterWeight_zero24,if_true,
        Complex.ofReal_one,one_mul,filterDenominator_zero24,Matrix.single_apply_same] using
        ((congrArg (fun z : ℂ => z / ((M a a).re : ℂ)) hreal).trans (div_self hp))
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hj h.2.symm)]
      simp [filterNormalized24,filterRaw24,filterWeight_zero24,hj]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hi h.1.symm)]
      simp [filterNormalized24,filterRaw24,filterWeight_zero24,hi]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hi h.1.symm)]
      simp [filterNormalized24,filterRaw24,filterWeight_zero24,hi]
  rwa [← he]
lemma filterRaw_add24 (a : FilterIdx24 X) (δ : ℝ) (M N : FilterMat24 X) :
    filterRaw24 a (M+N) δ = filterRaw24 a M δ + filterRaw24 a N δ := by
  ext i j
  simp [filterRaw24,mul_add]

lemma filterRaw_smul24 (a : FilterIdx24 X) (δ : ℝ) (r : ℂ) (M : FilterMat24 X) :
    filterRaw24 a (r • M) δ = r • filterRaw24 a M δ := by
  ext i j
  simp only [filterRaw24,Matrix.smul_apply,smul_eq_mul]
  ring

lemma filterRaw_rankOne24 (a : FilterIdx24 X) (δ : ℝ) (u : FilterIdx24 X → ℂ) :
    filterRaw24 a (cutRankOne u) δ = cutRankOne (fun x => (filterWeight24 a x δ:ℂ) * u x) := by
  ext i j
  simp [filterRaw24,cutRankOne,star_mul]
  ring

theorem filterRaw_separable24 (a : FilterIdx24 X) (δ : ℝ)
    {M : FilterMat24 X} (hM : M ∈ multiSeparableCone24 X) :
    filterRaw24 a M δ ∈ multiSeparableCone24 X := by
  classical
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 X) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem A hA =>
    obtain ⟨u,c,hc,rfl⟩ := hA
    rw [filterRaw_smul24]
    apply AddSubmonoid.subset_closure
    refine ⟨fun i x => ((if x=a i then (1:ℝ) else δ):ℂ) * u i x,c,hc,?_⟩
    congr 1
    change filterRaw24 a (cutRankOne (tensorCoordinates24 u)) δ = _
    rw [filterRaw_rankOne24]
    congr 1
    funext x
    simp only [filterWeight24,tensorCoordinates24,Complex.ofReal_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  | zero =>
    have hz : filterRaw24 a (0:FilterMat24 X) δ = 0 := by ext i j; simp [filterRaw24]
    rw [hz]
    exact AddSubmonoid.zero_mem _
  | add A B _ _ ha hb =>
    rw [filterRaw_add24]
    exact AddSubmonoid.add_mem _ ha hb

theorem filterRaw_grouped24 (a : FilterIdx24 X) (δ : ℝ) (S : Finset P)
    {M : FilterMat24 X} (hM : groupedCutCone24 S X M) :
    groupedCutCone24 S X (filterRaw24 a M δ) := by
  classical
  induction hM with
  | zero =>
    have hz : filterRaw24 a (0:FilterMat24 X) δ = 0 := by ext i j; simp [filterRaw24]
    rw [hz]
    exact groupedCutCone24.zero
  | add hA hB ha hb =>
    rw [filterRaw_add24]
    exact groupedCutCone24.add ha hb
  | scale r hr hM h =>
    rw [filterRaw_smul24]
    exact groupedCutCone24.scale r hr h
  | product u v =>
    letI FI : Fintype {i : P // i ∈ S} := Fintype.ofFinite _
    letI FJ : Fintype {i : P // i ∉ S} := Fintype.ofFinite _
    let u' := fun x : (i : {i // i ∈ S}) → X i =>
      (∏ i : {i // i ∈ S}, ((if x i=a i then (1:ℝ) else δ):ℂ)) * u x
    let v' := fun x : (i : {i // i ∉ S}) → X i =>
      (∏ i : {i // i ∉ S}, ((if x i=a i then (1:ℝ) else δ):ℂ)) * v x
    rw [filterRaw_rankOne24]
    convert groupedCutCone24.product (S:=S) u' v' using 2
    funext x
    let q (i : P) : ℂ := ((if x i=a i then (1:ℝ) else δ):ℂ)
    have hs := Finset.prod_subtype (p := fun i => i ∈ S) (F := FI)
      (Finset.univ.filter (fun i => i ∈ S)) (by simp) q
    have hs' := Finset.prod_subtype (p := fun i => i ∉ S) (F := FJ)
      (Finset.univ.filter (fun i => i ∉ S)) (by simp) q
    have hprod := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S) q
    simp only [filterWeight24,Complex.ofReal_prod,groupedCutTensor24,u',v']
    simp only [apply_ite Complex.ofReal]
    change (∏ i,q i) * (u _ * v _) = ((∏ i : {i // i ∈ S}, q i) * u _) *
      ((∏ i : {i // i ∉ S}, q i)*v _)
    rw [← hs, ← hs',← hprod]
    ring
lemma filterWeight_pos24 (a x : FilterIdx24 X) {δ : ℝ} (hδ : 0 < δ) :
    0 < filterWeight24 a x δ := by
  apply Finset.prod_pos
  intro i _
  split_ifs <;> positivity

lemma filterWeight_inv24 (a x : FilterIdx24 X) {δ : ℝ} :
    filterWeight24 a x δ⁻¹ = (filterWeight24 a x δ)⁻¹ := by
  unfold filterWeight24
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

theorem filterRaw_inv24 (a : FilterIdx24 X) (M : FilterMat24 X) {δ : ℝ} (hδ : 0 < δ) :
    filterRaw24 a (filterRaw24 a M δ) δ⁻¹ = M := by
  ext i j
  have hi : (filterWeight24 a i δ : ℂ) ≠ 0 := by exact_mod_cast (filterWeight_pos24 a i hδ).ne'
  have hj : (filterWeight24 a j δ : ℂ) ≠ 0 := by exact_mod_cast (filterWeight_pos24 a j hδ).ne'
  simp only [filterRaw24,filterWeight_inv24,Complex.ofReal_inv]
  field_simp

theorem filterRaw_separable_iff24 (a : FilterIdx24 X) {δ : ℝ} (hδ : 0<δ)
    {M : FilterMat24 X} :
    filterRaw24 a M δ ∈ multiSeparableCone24 X ↔ M ∈ multiSeparableCone24 X := by
  refine ⟨fun h => ?_,filterRaw_separable24 a δ⟩
  have hn := filterRaw_separable24 a δ⁻¹ h
  rwa [filterRaw_inv24 a M hδ] at hn

theorem filterRaw_grouped_iff24 (a : FilterIdx24 X) {δ : ℝ} (hδ : 0<δ)
    (S : Finset P) {M : FilterMat24 X} :
    groupedCutCone24 S X (filterRaw24 a M δ) ↔ groupedCutCone24 S X M := by
  refine ⟨fun h => ?_,filterRaw_grouped24 a δ S⟩
  have hn := filterRaw_grouped24 a δ⁻¹ S h
  rwa [filterRaw_inv24 a M hδ] at hn

theorem filterRaw_posDef24 (a : FilterIdx24 X) {δ : ℝ} (hδ : 0<δ)
    {M : FilterMat24 X} (hM : M.PosDef) : (filterRaw24 a M δ).PosDef := by
  rw [filterRaw_congruence24]
  apply hM.mul_mul_conjTranspose_same
  intro x y h
  funext i
  have he := congrFun h i
  simp only [filterDiagonal24,Matrix.vecMul_diagonal] at he
  exact mul_right_cancel₀ (by exact_mod_cast (filterWeight_pos24 a i hδ).ne') he

theorem filterRaw_strictPPT_iff24 (a : FilterIdx24 X) {δ : ℝ} (hδ : 0<δ)
    (M : FilterMat24 X) :
    (∀ S, (multiPartialTranspose24 S (filterRaw24 a M δ)).PosDef) ↔
      (∀ S, (multiPartialTranspose24 S M).PosDef) := by
  constructor
  · intro h S
    have hv := filterRaw_posDef24 a (inv_pos.mpr hδ) (h S)
    rwa [← filterRaw_partialTranspose24,filterRaw_inv24 a M hδ] at hv
  · intro h S
    rw [filterRaw_partialTranspose24]
    exact filterRaw_posDef24 a hδ (h S)
theorem filterDenominator_invNorm24 (a : FilterIdx24 X) (M : FilterMat24 X)
    {δ : ℝ} (hδ : 0 < δ) (hT : M.trace.re = 1) (hD : 0 < filterDenominator24 a M δ) :
    filterDenominator24 a (filterNormalized24 a M δ) δ⁻¹ =
      (filterDenominator24 a M δ)⁻¹ := by
  let d := filterDenominator24 a M δ
  have he : filterNormalized24 a M δ = (d:ℂ)⁻¹ • filterRaw24 a M δ := by
    ext i j
    simp [filterNormalized24,d,div_eq_mul_inv,mul_comm]
  unfold filterDenominator24
  rw [he,filterRaw_smul24,filterRaw_inv24 a M hδ,Matrix.trace_smul,smul_eq_mul]
  simp [← Complex.ofReal_inv,Complex.mul_re,hT,d]
  rfl

theorem filterNormalized_inverse24 (a : FilterIdx24 X) (M : FilterMat24 X)
    {δ : ℝ} (hδ : 0 < δ) (hT : M.trace.re = 1) (hD : 0 < filterDenominator24 a M δ) :
    filterNormalized24 a (filterNormalized24 a M δ) δ⁻¹ = M := by
  let d := filterDenominator24 a M δ
  have hD' : (d:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : filterNormalized24 a M δ = (d:ℂ)⁻¹ • filterRaw24 a M δ := by
    ext i j
    simp [filterNormalized24,d,div_eq_mul_inv,mul_comm]
  have hn := filterDenominator_invNorm24 a M hδ hT hD
  ext i j
  change (filterRaw24 a (filterNormalized24 a M δ) δ⁻¹) i j /
    (filterDenominator24 a (filterNormalized24 a M δ) δ⁻¹ : ℂ) = M i j
  rw [hn,he,filterRaw_smul24,filterRaw_inv24 a M hδ]
  change (d:ℂ)⁻¹ * M i j / ((d⁻¹:ℝ):ℂ) = _
  rw [Complex.ofReal_inv]
  field_simp

lemma filterNormalized_realTrace24 (a : FilterIdx24 X) (M : FilterMat24 X)
    (δ : ℝ) (hD : 0 < filterDenominator24 a M δ) :
    (filterNormalized24 a M δ).trace.re = 1 := by
  let d := filterDenominator24 a M δ
  have he : filterNormalized24 a M δ = (d:ℂ)⁻¹ • filterRaw24 a M δ := by
    ext i j
    simp [filterNormalized24,d,div_eq_mul_inv,mul_comm]
  rw [he,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change d⁻¹ * d = 1
  exact inv_mul_cancel₀ hD.ne'


end
end ChenDokovic
#print axioms ChenDokovic.filterRaw_grouped_iff24
#print axioms ChenDokovic.filterRaw_strictPPT_iff24
#print axioms ChenDokovic.filterNormalized_tendsto_product24

#print axioms ChenDokovic.densityChart_projective_test24
#print axioms ChenDokovic.filterNormalized_inverse24


namespace ChenDokovic
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise BigOperators
section CompactHull

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

def boundedMixture24 (S : Set V) (n : ℕ) : Set V :=
  (fun a : (Fin n → ℝ) × (Fin n → V) => ∑ i, a.1 i • a.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ Set.univ.pi (fun _ => S))

lemma boundedMixture_compact24 {S : Set V} (hS : IsCompact S) (n : ℕ) :
    IsCompact (boundedMixture24 S n) := by
  apply ((isCompact_stdSimplex (Fin n)).prod (isCompact_univ_pi (fun _ => hS))).image
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))

lemma boundedMixture_subset_convexHull24 (S : Set V) (n : ℕ) :
    boundedMixture24 S n ⊆ convexHull ℝ S := by
  rintro x ⟨⟨w,z⟩,⟨hW,hZ⟩,rfl⟩
  have hz i : z i ∈ S := Set.mem_pi.mp hZ _ (Set.mem_univ _)
  have h := Finset.centerMass_mem_convexHull Finset.univ (fun i _ => hW.1 i)
    (by rw [hW.2]; norm_num) (fun i _ => hz i)
  simpa [Finset.centerMass,hW.2] using h

theorem compact_convexHull_finiteDim24 [FiniteDimensional ℝ V] {S : Set V} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let N := Module.finrank ℝ V+2
  have he : convexHull ℝ S = ⋃ n : Fin N, boundedMixture24 S n := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨I,FI,z,w,hz,hInd,hw,hw1,hxSum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      letI : Fintype I := FI
      have hp : 0 < Fintype.card I := by
        by_contra! ha
        have hE : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
        haveI : IsEmpty I := hE
        simp at hw1
      letI : Nonempty I := Fintype.card_pos_iff.mp hp
      have hc : Fintype.card I < N := by
        rw [← hInd.finrank_vectorSpan_add_one]
        have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
        dsimp [N]
        omega
      let k : Fin N := ⟨Fintype.card I,hc⟩
      let e := (Fintype.equivFin I).symm
      refine Set.mem_iUnion.mpr ⟨k,⟨(w ∘ e,z ∘ e),⟨?_,?_⟩,?_⟩⟩
      · exact ⟨fun i => (hw (e i)).le,(Equiv.sum_comp e w).trans hw1⟩
      · exact Set.mem_pi.mpr (fun i _ => hz ⟨e i,rfl⟩)
      · exact (Equiv.sum_comp e (fun i => w i • z i)).trans hxSum
    · exact Set.iUnion_subset (fun n => boundedMixture_subset_convexHull24 S n)
  rw [he]
  exact isCompact_iUnion (fun n => boundedMixture_compact24 hS n)

end CompactHull


variable {P : Type*} [Fintype P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

def multiLocalMassOpen24 (u : ∀ i,X i → ℂ) (i : P) : ℝ :=
  ∑ a : X i, Complex.normSq (u i a)

def multiUnitProductOpen24 (X : P → Type*) [∀ i,Fintype (X i)] : Set (QMat24 X) :=
  multiProductRankOne24 '' {u : ∀ i,X i → ℂ | ∀ i, multiLocalMassOpen24 u i = 1}

lemma multiLocalMassOpen_nonneg24 (u : ∀ i,X i → ℂ) (i : P) :
    0 ≤ multiLocalMassOpen24 u i := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

lemma multiProductMassOpen_formula24 (u : ∀ i,X i → ℂ) :
    realTrace24 (multiProductRankOne24 u) = ∏ i, multiLocalMassOpen24 u i := by
  classical
  rw [qRay_trace24]
  simp only [tensorCoordinates24, map_prod, multiLocalMassOpen24]
  exact (Fintype.prod_sum (fun i a => Complex.normSq (u i a))).symm

lemma multiUnitProductOpen_subset_normalized24 :
    multiUnitProductOpen24 X ⊆ normalizedProductRays24 X := by
  rintro M ⟨u,hu,rfl⟩
  refine ⟨multiProductRankOne24 u,1,⟨u,rfl⟩,zero_le_one,by simp,?_⟩
  rw [multiProductMassOpen_formula24]
  have he (i : P) : multiLocalMassOpen24 u i = 1 := hu i
  simp [he]

lemma normalizedProductRays_subset_unitOpen24 :
    normalizedProductRays24 X ⊆ multiUnitProductOpen24 X := by
  rintro M ⟨Q,c,⟨u,rfl⟩,hc,rfl,hT⟩
  have hm : c * (∏ i,multiLocalMassOpen24 u i) = 1 := by
    rw [map_smul,smul_eq_mul,multiProductMassOpen_formula24] at hT
    exact hT
  have h : ∀ i, 0 < multiLocalMassOpen24 u i := by
    intro i
    by_contra! hh
    have hz := hh.antisymm (multiLocalMassOpen_nonneg24 u i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero] at hm
    exact zero_ne_one hm
  let r i := Real.sqrt (multiLocalMassOpen24 u i)
  let v : ∀ i,X i → ℂ := fun i b => ((r i)⁻¹:ℝ) * u i b
  have hr i : 0 < r i := Real.sqrt_pos.2 (h i)
  have hrs i : (r i)^2 = multiLocalMassOpen24 u i := Real.sq_sqrt (h i).le
  have hv i : multiLocalMassOpen24 v i = 1 := by
    simp only [multiLocalMassOpen24,v,Complex.normSq_mul,Complex.normSq_ofReal]
    rw [← Finset.mul_sum]
    change (r i)⁻¹ * (r i)⁻¹ * multiLocalMassOpen24 u i = 1
    rw [← hrs i]
    field_simp [(hr i).ne']
  refine ⟨v,hv,?_⟩
  have he i b : u i b = (r i:ℂ) * v i b := by
    dsimp [v]
    rw [Complex.ofReal_inv,← mul_assoc]
    field_simp [(show (r i:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (hr i).ne')]
  have hvec (x : FullIdx24 X) : tensorCoordinates24 u x =
      (∏ i, (r i:ℂ))*tensorCoordinates24 v x := by
    unfold tensorCoordinates24
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => he i (x i))
  have hmass : (∏ i, (r i:ℂ)) * (∏ i, (r i:ℂ)) = ((∏ i,multiLocalMassOpen24 u i):ℂ) := by
    rw [← Finset.prod_mul_distrib]
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact_mod_cast (show r i*r i = multiLocalMassOpen24 u i by rw [← pow_two,hrs])
  have hrstar : star (∏ i, (r i:ℂ)) = ∏ i, (r i:ℂ) := by
    simp only [star_prod]
    exact Finset.prod_congr rfl (fun i _ => Complex.conj_ofReal _)
  apply Matrix.ext
  intro x y
  change tensorCoordinates24 v x * star (tensorCoordinates24 v y) =
    (c:ℂ) * (tensorCoordinates24 u x * star (tensorCoordinates24 u y))
  rw [hvec,hvec,star_mul,hrstar]
  have hm' : (c:ℂ) * ((∏ i,multiLocalMassOpen24 u i):ℂ) = 1 := by exact_mod_cast hm
  calc
    _ = ((c:ℂ) * ((∏ i,multiLocalMassOpen24 u i):ℂ)) *
      (tensorCoordinates24 v x * star (tensorCoordinates24 v y)) := by rw [hm',one_mul]
    _ = _ := by rw [← hmass]; ring

lemma normalizedProductRays_eq_unitOpen24 :
    normalizedProductRays24 X = multiUnitProductOpen24 X :=
  Set.Subset.antisymm normalizedProductRays_subset_unitOpen24 multiUnitProductOpen_subset_normalized24

lemma normalizedProductRays_compactOpen24 : IsCompact (normalizedProductRays24 X) := by
  rw [normalizedProductRays_eq_unitOpen24]
  let U : Set (∀ i,X i → ℂ) := {u | ∀ i, multiLocalMassOpen24 u i = 1}
  have hclosed : IsClosed U := by
    rw [show U = ⋂ i : P, (fun u => multiLocalMassOpen24 u i) ⁻¹' {1} from by ext x; simp [U]]
    refine isClosed_iInter (fun i => isClosed_singleton.preimage ?_)
    unfold multiLocalMassOpen24
    exact continuous_finset_sum _ (fun a _ =>
      Complex.continuous_normSq.comp ((continuous_apply a).comp (continuous_apply i)))
  let B : Set (∀ i,X i → ℂ) := Set.univ.pi (fun _ => Set.univ.pi (fun _ => Metric.closedBall (0:ℂ) 1))
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  have hsub : U ⊆ B := by
    intro u hu
    apply Set.mem_pi.mpr
    intro i _
    apply Set.mem_pi.mpr
    intro a _
    rw [Metric.mem_closedBall,dist_zero_right]
    have ha : Complex.normSq (u i a) ≤ 1 := (Finset.single_le_sum
      (fun j _ => Complex.normSq_nonneg (u i j)) (Finset.mem_univ a)).trans_eq (hu i)
    rw [Complex.normSq_eq_norm_sq] at ha
    nlinarith [norm_nonneg (u i a)]
  apply (hB.of_isClosed_subset hclosed hsub).image
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  unfold multiProductRankOne24 tensorCoordinates24
  exact (continuous_finset_prod _ (fun i _ => (continuous_apply (x i)).comp (continuous_apply i))).mul
    (continuous_star.comp (continuous_finset_prod _ (fun i _ => (continuous_apply (y i)).comp (continuous_apply i))))

def traceOneSeparableOpen24 (X : P → Type*) [∀ i,Fintype (X i)] : Set (QMat24 X) :=
  {M | realTrace24 M = 1 ∧ M ∈ multiSeparableCone24 X}

lemma normalizedProductRays_sepOpen24 {M : QMat24 X} (hM : M ∈ normalizedProductRays24 X) :
    M ∈ multiSeparableCone24 X := by
  rcases hM with ⟨Q,r,⟨u,rfl⟩,hr,rfl,_⟩
  exact AddSubmonoid.subset_closure ⟨u,r,hr,rfl⟩

lemma separableCone_convexOpen24 : Convex ℝ (multiSeparableCone24 X : Set (QMat24 X)) := by
  intro x hx y hy a b ha hb _
  exact (multiSeparableCone24 _).add_mem (multiSeparableCone24_smul a ha hx)
    (multiSeparableCone24_smul b hb hy)

lemma qNormalise_rayOpen24 (Q₀ : QMat24 X) (h₀ : Q₀ ∈ normalizedProductRays24 X)
    (A : QMat24 X) (hA : A ∈ productRaySpanSet24 X) :
    0 ≤ realTrace24 A ∧ ∃ Q ∈ normalizedProductRays24 X, A = realTrace24 A • Q := by
  by_cases h : A = 0
  · subst A
    exact ⟨by simp,⟨Q₀,h₀,by simp⟩⟩
  · have hp := qRay_trace_pos24 hA h
    refine ⟨hp.le,⟨(realTrace24 A)⁻¹ • A, ?_,?_⟩⟩
    · refine ⟨A,_,hA, inv_nonneg.mpr hp.le,rfl,?_⟩
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']
    · rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

lemma sepCone_normalizedOpen24 {Q₀ M : QMat24 X} (h₀ : Q₀ ∈ normalizedProductRays24 X)
    (hM : M ∈ multiSeparableCone24 X) :
    0 ≤ realTrace24 M ∧ ∃ Q ∈ convexHull ℝ (normalizedProductRays24 X),
      M = realTrace24 M • Q := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 X) at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem A hA =>
    obtain ⟨u,c,hc,rfl⟩ := hA
    obtain ⟨hmu,Q,hQ,hR⟩ := qNormalise_rayOpen24 Q₀ h₀
      (multiProductRankOne24 u) ⟨u,rfl⟩
    change 0 ≤ realTrace24 (c • multiProductRankOne24 u) ∧
      ∃ Q ∈ convexHull ℝ (normalizedProductRays24 X),
        c • multiProductRankOne24 u = realTrace24 (c • multiProductRankOne24 u) • Q
    rw [map_smul,smul_eq_mul]
    exact ⟨mul_nonneg hc hmu,⟨Q,subset_convexHull ℝ _ hQ,by rw [← smul_smul,← hR]⟩⟩
  | zero =>
    exact ⟨by simp,⟨Q₀,subset_convexHull ℝ _ h₀,by simp⟩⟩
  | add A B hA hB ihA ihB =>
    obtain ⟨ha,Q,hQ,heA⟩ := ihA
    obtain ⟨hb,R,hR,heB⟩ := ihB
    let a := realTrace24 A
    let b := realTrace24 B
    let c := a+b
    have hc : 0 ≤ c := add_nonneg ha hb
    have htr : realTrace24 (A+B) = c := by simp [a,b,c]
    refine ⟨by rwa [htr],?_⟩
    by_cases hz : c = 0
    · have HzA : a=0 := by dsimp [c] at hz; linarith
      have HzB : b=0 := by dsimp [c] at hz; linarith
      have eA : A = 0 := by rw [heA,show realTrace24 A = 0 from HzA,zero_smul]
      have eB : B = 0 := by rw [heB,show realTrace24 B = 0 from HzB,zero_smul]
      exact ⟨Q,hQ,by rw [htr,hz,zero_smul,eA,eB,zero_add]⟩
    · have hc' : 0 < c := hc.lt_of_ne (Ne.symm hz)
      let T := (a/c) • Q+(b/c) • R
      have hcoef : a/c+b/c=1 := by field_simp; rfl
      have hT : T ∈ convexHull ℝ (normalizedProductRays24 X) :=
        convex_convexHull ℝ _ hQ hR (div_nonneg ha hc) (div_nonneg hb hc) hcoef
      refine ⟨T,hT,?_⟩
      rw [htr]
      have ea : c*(a/c)=a := by field_simp
      have eb : c*(b/c)=b := by field_simp
      calc
        A+B = a • Q+b • R := congrArg₂ (· + ·) heA heB
        _ = c • T := by simp [T,smul_add,smul_smul,ea,eb]

theorem traceOneSeparable_eq_convexHullOpen24 {Q₀ : QMat24 X}
    (h₀ : Q₀ ∈ normalizedProductRays24 X) :
    traceOneSeparableOpen24 X = convexHull ℝ (normalizedProductRays24 X) := by
  apply Set.Subset.antisymm
  · rintro M ⟨hT,hM⟩
    obtain ⟨_,Q,hQ,he⟩ := sepCone_normalizedOpen24 h₀ hM
    rw [hT,one_smul] at he
    exact he.symm ▸ hQ
  · intro M hM
    refine ⟨?_, convexHull_min (fun _ h => normalizedProductRays_sepOpen24 h)
      separableCone_convexOpen24 hM⟩
    let S : Set (QMat24 X) := {M | realTrace24 M=1}
    have hSc : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      change realTrace24 (a • x+b • y) = 1
      rw [map_add,map_smul,map_smul,show realTrace24 x=1 from hx,show realTrace24 y=1 from hy]
      simpa using hab
    exact convexHull_min (fun M h => by obtain ⟨_,_,_,_,_,hh⟩ := h; exact hh) hSc hM

set_option maxHeartbeats 1200000 in
theorem traceOneSeparable_compactOpen24 {Q₀ : QMat24 X} (h₀ : Q₀ ∈ normalizedProductRays24 X) :
    IsCompact (traceOneSeparableOpen24 X) := by
  rw [traceOneSeparable_eq_convexHullOpen24 h₀]
  letI : Module.Finite ℝ (FullIdx24 X → ℂ) := Module.Finite.pi
  letI : Module.Finite ℝ (QMat24 X) := Module.Finite.pi
  have hc : IsCompact (normalizedProductRays24 X) := normalizedProductRays_compactOpen24
  exact compact_convexHull_finiteDim24 (V:=QMat24 X) (S:=normalizedProductRays24 X) hc

def chartSeparableOpen24 (Q₀ : QMat24 X) : Set (DensityChartIdx24 X → ℝ) :=
  densityChartPoint24 Q₀ ⁻¹' traceOneSeparableOpen24 X

lemma densityChart_combo24 (Q₀ : QMat24 X) (x y : DensityChartIdx24 X → ℝ) (a b : ℝ) (h : a+b=1) :
    densityChartPoint24 Q₀ (a • x+b • y) =
      a • densityChartPoint24 Q₀ x + b • densityChartPoint24 Q₀ y := by
  change rawChartInclusion24 (a • x+b • y)+Q₀ =
    a • (rawChartInclusion24 x+Q₀)+b • (rawChartInclusion24 y+Q₀)
  rw [map_add,map_smul,map_smul,smul_add,smul_add]
  have he : a • Q₀+b • Q₀ = Q₀ := by rw [← add_smul,h,one_smul]
  calc
    _ = (a • rawChartInclusion24 x + b • rawChartInclusion24 y) + (a • Q₀+b • Q₀) := by rw [he]
    _ = _ := by abel

lemma chartSeparable_convexOpen24 (Q₀ : QMat24 X) : Convex ℝ (chartSeparableOpen24 Q₀) := by
  intro x hx y hy a b ha hb hab
  change densityChartPoint24 Q₀ (a • x+b • y) ∈ traceOneSeparableOpen24 X
  rw [densityChart_combo24 Q₀ x y a b hab]
  obtain ⟨htX,hsX⟩ := hx
  obtain ⟨htY,hsY⟩ := hy
  exact ⟨by simp [htX,htY,smul_eq_mul,hab],separableCone_convexOpen24 hsX hsY ha hb hab⟩

theorem chartSeparable_closedOpen24 {Q₀ : QMat24 X} (h₀ : Q₀ ∈ normalizedProductRays24 X) :
    IsClosed (chartSeparableOpen24 Q₀) :=
  (traceOneSeparable_compactOpen24 h₀).isClosed.preimage (densityChartPoint_continuous24 Q₀)

theorem chartSeparable_interiorOpen24 {Q₀ : QMat24 X} (h₀ : Q₀ ∈ normalizedProductRays24 X) :
    (interior (chartSeparableOpen24 Q₀)).Nonempty := by
  let W := hermitianTraceZero24 (X:=X)
  let S : Set W := {w | (w : QMat24 X)+Q₀ ∈ normalizedProductRays24 X}
  let g : W →ᵃ[ℝ] QMat24 X := W.subtype.toAffineMap + AffineMap.const ℝ W Q₀
  have hg (w : W) : g w = (w : QMat24 X) + Q₀ := rfl
  have hmap : Set.MapsTo g (convexHull ℝ S) (traceOneSeparableOpen24 X) := by
    rw [traceOneSeparable_eq_convexHullOpen24 h₀]
    intro w hw
    exact (AffineMap.image_convexHull g S ▸ Set.mem_image_of_mem g hw) |>
      (convexHull_mono (by rintro Q ⟨w,hw,rfl⟩; exact hw))
  obtain ⟨w,hw⟩ := normalizedProductRays_relativeInterior24 h₀
  let E := (densityChartLinear24 (X:=X))
  refine ⟨E w, mem_interior.mpr ⟨E.symm ⁻¹' interior (convexHull ℝ S),?_,?_,?_⟩⟩
  · intro x hx
    exact hmap (interior_subset hx)
  · exact isOpen_interior.preimage E.symm.continuous
  · simpa [E] using hw

theorem chartSeparable_mixedInteriorOpen24 {Q₀ : QMat24 X}
    {x r : DensityChartIdx24 X → ℝ} (hx : x ∈ chartSeparableOpen24 Q₀)
    (hr : r ∈ interior (chartSeparableOpen24 Q₀))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    (1-τ) • x + τ • r ∈ interior (chartSeparableOpen24 Q₀) :=
  (chartSeparable_convexOpen24 Q₀).combo_self_interior_mem_interior hx hr
    (sub_nonneg.mpr hτ') hτ (sub_add_cancel 1 τ)

theorem chartSeparable_mixedExteriorOpen24 {Q₀ : QMat24 X}
    (h₀ : Q₀ ∈ normalizedProductRays24 X)
    {x r : DensityChartIdx24 X → ℝ} (hx : x ∉ chartSeparableOpen24 Q₀) :
    ∀ᶠ τ : ℝ in 𝓝 0, (1-τ) • x + τ • r ∉ chartSeparableOpen24 Q₀ := by
  have hc : Continuous fun τ : ℝ => (1-τ) • x + τ • r :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have ht : Filter.Tendsto (fun τ : ℝ => (1-τ) • x + τ • r) (𝓝 0) (𝓝 x) := by
    have hh := hc.continuousAt (x:=0)
    unfold ContinuousAt at hh
    simpa using hh
  have hn : (chartSeparableOpen24 Q₀)ᶜ ∈ 𝓝 x :=
    (chartSeparable_closedOpen24 h₀).isOpen_compl.mem_nhds hx
  exact ht hn

theorem chartSeparable_chooseGenericOpen24 {Q₀ : QMat24 X}
    (h₀ : Q₀ ∈ normalizedProductRays24 X)
    {κ : Type*} [Fintype κ] (p : κ → MvPolynomial (DensityChartIdx24 X) ℝ)
    (hp : ∀ j, ∃ x, MvPolynomial.eval x (p j) ≠ 0) :
    ∃ x ∈ interior (chartSeparableOpen24 Q₀), ∀ j, MvPolynomial.eval x (p j) ≠ 0 :=
  qPolynomial_choose_generic24 p hp isOpen_interior (chartSeparable_interiorOpen24 h₀)

end
end ChenDokovic
#print axioms ChenDokovic.traceOneSeparable_compactOpen24
#print axioms ChenDokovic.chartSeparable_chooseGenericOpen24





namespace ChenDokovic
noncomputable section
open scoped Matrix ComplexOrder BigOperators Matrix.Norms.Elementwise
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

lemma qCutRankOne_psdOpen24 {I : Type*} [Fintype I] (u : I → ℂ) :
    (cutRankOne u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star u

theorem multiSeparable_pt_psdOpen24 (S : Finset P) {M : QMat24 X}
    (h : M ∈ multiSeparableCone24 X) :
    (multiPartialTranspose24 S M).PosSemidef := by
  change M ∈ AddSubmonoid.closure (multiSeparableGenerators24 X) at h
  induction h using AddSubmonoid.closure_induction with
  | mem B hB =>
    rcases hB with ⟨u,c,hc,rfl⟩
    rw [multiPT_smul24,multiPT_productRay24]
    exact (qCutRankOne_psdOpen24 _).smul (α:=ℝ) hc
  | zero =>
    exact Matrix.PosSemidef.zero
  | add A B _ _ hA hB =>
    rw [multiPT_add24]
    exact hA.add hB

lemma multiCutSwap_restrict_inOpen24 (S : Finset P) (x y : FullIdx24 X) :
    (fun i : {i // i ∈ S} => multiCutSwap24 S x y i) = fun i : {i // i ∈ S} => y i := by
  funext i
  simp [multiCutSwap24,i.property]

lemma multiCutSwap_restrict_outOpen24 (S : Finset P) (x y : FullIdx24 X) :
    (fun i : {i // i ∉ S} => multiCutSwap24 S x y i) = fun i : {i // i ∉ S} => x i := by
  funext i
  simp [multiCutSwap24,i.property]

theorem groupedCut_pt_psdOpen24 (S : Finset P) {M : QMat24 X}
    (h : groupedCutCone24 S X M) : (multiPartialTranspose24 S M).PosSemidef := by
  induction h with
  | zero => exact Matrix.PosSemidef.zero
  | add _ _ hA hB =>
    rw [multiPT_add24]
    exact hA.add hB
  | scale r hr _ h =>
    rw [multiPT_smul24]
    exact h.smul (α:=ℝ) hr
  | product u v =>
    have he : multiPartialTranspose24 S (cutRankOne (groupedCutTensor24 S u v)) =
        cutRankOne (groupedCutTensor24 S (fun a => star (u a)) v) := by
      ext x y
      simp only [multiPartialTranspose24,cutRankOne,groupedCutTensor24,
        star_mul,star_star]
      rw [multiCutSwap_restrict_inOpen24 S x y,multiCutSwap_restrict_outOpen24 S x y,
          multiCutSwap_restrict_inOpen24 S y x,multiCutSwap_restrict_outOpen24 S y x]
      ring
    rw [he]
    exact qCutRankOne_psdOpen24 _

theorem multiPT_oneOpen24 (S : Finset P) :
    multiPartialTranspose24 S (1:QMat24 X) = 1 := by
  ext x y
  have he : multiCutSwap24 S x y = multiCutSwap24 S y x ↔ x=y := by
    constructor
    · intro h
      funext i
      have h' := congrFun h i
      by_cases hi : i ∈ S
      · simpa [multiCutSwap24,hi] using h'.symm
      · simpa [multiCutSwap24,hi] using h'
    · rintro rfl
      rfl
  simp [multiPartialTranspose24,Matrix.one_apply,he]

end
end ChenDokovic

namespace ChenDokovic

noncomputable section
open Polynomial Filter
open scoped Topology

abbrev CDMixedArcPoly24 := Polynomial CDArcPoly24

def cdMixedArcEval24 (u s τ : ℝ) : CDMixedArcPoly24 →+* ℝ :=
  Polynomial.eval₂RingHom (cdArcEval24 u s) τ

def cdMixedArcLead24 (P : CDMixedArcPoly24) : CDArcPoly24 :=
  P.coeff P.natTrailingDegree

theorem cdMixedArcLead24_ne {P : CDMixedArcPoly24} (hP : P ≠ 0) :
    cdMixedArcLead24 P ≠ 0 := by
  obtain ⟨Q,_,hQ,hQ0⟩ := splitLowest P hP
  rw [trailingCoeff] at hQ
  rw [cdMixedArcLead24,← hQ]
  exact hQ0

theorem cdMixedArcLead24_sign {P : CDMixedArcPoly24} (hP : P ≠ 0)
    (u s : ℝ) (hLead : cdArcEval24 u s (cdMixedArcLead24 P) ≠ 0) :
    ∀ᶠ τ in 𝓝 (0:ℝ), τ ≠ 0 →
      0 < cdMixedArcEval24 u s τ P *
        (τ ^ P.natTrailingDegree * cdArcEval24 u s (cdMixedArcLead24 P)) := by
  obtain ⟨Q,hPQ,hQ,_⟩ := splitLowest P hP
  let q := Q.map (cdArcEval24 u s)
  have hc : q.coeff 0 = cdArcEval24 u s (cdMixedArcLead24 P) := by
    simp [q,hQ,cdMixedArcLead24,trailingCoeff]
  have he (τ : ℝ) : cdMixedArcEval24 u s τ P = τ^P.natTrailingDegree*q.eval τ := by
    conv_lhs => rw [hPQ]
    simp [q,cdMixedArcEval24,Polynomial.eval_map]
  filter_upwards [signOfQuotient q (by rwa [hc])] with τ ht ht0
  rw [he,←hc]
  calc
    0 < (τ^P.natTrailingDegree)^2*(q.eval τ*q.coeff 0) :=
      mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ ht0)) ht
    _ = _ := by ring

lemma exists_small_positive24 {p : ℝ → Prop} (h : ∀ᶠ τ in 𝓝 (0:ℝ), p τ) :
    ∃ τ > 0, p τ := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2,by linarith,hb ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<ε/2)]
  linarith

lemma exists_small_both24 {p : ℝ → Prop} (h : ∀ᶠ τ in 𝓝 (0:ℝ), p τ) :
    ∃ τ > 0, p τ ∧ p (-τ) := by
  have hd : ContinuousAt (fun τ : ℝ => -τ) 0 := continuous_neg.continuousAt
  have hh : ∀ᶠ τ in 𝓝 (0:ℝ), p (-τ) := hd (by simpa using h)
  exact exists_small_positive24 (h.and hh)

theorem cdMixedArcLead_positive_of_nonnegative {P : CDMixedArcPoly24} (hP : P ≠ 0)
    {D : ℝ} (hD : 0 < D) {f : ℝ → ℝ} (u s : ℝ)
    (hEval : ∀ τ, cdMixedArcEval24 u s τ P = D*f τ)
    (hLead : cdArcEval24 u s (cdMixedArcLead24 P) ≠ 0)
    (hNonneg : ∀ᶠ τ in 𝓝 (0:ℝ), 0 < τ → 0 ≤ f τ) :
    0 < cdArcEval24 u s (cdMixedArcLead24 P) := by
  obtain ⟨τ,hτ,hSign,hPos⟩ := exists_small_positive24
    ((cdMixedArcLead24_sign hP u s hLead).and hNonneg)
  have hh := hSign hτ.ne'
  rw [hEval] at hh
  have ht : 0 ≤ D*f τ := mul_nonneg hD.le (hPos hτ)
  have hprod : 0 < τ ^ P.natTrailingDegree * cdArcEval24 u s (cdMixedArcLead24 P) :=
    (mul_pos_iff.mp hh).resolve_right (fun h => not_lt_of_ge ht h.1) |>.2
  exact (mul_pos_iff.mp hprod).resolve_right (fun h => not_lt_of_ge (pow_pos hτ _).le h.1) |>.2

/-- Strict signs persist across the bad side after genuine positive mixing.
The two windows may be arbitrarily close to the reference crossing. The
auxiliary predicate G supplies any other eventual geometric restriction on
the selected offset; no sign of a test is assumed on the bad side. -/
theorem strictMixedArcTests24 {ι : Type*} [Finite ι]
    (D : ι → ℝ[X]) (P : ι → CDMixedArcPoly24)
    (hD : ∀ j u, 0 < (D j).eval u) (hP : ∀ j, P j ≠ 0)
    (f : ι → ℝ → ℝ → ℝ → ℝ)
    (hEval : ∀ j u s τ, cdMixedArcEval24 u s τ (P j) = (D j).eval u * f j u s τ)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hleft : ∀ u ∈ Set.Ioo a b, ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ τ in 𝓝 (0:ℝ),
      0 < τ → ∀ j, 0 ≤ f j u s τ)
    (hright : ∀ u ∈ Set.Ioo c d, ∀ᶠ s in 𝓝 (0:ℝ), s < 0 →
      ∀ᶠ τ in 𝓝 (0:ℝ), 0 < τ → ∀ j, 0 ≤ f j u s τ)
    (G : ℝ → ℝ → Prop) (hG : ∀ u ∈ Set.Ioo c d, ∀ᶠ s in 𝓝 (0:ℝ), G u s) :
    ∃ u ∈ Set.Ioo c d, ∃ s > 0, G u s ∧
      ∀ᶠ τ in 𝓝 (0:ℝ), 0 < τ → ∀ j, 0 < f j u s τ := by
  classical
  let Q (j : ι) := cdMixedArcLead24 (P j)
  let A (j : ι) := cdArcLead24 (Q j)
  have hQ j : Q j ≠ 0 := cdMixedArcLead24_ne (hP j)
  have hA j : A j ≠ 0 := cdArcLead24_ne (Q j)
  have hs (u : ℝ) (hu : ∀ j, (A j).eval u ≠ 0) :
      ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → ∀ j,
      0 < cdArcEval24 u s (Q j) * (s^(Q j).natTrailingDegree*(A j).eval u) := by
    have h := Filter.eventually_all.2 (fun j => cdArcLead24_sign (Q j) u (hQ j) (hu j))
    exact h.mono (fun s hs hn j => hs j hn)
  have hlead (u s : ℝ) (hS : ∀ j, cdArcEval24 u s (Q j) ≠ 0)
      (hF : ∀ᶠ τ in 𝓝 (0:ℝ), 0 < τ → ∀ j, 0 ≤ f j u s τ) :
      ∀ j, 0 < cdArcEval24 u s (Q j) := by
    intro j
    apply cdMixedArcLead_positive_of_nonnegative (hP j) (hD j u) _ _ (hEval j u s) (hS j)
    exact hF.mono (fun _ ht hτ => ht hτ j)
  obtain ⟨u,hu,huroot⟩ := avoid_all_roots A hA hab
  obtain ⟨x,hx,hpos,hneg⟩ := exists_small_both24
    ((hs u huroot).and (hleft u hu))
  have hp (j : ι) := hpos.1 hx.ne' j
  have hn (j : ι) := hneg.1 (neg_ne_zero.mpr hx.ne') j
  have hpl := hlead u x (fun j => left_ne_zero_of_mul (hp j).ne') hpos.2
  have hnl := hlead u (-x) (fun j => left_ne_zero_of_mul (hn j).ne') hneg.2
  have hEven (j : ι) : Even (Q j).natTrailingDegree := by
    have hpos' := (mul_pos_iff.mp (hp j)).resolve_right (fun h => not_lt_of_ge (hpl j).le h.1) |>.2
    have hneg' := (mul_pos_iff.mp (hn j)).resolve_right (fun h => not_lt_of_ge (hnl j).le h.1) |>.2
    have hApos : 0 < (A j).eval u := (mul_pos_iff.mp hpos').resolve_right
      (fun h => not_lt_of_ge (pow_pos hx _).le h.1) |>.2
    rcases Nat.even_or_odd (Q j).natTrailingDegree with h|h
    · exact h
    · rw [h.neg_pow] at hneg'
      exact False.elim (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_pos hx _).le) hApos.le) hneg')
  obtain ⟨v,hv,hvroot⟩ := avoid_all_roots A hA hcd
  obtain ⟨s,hs_pos,hs1,hs2⟩ := exists_small_both24
    (((hs v hvroot).and (hright v hv)).and (hG v hv))
  have hsneg : -s < 0 := neg_neg_of_pos hs_pos
  have hSneg (j : ι) := hs2.1.1 hsneg.ne j
  have hlneg := hlead v (-s) (fun j => left_ne_zero_of_mul (hSneg j).ne') (hs2.1.2 hsneg)
  have hApos (j : ι) : 0 < (A j).eval v := by
    have hh := (mul_pos_iff.mp (hSneg j)).resolve_right (fun h => not_lt_of_ge (hlneg j).le h.1) |>.2
    rw [(hEven j).neg_pow] at hh
    exact (mul_pos_iff.mp hh).resolve_right (fun h => not_lt_of_ge (pow_pos hs_pos _).le h.1) |>.2
  have hlpos (j : ι) : 0 < cdArcEval24 v s (Q j) := by
    have hh := hs1.1.1 hs_pos.ne' j
    exact (mul_pos_iff.mp hh).resolve_right
      (fun h => not_lt_of_ge (mul_pos (pow_pos hs_pos _) (hApos j)).le h.2) |>.1
  refine ⟨v,hv,s,hs_pos,hs1.2,?_⟩
  have ht := Filter.eventually_all.2 (fun j => cdMixedArcLead24_sign (hP j) v s (hlpos j).ne')
  filter_upwards [ht] with τ hτ hτpos j
  have hy := hτ j hτpos.ne'
  rw [hEval] at hy
  have hDf := (mul_pos_iff.mp hy).resolve_right
    (fun h => not_lt_of_ge (mul_pos (pow_pos hτpos _) (hlpos j)).le h.2) |>.1
  exact (mul_pos_iff.mp hDf).resolve_right (fun h => not_lt_of_ge (hD j v).le h.1) |>.2


def qMixedPlane24 (R : Matrix QPlane24 QPlane24 ℂ) (u s τ : ℝ) :
    Matrix QPlane24 QPlane24 ℂ :=
  ((1-τ:ℝ):ℂ) • qPlaneState24 (cdArcA24 u) (cdArcB24 u+s) + (τ:ℂ) • R

def CDMixedArcRat24 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (D : ℝ[X]) (P : CDMixedArcPoly24),
    (∀ u, 0 < D.eval u) ∧ ∀ u s τ, cdMixedArcEval24 u s τ P = D.eval u * f u s τ

lemma cdMixedArcRat_const24 (r : ℝ) : CDMixedArcRat24 (fun _ _ _ => r) := by
  refine ⟨1,C (C (C r)),by simp,?_⟩
  intro u s τ
  simp [cdMixedArcEval24,cdArcEval24]

lemma cdMixedArcRat_add24 {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : CDMixedArcRat24 f) (hg : CDMixedArcRat24 g) :
    CDMixedArcRat24 (fun u s τ => f u s τ + g u s τ) := by
  obtain ⟨D,P,hD,hP⟩ := hf
  obtain ⟨E,Q,hE,hQ⟩ := hg
  refine ⟨D*E,C (C E)*P+C (C D)*Q,fun u => by simpa using mul_pos (hD u) (hE u),?_⟩
  intro u s τ
  have hc (B : ℝ[X]) : cdMixedArcEval24 u s τ (C (C B)) = B.eval u := by
    simp [cdMixedArcEval24,cdArcEval24]
  simp only [map_mul,map_add,eval_mul,hP,hQ,hc]
  ring

lemma cdMixedArcRat_mul24 {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : CDMixedArcRat24 f) (hg : CDMixedArcRat24 g) :
    CDMixedArcRat24 (fun u s τ => f u s τ * g u s τ) := by
  obtain ⟨D,P,hD,hP⟩ := hf
  obtain ⟨E,Q,hE,hQ⟩ := hg
  refine ⟨D*E,P*Q,fun u => by simpa using mul_pos (hD u) (hE u),?_⟩
  intro u s τ
  simp only [map_mul,eval_mul,hP,hQ]
  ring

lemma cdMixedArcRat_entry24 (R : Matrix QPlane24 QPlane24 ℂ)
    (p : MultipartiteEntryIndex24 QPlane24) :
    CDMixedArcRat24 (fun u s τ => multiEntryCoord24 (qMixedPlane24 R u s τ) p) := by
  obtain ⟨D,P,hD,hP⟩ := cdArcRat_planeEntry24 p
  let a := multiEntryCoord24 R p
  refine ⟨D,C P*(1-X)+C (C D * C (C a))*X,hD,?_⟩
  intro u s τ
  have hC (T : CDArcPoly24) : cdMixedArcEval24 u s τ (C T) = cdArcEval24 u s T := by
    simp [cdMixedArcEval24]
  have hX : cdMixedArcEval24 u s τ X = τ := by simp [cdMixedArcEval24]
  have hD' : cdArcEval24 u s (C D) = D.eval u := by simp [cdArcEval24]
  have ha : cdArcEval24 u s (C (C a)) = a := by simp [cdArcEval24]
  have h1 : cdMixedArcEval24 u s τ (1-X) = 1-τ := by
    simp [cdMixedArcEval24]
  simp only [map_add,map_mul,h1,hC,hX,hD',ha,hP]
  have he :
      multiEntryCoord24 (qMixedPlane24 R u s τ) p =
      (1-τ)*multiEntryCoord24 (qPlaneState24 (cdArcA24 u) (cdArcB24 u+s)) p + τ*a := by
    obtain ⟨b,x,y⟩ := p
    cases b <;> simp [qMixedPlane24,multiEntryCoord24,a,Matrix.smul_apply,Complex.mul_re,Complex.mul_im]
  rw [he]
  ring

theorem cdMixedArcRat_poly24 (R : Matrix QPlane24 QPlane24 ℂ)
    (p : MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ) :
    CDMixedArcRat24 (fun u s τ => MvPolynomial.eval (multiEntryCoord24 (qMixedPlane24 R u s τ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using cdMixedArcRat_const24 r
  | add x y hx hy => simpa only [map_add] using cdMixedArcRat_add24 hx hy
  | mul_X x j hx => simpa only [map_mul,MvPolynomial.eval_X] using
      cdMixedArcRat_mul24 hx (cdMixedArcRat_entry24 R j)

theorem qMixedPlane_one24 (R : Matrix QPlane24 QPlane24 ℂ) (u s : ℝ) :
    qMixedPlane24 R u s 1 = R := by simp [qMixedPlane24]

/-- Substituting τ=1 is the reason that an actual nonzero value at the chosen
physical reference state gives a nonzero nested numerator. -/
theorem cdMixedArcRat_poly_nonzero24 (R : Matrix QPlane24 QPlane24 ℂ)
    (p : MvPolynomial (MultipartiteEntryIndex24 QPlane24) ℝ)
    (h : MvPolynomial.eval (multiEntryCoord24 R) p ≠ 0) :
    ∃ (D : ℝ[X]) (P : CDMixedArcPoly24),
      (∀ u, 0 < D.eval u) ∧ P ≠ 0 ∧ ∀ u s τ,
      cdMixedArcEval24 u s τ P = D.eval u *
        MvPolynomial.eval (multiEntryCoord24 (qMixedPlane24 R u s τ)) p := by
  obtain ⟨D,P,hD,hP⟩ := cdMixedArcRat_poly24 R p
  refine ⟨D,P,hD,?_ ,hP⟩
  intro h0
  have hh := hP 0 0 1
  dsimp only at hh
  rw [h0,map_zero,qMixedPlane_one24] at hh
  exact h ((mul_eq_zero.mp hh.symm).resolve_left (hD 0).ne')



end
end ChenDokovic


namespace ChenDokovic
noncomputable section
open scoped Matrix Topology ComplexOrder
open Filter
def qCrossCenter24 : ℝ := Real.sqrt 2 - 1

lemma qCrossCenter_interval24 : qCrossCenter24 ∈ Set.Ioo (0:ℝ) 1 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  exact ⟨by unfold qCrossCenter24; nlinarith,by unfold qCrossCenter24; nlinarith⟩

lemma qCrossCenter_sq24 : cdArcA24 qCrossCenter24 ^ 2 = 1/2 := by
  unfold cdArcA24 qCrossCenter24
  have hpos : 0 < 1 + (Real.sqrt 2 - 1)^2 := by positivity
  field_simp [hpos.ne']
  have hS : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hS,congrArg (fun x : ℝ => Real.sqrt 2*x) hS,
    congrArg (fun x : ℝ => (Real.sqrt 2)^2*x) hS]

lemma qCrossCenter_strictMonoA24 : StrictMonoOn cdArcA24 (Set.Icc (0:ℝ) 1) := by
  intro u hu v hv huv
  have hdu : 0 < 1 + u^2 := by positivity
  have hdv : 0 < 1 + v^2 := by positivity
  have hu' : u < 1 := huv.trans_le hv.2
  have hav : u*v < 1 := by
    calc
      u*v ≤ u*1 := mul_le_mul_of_nonneg_left hv.2 hu.1
      _ < 1 := by simpa using hu'
  unfold cdArcA24
  apply (div_lt_div_iff₀ hdu hdv).2
  nlinarith [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hav)]

theorem qCrossCenter_left24 (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) qCrossCenter24) :
    ∀ᶠ s in 𝓝 (0:ℝ), qPlaneState24 (cdArcA24 u) (cdArcB24 u+s) ∈
      multiSeparableCone24 (fun _ : Fin 3 => Bool) := by
  have hu1 := hu.2.trans qCrossCenter_interval24.2
  have hApos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cdArcA24 t := by unfold cdArcA24; positivity
  have ha' := qCrossCenter_strictMonoA24 ⟨hu.1.le,hu1.le⟩
    ⟨qCrossCenter_interval24.1.le,qCrossCenter_interval24.2.le⟩ hu.2
  have ha : (cdArcA24 u)^2 < 1/2 := by
    rw [← qCrossCenter_sq24]
    exact (sq_lt_sq₀ (hApos u hu.1.le) (hApos _ qCrossCenter_interval24.1.le)).2 ha'
  have hb1 := cdArcB24_lt_one_of_off_center u hu.1 hu1 ha.ne
  have hb0 := cdArcB24_pos u hu.1 hu1
  have h1 : ∀ᶠ s in 𝓝 (0:ℝ), cdArcB24 u+s < 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using hb1)
  have h2 : ∀ᶠ s in 𝓝 (0:ℝ), -1 < cdArcB24 u+s :=
    continuousAt_const.eventually_lt (continuous_const.add continuous_id).continuousAt (by simpa using (show -1<cdArcB24 u by linarith))
  filter_upwards [h1,h2] with s hs hs'
  apply (qPlaneState24_cone_iff _ _).2
  refine ⟨1/2,by norm_num,by norm_num,ha.le,?_⟩
  have hsq : (cdArcB24 u+s)^2 ≤ 1 := by
    have hp := mul_nonneg (sub_nonneg.mpr hs.le) (show 0≤1+(cdArcB24 u+s) by linarith)
    nlinarith
  linarith only [hsq]

theorem qCrossCenter_right24 (u : ℝ) (hu : u ∈ Set.Ioo qCrossCenter24 1) :
    ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 →
      (qPlaneState24 (cdArcA24 u) (cdArcB24 u+s) ∈ multiSeparableCone24 (fun _ : Fin 3 => Bool) ↔ s<0) := by
  let a := cdArcA24 u
  let b := cdArcB24 u
  have hu0 := qCrossCenter_interval24.1.trans hu.1
  have hb : 0<b := cdArcB24_pos u hu0 hu.2
  have hApos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cdArcA24 t := by unfold cdArcA24; positivity
  have ha' := qCrossCenter_strictMonoA24 ⟨qCrossCenter_interval24.1.le,qCrossCenter_interval24.2.le⟩
    ⟨hu0.le,hu.2.le⟩ hu.1
  have ha : 1/2<a^2 := by
    rw [← qCrossCenter_sq24]
    exact (sq_lt_sq₀ (hApos _ qCrossCenter_interval24.1.le) (hApos _ hu0.le)).2 ha'
  have ha1 : a^2<1 := cdArcA24_sq_lt_one u hu0 hu.2
  have hbi : b^2=4*a^2*(1-a^2) := cdArcB24_identity u
  have h : ∀ᶠ s in 𝓝 (0:ℝ), 0<b+s :=
    continuousAt_const.eventually_lt (continuous_const.add continuous_id).continuousAt (by simpa using hb)
  filter_upwards [h] with s hbs hne
  rw [qPlaneState24_cone_iff]
  change (∃ C : ℝ, 0≤C ∧ C≤1 ∧ a^2≤C ∧ (b+s)^2≤4*C*(1-C)) ↔ s<0
  constructor
  · rintro ⟨C,hC0,hC1,hCa,hCb⟩
    by_contra! hs
    have hs' : 0<s := lt_of_le_of_ne hs (Ne.symm hne)
    have hp := mul_nonneg (sub_nonneg.mpr hCa) (show 0≤C+a^2-1 by linarith)
    have hsq := (sq_lt_sq₀ hb.le hbs.le).2 (show b<b+s by linarith)
    nlinarith
  · intro hs
    refine ⟨a^2,sq_nonneg _,ha1.le,le_rfl,?_⟩
    rw [← hbi]
    exact (sq_le_sq₀ hbs.le hb.le).2 (by linarith)

end
end ChenDokovic
#print axioms ChenDokovic.qCrossCenter_left24
#print axioms ChenDokovic.qCrossCenter_right24


namespace ChenDokovic
noncomputable section
open scoped Matrix ComplexOrder BigOperators Matrix.Norms.Elementwise Topology
open Filter
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P → Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

def chartGroupedOpen24 (Q₀ : QMat24 X) (S : Finset P) : Set (DensityChartIdx24 X → ℝ) :=
  {x | groupedCutCone24 S X (densityChartPoint24 Q₀ x)}

lemma chartGrouped_convexOpen24 (Q₀ : QMat24 X) (S : Finset P) :
    Convex ℝ (chartGroupedOpen24 Q₀ S) := by
  intro x hx y hy a b ha hb hab
  change groupedCutCone24 S X (densityChartPoint24 Q₀ (a • x+b • y))
  rw [densityChart_combo24 Q₀ x y a b hab]
  exact groupedCutCone24.add (groupedCutCone24.scale a ha hx)
    (groupedCutCone24.scale b hb hy)

lemma chartSep_subset_groupedOpen24 {Q₀ : QMat24 X} (S : Finset P) :
    chartSeparableOpen24 Q₀ ⊆ chartGroupedOpen24 Q₀ S :=
  fun _ h => groupedCutCone24_full h.2

def normalizedIdentityOpen24 : QMat24 X := (realTrace24 (1:QMat24 X))⁻¹ • 1

lemma realTrace_one_posOpen24 : 0 < realTrace24 (1:QMat24 X) := by
  unfold realTrace24
  rw [LinearMap.comp_apply,Matrix.traceLinearMap_apply]
  simp only [Complex.reLm_coe]
  unfold Matrix.trace
  simp only [Complex.re_sum,Matrix.diag_apply,Matrix.one_apply_eq,Complex.one_re]
  apply Finset.sum_pos (fun _ _ => zero_lt_one)
  letI : DecidableEq P := Classical.decEq P
  exact Finset.univ_nonempty

lemma normalizedIdentityOpen_trace24 : realTrace24 (normalizedIdentityOpen24 (X:=X)) = 1 := by
  rw [normalizedIdentityOpen24,map_smul,smul_eq_mul,inv_mul_cancel₀ realTrace_one_posOpen24.ne']

lemma normalizedIdentityOpen_herm24 : (normalizedIdentityOpen24 (X:=X)).IsHermitian := by
  unfold normalizedIdentityOpen24 Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_one]

lemma normalizedIdentityOpen_pt_pos24 (S : Finset P) :
    (multiPartialTranspose24 S (normalizedIdentityOpen24 (X:=X))).PosDef := by
  let r : ℝ := (realTrace24 (1:QMat24 X))⁻¹
  change (multiPartialTranspose24 S ((r:ℂ) • (1:QMat24 X))).PosDef
  rw [multiPT_smul24,multiPT_oneOpen24]
  have hR : 0 < r := inv_pos.mpr realTrace_one_posOpen24
  exact Matrix.PosDef.one.smul (α:=ℝ) hR

theorem chartGroupedInterior_strictOpen24 {Q₀ : QMat24 X}
    (h₀ : Q₀.IsHermitian) (ht : realTrace24 Q₀ = 1)
    (S : Finset P) {x : DensityChartIdx24 X → ℝ} (hx : x ∈ interior (chartGroupedOpen24 Q₀ S)) :
    (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  have hI : normalizedIdentityOpen24 (X:=X) ∈ Set.range (densityChartPoint24 Q₀) := by
    rw [densityChartPoint_image24 h₀ ht]
    exact ⟨normalizedIdentityOpen_herm24,normalizedIdentityOpen_trace24⟩
  obtain ⟨z,hz⟩ := hI
  let f (t : ℝ) := (1+t) • x + (-t) • z
  have hf : Continuous f := ((continuous_const.add continuous_id).smul continuous_const).add
    (continuous_neg.smul continuous_const)
  have hfx : f 0 = x := by simp [f]
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ chartGroupedOpen24 Q₀ S := by
    have hnh : chartGroupedOpen24 Q₀ S ∈ 𝓝 (f 0) := by rwa [hfx,← mem_interior_iff_mem_nhds]
    exact hf.continuousAt.preimage_mem_nhds hnh
  obtain ⟨t,htpos,hft⟩ := exists_small_positive24 hn
  have hp := groupedCut_pt_psdOpen24 S hft
  let a := 1/(1+t)
  let b := t/(1+t)
  have hab : a+b=1 := by
    dsimp [a,b]
    have H : 1+t ≠ 0 := by positivity
    field_simp
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hex : a • f t + b • z = x := by
    have ha' : a*(1+t)=1 := by dsimp [a]; field_simp
    have hb' : a*(-t)+b=0 := by dsimp [a,b]; ring
    simp only [f,smul_add,smul_smul,ha',one_smul,add_assoc,← add_smul,hb',zero_smul,add_zero]
  rw [← hex,densityChart_combo24 Q₀ _ _ a b hab]
  change (multiPartialTranspose24 S (((a:ℂ) • densityChartPoint24 Q₀ (f t)) +
    ((b:ℂ) • densityChartPoint24 Q₀ z))).PosDef
  rw [multiPT_add24,multiPT_smul24,multiPT_smul24,hz]
  exact Matrix.PosDef.posSemidef_add (hp.smul (α:=ℝ) ha)
    ((normalizedIdentityOpen_pt_pos24 S).smul (α:=ℝ) hb)
end
end ChenDokovic


namespace ChenDokovic
open scoped Matrix BigOperators Topology
open Polynomial
noncomputable section

abbrev ProbeMat24 := Matrix QPlane24 QPlane24 ℂ

lemma qPlane_linear_coordinatesOpen24 (a b : ℝ) :
    qPlaneState24 a b = qPlaneState24 0 0 + a • (qPlaneState24 1 0 - qPlaneState24 0 0) +
      b • (qPlaneState24 0 1 - qPlaneState24 0 0) := by
  ext x y
  unfold qPlaneState24 qXState24
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
  by_cases hxy : x=y
  · simp [hxy]
  · simp only [if_neg hxy]
    by_cases hc : y=qComplement24 x
    · simp only [if_pos hc]
      generalize qPairIndex24 x = j
      fin_cases j <;> norm_num <;> ring
    · simp [hc]

lemma qMixedArc_liftOpen24 {f : ℝ → ℝ → ℝ} (h : CDArcRat24 f) :
    CDMixedArcRat24 (fun t s _ => f t s) := by
  obtain ⟨D,P,hD,hP⟩ := h
  exact ⟨D,C P,hD,fun u s τ => by simpa [cdMixedArcEval24] using hP u s⟩

lemma qMixedArc_tauOpen24 : CDMixedArcRat24 (fun _ _ τ => τ) := by
  exact ⟨1,X,by simp,by simp [cdMixedArcEval24]⟩

lemma qMixedArc_one_sub_tauOpen24 : CDMixedArcRat24 (fun _ _ τ => 1-τ) := by
  exact ⟨1,1-X,by simp,by simp [cdMixedArcEval24]⟩

theorem qMixedArc_linear_coordOpen24 (l : ProbeMat24 →ₗ[ℝ] ℝ) (r : ℝ) :
    CDMixedArcRat24 (fun t s τ =>
      (1-τ)*l (qPlaneState24 (cdArcA24 t) (cdArcB24 t+s)) + τ*r) := by
  have hA := qMixedArc_liftOpen24 cdArcRat_A24
  have hB := qMixedArc_liftOpen24 cdArcRat_Badd24
  have hCc := cdMixedArcRat_const24 (l (qPlaneState24 0 0))
  have hCa := cdMixedArcRat_const24 (l (qPlaneState24 1 0 - qPlaneState24 0 0))
  have hCb := cdMixedArcRat_const24 (l (qPlaneState24 0 1 - qPlaneState24 0 0))
  have hc := cdMixedArcRat_add24 (cdMixedArcRat_add24 hCc (cdMixedArcRat_mul24 hA hCa))
    (cdMixedArcRat_mul24 hB hCb)
  have hz := cdMixedArcRat_add24 (cdMixedArcRat_mul24 qMixedArc_one_sub_tauOpen24 hc)
    (cdMixedArcRat_mul24 qMixedArc_tauOpen24 (cdMixedArcRat_const24 r))
  have he (t s : ℝ) : l (qPlaneState24 (cdArcA24 t) (cdArcB24 t+s)) =
      l (qPlaneState24 0 0) + cdArcA24 t*l (qPlaneState24 1 0 - qPlaneState24 0 0) +
        (cdArcB24 t+s)*l (qPlaneState24 0 1 - qPlaneState24 0 0) := by
    nth_rewrite 1 [qPlane_linear_coordinatesOpen24]
    simp only [map_add,map_smul,smul_eq_mul]
  simpa only [he] using hz

theorem qMixedArc_linear_poly_nonzeroOpen24 {ι : Type*}
    (l : ι → ProbeMat24 →ₗ[ℝ] ℝ) (r : ι → ℝ) (p : MvPolynomial ι ℝ)
    (hp : MvPolynomial.eval r p ≠ 0) :
    ∃ (D : ℝ[X]) (Q : CDMixedArcPoly24),
      (∀ u, 0 < D.eval u) ∧ Q ≠ 0 ∧ ∀ u s τ,
      cdMixedArcEval24 u s τ Q = D.eval u *
        MvPolynomial.eval (fun i => (1-τ)*l i (qPlaneState24 (cdArcA24 u) (cdArcB24 u+s)) + τ*r i) p := by
  let F u s τ i := (1-τ)*l i (qPlaneState24 (cdArcA24 u) (cdArcB24 u+s)) + τ*r i
  have hf : CDMixedArcRat24 (fun u s τ => MvPolynomial.eval (F u s τ) p) := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simpa using cdMixedArcRat_const24 a
    | add x y hX hY => simpa only [map_add] using cdMixedArcRat_add24 hX hY
    | mul_X x i hX =>
      simpa only [map_mul,MvPolynomial.eval_X] using
        cdMixedArcRat_mul24 hX (qMixedArc_linear_coordOpen24 (l i) (r i))
  obtain ⟨D,Q,hD,hQ⟩ := hf
  refine ⟨D,Q,hD,?_ ,hQ⟩
  intro hz
  have hh := hQ 0 0 1
  rw [hz,map_zero] at hh
  have he : F 0 0 1 = r := by funext i; simp [F]
  dsimp only at hh
  rw [he] at hh
  exact hp ((mul_eq_zero.mp hh.symm).resolve_left (hD 0).ne')

end
end ChenDokovic

#print axioms ChenDokovic.chartGroupedInterior_strictOpen24
#print axioms ChenDokovic.qMixedArc_linear_poly_nonzeroOpen24
