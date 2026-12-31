import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Basic


namespace RKPartAHistory
open Module
open Polynomial MeasureTheory Set Filter
open scoped BigOperators Matrix Interval
noncomputable section
variable {s : ℕ}

def monomialFromCoefficients (v : Fin s → ℝ) : ℝ[X] :=
  ∑ i,C (v i) * X^i.val

theorem monomialFromCoefficients_coeff (v : Fin s → ℝ) (i : Fin s) :
    (monomialFromCoefficients v).coeff i.val = v i := by
  classical
  unfold monomialFromCoefficients
  rw [finset_sum_coeff,Finset.sum_eq_single i]
  · simp [coeff_C_mul_X_pow]
  · intro j _ hji
    have he : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [coeff_C_mul_X_pow,he,Ne.symm he]
  · simp

theorem monomialFromCoefficients_ne_zero (v : Fin s → ℝ) (hv : v≠0) :
    monomialFromCoefficients v≠0 := by
  intro h
  apply hv
  funext i
  simpa [h] using (monomialFromCoefficients_coeff v i).symm

theorem weighted_polynomial_square_moment_pos
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x∈Icc (0:ℝ) 1, 0≤w x)
    (hwp : ∀ x∈Ioo (0:ℝ) 1, 0<w x) (p : ℝ[X]) (hp : p≠0) :
    0 < ∫ x in (0:ℝ)..1, w x*(p.eval x)^2 := by
  let g (x : ℝ) := w x*(p.eval x)^2
  have hg : Continuous g := hw.mul (p.continuous.pow 2)
  have hgi := hg.intervalIntegrable (μ:=volume) 0 1
  have hae : 0 ≤ᵐ[volume.restrict (uIoc (0:ℝ) 1)] g := by
    rw [uIoc_of_le zero_le_one,EventuallyLE,ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx =>
      mul_nonneg (hw0 x ⟨hx.1.le,hx.2⟩) (sq_nonneg _)
  have hne : ∃ x∈Ioo (0:ℝ) 1, p.eval x≠0 := by
    by_contra! h
    have hsub : Ioo (0:ℝ) 1 ⊆ {x | p.IsRoot x} := fun x hx => h x hx
    exact (Set.Ioo_infinite (zero_lt_one : (0:ℝ)<1)) ((finite_setOf_isRoot hp).subset hsub)
  obtain ⟨x,hx,hpx⟩ := hne
  have hu : (Function.support g ∩ Ioo (0:ℝ) 1).Nonempty :=
    ⟨x,ne_of_gt (mul_pos (hwp x hx) (sq_pos_of_ne_zero hpx)),hx⟩
  have hm := (hg.isOpen_support.inter isOpen_Ioo).measure_pos volume hu
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hae hgi).2
    ⟨zero_lt_one,hm.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))⟩

def weightedMomentMatrix (w : ℝ → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j => ∫ x in (0:ℝ)..1, w x*x^(i.val+j.val)

theorem weightedMomentMatrix_posDef
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x∈Icc (0:ℝ) 1, 0≤w x)
    (hwp : ∀ x∈Ioo (0:ℝ) 1, 0<w x) :
    (weightedMomentMatrix (s:=s) w).PosDef := by
  classical
  refine ⟨?_,?_⟩
  · ext i j
    simp [weightedMomentMatrix,Matrix.conjTranspose_apply,Nat.add_comm]
  · intro v hv
    let p := monomialFromCoefficients v
    have hq : 0 < ∫ x in (0:ℝ)..1, w x*(p.eval x)^2 :=
      weighted_polynomial_square_moment_pos w hw hw0 hwp p (monomialFromCoefficients_ne_zero v hv)
    have hi (i j : Fin s) :
        IntervalIntegrable (fun x : ℝ => v i*(v j*(w x*x^(i.val+j.val)))) volume 0 1 :=
      (continuous_const.mul (continuous_const.mul (hw.mul (continuous_id.pow _)))).intervalIntegrable _ _
    have hj (i : Fin s) :
        IntervalIntegrable (fun x : ℝ => ∑ j,v i*(v j*(w x*x^(i.val+j.val)))) volume 0 1 :=
      by
        have hh := IntervalIntegrable.sum Finset.univ (fun j (_ : j∈Finset.univ) => hi i j)
        have heq : (∑ j : Fin s, fun x : ℝ => v i*(v j*(w x*x^(i.val+j.val)))) =
            (fun x : ℝ => ∑ j : Fin s,v i*(v j*(w x*x^(i.val+j.val)))) := by
          funext x
          rw [Finset.sum_apply]
        rwa [heq] at hh
    have he :
        (∫ x in (0:ℝ)..1, w x*(p.eval x)^2) =
        ∫ x in (0:ℝ)..1, ∑ i, ∑ j,v i*(v j*(w x*x^(i.val+j.val))) := by
      congr 1
      funext x
      simp only [p,monomialFromCoefficients,Polynomial.eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
      rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    rw [he,intervalIntegral.integral_finset_sum (fun i _ => hj i)] at hq
    simp_rw [intervalIntegral.integral_finset_sum (fun j _ => hi _ j),
      intervalIntegral.integral_const_mul] at hq
    simp only [Matrix.mulVec,dotProduct,star_trivial,weightedMomentMatrix,Finset.mul_sum] 
    have heq : (∑ i, ∑ j, v i*((∫ x in (0:ℝ)..1, w x*x^(i.val+j.val))*v j)) =
        ∑ i, ∑ j,v i*(v j*(∫ x in (0:ℝ)..1,w x*x^(i.val+j.val))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact hq

end
end RKPartAHistory



namespace RKPartAHistory
open Module
open scoped BigOperators InnerProductSpace
noncomputable section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def GaussianUnitRule (s : ℕ) : Prop :=
  ∃ (c b : Fin s → ℝ),
    Function.Injective c ∧ (∀ i, 0<c i ∧ c i<1) ∧ (∀ i, 0<b i) ∧
    ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j) = 1/((j:ℝ)+1)

/-- Spectral construction from an actual finite moment-compression operator. The
analytic polynomial or L² realization of the inputs is a separate obligation. -/
theorem gaussian_rule_of_cyclic_moment_compression
    (T : Module.End ℝ E) (hSym : T.IsSymmetric) (hdim : Module.finrank ℝ E = s)
    (v : E)
    (hCyc : Submodule.span ℝ (Set.range (fun j : ℕ => (T^j) v)) = ⊤)
    (hLo : ∀ x : E, x≠0 → 0<⟪x,T x⟫_ℝ)
    (hHi : ∀ x : E, x≠0 → ⟪x,T x⟫_ℝ<‖x‖^2)
    (hMo : ∀ j : ℕ, j<2*s → ⟪v,(T^j) v⟫_ℝ = 1/((j:ℝ)+1)) :
    GaussianUnitRule s := by
  classical
  let e := hSym.eigenvectorBasis hdim
  let c := hSym.eigenvalues hdim
  let a (i : Fin s) : ℝ := e.repr v i
  have hd (w : E) (i : Fin s) : e.repr (T w) i = c i * e.repr w i :=
    hSym.eigenvectorBasis_apply_self_apply hdim w i
  have hp (j : ℕ) (i : Fin s) : e.repr ((T^j) v) i = (c i)^j*a i := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply,hd,ih,pow_succ']
      ring
  have possible (F : E →ₗ[ℝ] ℝ) (hf : ∀ j : ℕ, F ((T^j) v)=0) :
      ∀ w : E, F w=0 := by
    have hS : Submodule.span ℝ (Set.range (fun j : ℕ => (T^j) v)) ≤ LinearMap.ker F := by
      rw [Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact hf j
    rw [hCyc] at hS
    intro w
    exact hS (Submodule.mem_top : w∈⊤)
  let coord (i : Fin s) : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap.comp e.repr.toLinearEquiv.toLinearMap
  have coord_apply (i : Fin s) (x : E) : coord i x=e.repr x i := rfl
  have hb (i : Fin s) : a i≠0 := by
    intro hz
    have hh := possible (coord i) (fun j => by rw [coord_apply,hp,hz,mul_zero]) (e i)
    have hOne : e.repr (e i) i=1 := by simp
    rw [coord_apply,hOne] at hh
    exact one_ne_zero hh
  have hc : Function.Injective c := by
    intro i j heq
    by_contra hij
    let F : E →ₗ[ℝ] ℝ := (a j) • coord i-(a i) • coord j
    have hex (w : E) : F w = a j * e.repr w i - a i * e.repr w j := rfl
    have hh := possible F (fun k => by rw [hex,hp,hp,heq]; ring) (e i)
    have hOne : e.repr (e i) i=1 := by simp
    have hZero : e.repr (e i) j=0 := by simp [e,Ne.symm hij]
    rw [hex,hOne,hZero,mul_one,mul_zero,sub_zero] at hh
    exact hb j hh
  refine ⟨c,fun i => (a i)^2,hc,?_,fun i => sq_pos_of_ne_zero (hb i),?_⟩
  · intro i
    have he : T (e i)=c i • e i := hSym.apply_eigenvectorBasis hdim i
    have hn : ‖e i‖=1 := e.orthonormal.norm_eq_one i
    have hz : e i≠0 := by intro h; simpa [h] using hn
    have hl := hLo (e i) hz
    have hu := hHi (e i) hz
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at hl hu
    simpa using And.intro hl hu
  · intro j hj
    rw [← hMo j hj,← e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (e i) v,← OrthonormalBasis.repr_apply_apply,← OrthonormalBasis.repr_apply_apply,hp]
    dsimp only [a]
    ring

end
end RKPartAHistory



namespace RKPartAHistory
open Module
open scoped BigOperators InnerProductSpace
noncomputable section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem monomial_basis_compression_moments
    (hS : 0<s) (e : Basis (Fin s) ℝ E) (T : Module.End ℝ E)
    (hSym : T.IsSymmetric)
    (hG : ∀ i j, ⟪e i,e j⟫_ℝ=1/((i.val:ℝ)+(j.val:ℝ)+1))
    (hH : ∀ i j, ⟪e i,T (e j)⟫_ℝ=1/((i.val:ℝ)+(j.val:ℝ)+2)) :
    let v := e ⟨0,hS⟩
    Submodule.span ℝ (Set.range (fun j : ℕ => (T^j) v))=⊤ ∧
      ∀ j : ℕ, j<2*s → ⟪v,(T^j) v⟫_ℝ=1/((j:ℝ)+1) := by
  classical
  dsimp only
  let v := e ⟨0,hS⟩
  have hShift (j : Fin s) (hj : j.val+1<s) : T (e j)=e ⟨j.val+1,hj⟩ := by
    have hE (i : Fin s) : ⟪e i,T (e j)-e ⟨j.val+1,hj⟩⟫_ℝ=0 := by
      rw [inner_sub_right,hH,hG]
      push_cast
      ring
    let y := T (e j)-e ⟨j.val+1,hj⟩
    have hz : ⟪y,y⟫_ℝ=0 := by
      nth_rw 1 [← e.sum_repr y]
      rw [sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [real_inner_smul_left]
      rw [show ⟪e i,y⟫_ℝ=0 from hE i,mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hPower (j : ℕ) (hj : j<s) : (T^j) v=e ⟨j,hj⟩ := by
    induction j with
    | zero => simp [v]
    | succ j ih =>
      have hj₀ : j<s := by omega
      rw [pow_succ',Module.End.mul_apply,ih hj₀,hShift _ hj]
  refine ⟨top_unique ?_,?_⟩
  · rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    exact ⟨i.val,hPower i.val i.isLt⟩
  · intro j hj
    by_cases lo : j<s
    · rw [hPower j lo]
      simpa [v] using hG ⟨0,hS⟩ ⟨j,lo⟩
    · let a := s-1
      let b := j-a
      have ha : a<s := by dsimp [a]; omega
      have hB : b≤s := by dsimp [a,b]; omega
      have hsum : a+b=j := by dsimp [a,b]; omega
      have heq : ⟪v,(T^j) v⟫_ℝ = ⟪(T^a) v,(T^b) v⟫_ℝ := by
        rw [(hSym.pow a) v ((T^b) v),← Module.End.mul_apply,← pow_add,hsum]
      rw [heq,hPower a ha]
      rcases lt_or_eq_of_le hB with hh|hh
      · rw [hPower b hh,hG]
        have he := congrArg (fun x : ℕ => (x:ℝ)) hsum
        push_cast at he
        change 1/((a:ℝ)+(b:ℝ)+1)=1/((j:ℝ)+1)
        rw [he]
      · have hes : b=a+1 := by dsimp [a]; omega
        rw [hes,pow_succ',Module.End.mul_apply,hPower a ha,hH]
        have hJ : j=a+a+1 := by omega
        push_cast [hJ]
        ring

end
end RKPartAHistory



namespace RKPartAHistory
open Module
open Set Polynomial MeasureTheory
open scoped Matrix BigOperators InnerProductSpace Interval
noncomputable section
variable {s : ℕ}

theorem real_PD_has_euclidean_gram_basis (hs : 0<s)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.PosDef) :
    ∃ e : Basis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)),
      ∀ i j, ⟪e i,e j⟫_ℝ=G i j := by
  classical
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG.posSemidef
  let col (j : Fin s) : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (fun i => B i j)
  have he (i j) : ⟪col i,col j⟫_ℝ=G i j := by
    rw [hB,EuclideanSpace.inner_toLp_toLp]
    simp [col,Matrix.mul_apply,Matrix.conjTranspose_apply,dotProduct,mul_comm]
  have hLI : LinearIndependent ℝ col := Fintype.linearIndependent_iff.mpr fun v hv i => by
    by_contra hvi
    have hv' : v≠0 := fun h => hvi (by rw [h]; rfl)
    have hq := hG.2 v hv'
    have heq : ⟪∑ j,v j • col j,∑ j,v j • col j⟫_ℝ =
        star v ⬝ᵥ (G *ᵥ v) := by
      rw [sum_inner]
      simp_rw [real_inner_smul_left,inner_sum,real_inner_smul_right,he]
      simp [dotProduct,Matrix.mulVec,mul_comm]
    rw [hv,inner_zero_left] at heq
    linarith
  letI : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let e := basisOfLinearIndependentOfCardEqFinrank hLI (by simp)
  have hec : ⇑e=col := coe_basisOfLinearIndependentOfCardEqFinrank hLI _
  exact ⟨e,by simpa only [hec] using he⟩

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Riesz realization of the moment matrix, rather than an assumed eigensystem. -/
def momentOperator (e : Basis (Fin s) ℝ E) (J : Matrix (Fin s) (Fin s) ℝ) : Module.End ℝ E :=
  e.constr ℝ (fun j => (InnerProductSpace.toDual ℝ E).symm
    (∑ i,J i j • LinearMap.toContinuousLinearMap (e.coord i)))

theorem momentOperator_basis_form
    (e : Basis (Fin s) ℝ E) (J : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) :
    ⟪e i,momentOperator e J (e j)⟫_ℝ=J i j := by
  classical
  rw [real_inner_comm,momentOperator,Basis.constr_basis,InnerProductSpace.toDual_symm_apply]
  simp [Basis.coord_apply,Finsupp.single_apply,mul_ite]

theorem momentOperator_form (e : Basis (Fin s) ℝ E) (J : Matrix (Fin s) (Fin s) ℝ) (x y : E) :
    ⟪x,momentOperator e J y⟫_ℝ =
      ∑ i, ∑ j,e.repr x i * (e.repr y j * J i j) := by
  nth_rw 1 [← e.sum_repr x]
  nth_rw 1 [← e.sum_repr y]
  simp only [sum_inner,real_inner_smul_left,map_sum,map_smul,inner_sum,real_inner_smul_right,
    momentOperator_basis_form,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem basis_gram_form (e : Basis (Fin s) ℝ E) (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : ∀ i j, ⟪e i,e j⟫_ℝ=G i j) (x y : E) :
    ⟪x,y⟫_ℝ=∑ i,∑ j,e.repr x i*(e.repr y j*G i j) := by
  nth_rw 1 [← e.sum_repr x]
  nth_rw 1 [← e.sum_repr y]
  simp only [sum_inner,real_inner_smul_left,inner_sum,real_inner_smul_right,hG,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem momentOperator_rayleigh
    (e : Basis (Fin s) ℝ E) (G J : Matrix (Fin s) (Fin s) ℝ)
    (hG : ∀ i j, ⟪e i,e j⟫_ℝ=G i j)
    (hJ : J.PosDef) (hRest : (G-J).PosDef) :
    let T := momentOperator e J
    T.IsSymmetric ∧
      (∀ x : E, x≠0→0<⟪x,T x⟫_ℝ) ∧
      (∀ x : E, x≠0→⟪x,T x⟫_ℝ<‖x‖^2) := by
  classical
  dsimp only
  have hSymMatrix (i j : Fin s) : J i j=J j i := by
    have h := congrFun (congrFun hJ.1 i) j
    simpa [Matrix.IsHermitian,Matrix.conjTranspose_apply] using h.symm
  have hQuadratic (K : Matrix (Fin s) (Fin s) ℝ) (x : E) (hx : x≠0) (hK : K.PosDef) :
      0<∑ i,∑ j,e.repr x i*(e.repr x j*K i j) := by
    let v := fun i => e.repr x i
    have hv : v≠0 := by
      intro h
      apply hx
      rw [← e.sum_repr x]
      simp [show ∀ i, e.repr x i=0 from fun i => congrFun h i]
    have h := hK.2 v hv
    simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum] at h
    simpa only [v,mul_comm,mul_left_comm,mul_assoc] using h
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [real_inner_comm y (momentOperator e J x),momentOperator_form,momentOperator_form]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSymMatrix j i]
    ring
  · intro x hx
    rw [momentOperator_form]
    exact hQuadratic J x hx hJ
  · intro x hx
    rw [momentOperator_form,← real_inner_self_eq_norm_sq,basis_gram_form e G hG]
    apply sub_pos.mp
    have he := hQuadratic (G-J) x hx hRest
    simpa only [Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib] using he

end

theorem gaussianUnitRule_exists (hs : 0<s) : GaussianUnitRule s := by
  classical
  let G : Matrix (Fin s) (Fin s) ℝ := weightedMomentMatrix (fun _ => 1)
  let J : Matrix (Fin s) (Fin s) ℝ := weightedMomentMatrix id
  have hGp : G.PosDef := weightedMomentMatrix_posDef (fun _ => 1) continuous_const
    (fun _ _ => zero_le_one) (fun _ _ => zero_lt_one)
  have hJp : J.PosDef := weightedMomentMatrix_posDef id continuous_id
    (fun x hx => hx.1) (fun x hx => hx.1)
  have hR : G-J=weightedMomentMatrix (fun x : ℝ => 1-x) := by
    ext i j
    change (∫ x in (0:ℝ)..1, 1*x^(i.val+j.val)) -
      (∫ x in (0:ℝ)..1, x*x^(i.val+j.val)) =
      ∫ x in (0:ℝ)..1, (1-x)*x^(i.val+j.val)
    have h1 : IntervalIntegrable (fun x : ℝ => 1*x^(i.val+j.val)) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ => x*x^(i.val+j.val)) volume 0 1 :=
      (continuous_id.mul (continuous_id.pow _)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1
    funext x
    ring
  have hR' : (G-J).PosDef := by
    rw [hR]
    exact weightedMomentMatrix_posDef (fun x : ℝ => 1-x) (by fun_prop)
      (fun x hx => sub_nonneg.mpr hx.2) (fun x hx => sub_pos.mpr hx.2)
  obtain ⟨e,hGe⟩ := real_PD_has_euclidean_gram_basis hs G hGp
  let T := momentOperator e J
  obtain ⟨hSym,hLo,hHi⟩ := momentOperator_rayleigh e G J hGe hJp hR'
  have hExactG (i j : Fin s) :
      ⟪e i,e j⟫_ℝ=1/((i.val:ℝ)+(j.val:ℝ)+1) := by
    rw [hGe]
    simp [G,weightedMomentMatrix,integral_pow]
  have hExactJ (i j : Fin s) :
      ⟪e i,T (e j)⟫_ℝ=1/((i.val:ℝ)+(j.val:ℝ)+2) := by
    rw [momentOperator_basis_form]
    change (∫ x in (0:ℝ)..1, x*x^(i.val+j.val))=_
    simp_rw [← pow_succ']
    rw [integral_pow]
    push_cast
    simp <;> ring
  obtain ⟨hCyc,hMo⟩ := monomial_basis_compression_moments hs e T hSym hExactG hExactJ
  exact gaussian_rule_of_cyclic_moment_compression T hSym finrank_euclideanSpace_fin
     (e ⟨0,hs⟩) hCyc hLo hHi hMo

end
end RKPartAHistory

#print axioms RKPartAHistory.gaussianUnitRule_exists



namespace RKPartAHistory
open scoped BigOperators Interval
open Polynomial
noncomputable section

def primitiveZero (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ p.support, C (p.coeff i / ((i:ℝ)+1)) * X^(i+1)

theorem primitiveZero_derivative (p : ℝ[X]) : (primitiveZero p).derivative=p := by
  classical
  rw [primitiveZero,derivative_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul,derivative_X_pow]
  push_cast
  rw [← mul_assoc,← C_mul]
  congr 2
  have hn : (i:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]

theorem primitiveZero_eval_zero (p : ℝ[X]) : (primitiveZero p).eval 0=0 := by
  simp [primitiveZero,Polynomial.eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

theorem primitiveZero_degree_le (p : ℝ[X]) :
    (primitiveZero p).natDegree≤p.natDegree+1 := by
  unfold primitiveZero
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_mul_le.trans (by
    rw [natDegree_C,natDegree_X_pow,zero_add]
    exact Nat.add_le_add_right (le_natDegree_of_ne_zero (mem_support_iff.mp hi)) 1))

theorem primitiveZero_val_eq_interval_integral (p : ℝ[X]) (x : ℝ) :
    (primitiveZero p).eval x = ∫ t in (0:ℝ)..x,p.eval t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => by simpa [primitiveZero_derivative] using (primitiveZero p).hasDerivAt t)
    (p.continuous.intervalIntegrable _ _),primitiveZero_eval_zero,sub_zero]

theorem GaussianUnitRule_exact_polynomial {s : ℕ} (c b : Fin s → ℝ)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (p : ℝ[X]) (hp : p.natDegree<2*s) :
    (∑ i,b i*p.eval (c i)) = ∫ t in (0:ℝ)..1,p.eval t := by
  classical
  have he (x : ℝ) : p.eval x=∑ j∈p.support,p.coeff j*x^j := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi (j : ℕ) : IntervalIntegrable (fun x : ℝ => p.coeff j*x^j) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_id.pow j)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finset_sum (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : j<2*s := (le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans_lt hp
  have hrew : (∑ i,b i*(p.coeff j * c i^j)) =
      p.coeff j * ∑ i,b i*c i^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrew,hMo j hlt,intervalIntegral.integral_const_mul,integral_pow]
  simp

end
end RKPartAHistory



namespace RKPartAHistory
open Polynomial MeasureTheory
open scoped BigOperators Matrix Interval
noncomputable section
variable {s : ℕ}

def gaussCardinal (c : Fin s → ℝ) (i : Fin s) : ℝ[X] :=
  Lagrange.basis Finset.univ c i

def gaussStageMatrix (c : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j => (primitiveZero (gaussCardinal c j)).eval (c i)

def nodePower (c : Fin s → ℝ) (k : ℕ) (i : Fin s) : ℝ := (c i)^k

theorem gaussian_weight_eq_cardinal_primitive
    (hs : 0<s) (c b : Fin s → ℝ) (hc : Function.Injective c)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1)) (i : Fin s) :
    b i = (primitiveZero (gaussCardinal c i)).eval 1 := by
  classical
  let p := gaussCardinal c i
  have hi : p.natDegree=s-1 := by
    simpa [p,gaussCardinal] using Lagrange.natDegree_basis
      (s:=Finset.univ) hc.injOn (Finset.mem_univ i)
  have hlt : p.natDegree<2*s := by omega
  have he : ∀ j, p.eval (c j)=if j=i then 1 else 0 := by
    intro j
    by_cases hj : j=i
    · subst j
      simpa [p,gaussCardinal] using Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i)
    · simpa [p,gaussCardinal,hj] using Lagrange.eval_basis_of_ne (Ne.symm hj) (Finset.mem_univ j)
  have h := GaussianUnitRule_exact_polynomial c b hMo p hlt
  simp_rw [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq'] at h
  simpa [primitiveZero_val_eq_interval_integral,p] using h

theorem gauss_collocation_C_all
    (c : Fin s → ℝ) (hc : Function.Injective c) (k : ℕ) (hk : k<s) :
    (gaussStageMatrix c) *ᵥ nodePower c k = fun i => (c i)^(k+1)/((k:ℝ)+1) := by
  classical
  have hEq : (X:ℝ[X])^k =
      ∑ j,C ((c j)^k)*gaussCardinal c j := by
    have hDeg : ((X:ℝ[X])^k).degree < (Finset.univ : Finset (Fin s)).card := by
      simp [degree_X_pow,hk]
    have he := Lagrange.eq_interpolate (s:=Finset.univ) hc.injOn hDeg
    simpa [Lagrange.interpolate,gaussCardinal] using he
  have hev (x : ℝ) : x^k=∑ j,(c j)^k*(gaussCardinal c j).eval x := by
    have hh := congrArg (fun p : ℝ[X] => p.eval x) hEq
    simpa only [eval_pow,eval_X,eval_finset_sum,eval_mul,eval_C] using hh
  funext i
  change (∑ j,(primitiveZero (gaussCardinal c j)).eval (c i)*(c j)^k)=_
  simp_rw [primitiveZero_val_eq_interval_integral,mul_comm _ ((c _)^k),← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finset_sum
    (fun j _ => (continuous_const.mul (gaussCardinal c j).continuous).intervalIntegrable _ _)]
  simp_rw [← hev]
  simpa using (integral_pow (a:=0) (b:=c i) (n:=k))

theorem gauss_collocation_symplectic_identity
    (hs : 0<s) (c b : Fin s → ℝ) (hc : Function.Injective c)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1)) (i j : Fin s) :
    b i*gaussStageMatrix c i j + b j*gaussStageMatrix c j i=b i*b j := by
  classical
  let l := gaussCardinal c
  let F (i : Fin s) := primitiveZero (l i)
  let P := l i * F j+F i*l j
  have hDegL (i : Fin s) : (l i).natDegree=s-1 := by
    simpa [l,gaussCardinal] using Lagrange.natDegree_basis
      (s:=Finset.univ) hc.injOn (Finset.mem_univ i)
  have hDegF (i : Fin s) : (F i).natDegree≤s := by
    have := primitiveZero_degree_le (l i)
    have h := hDegL i
    change (primitiveZero (l i)).natDegree≤s
    omega
  have hDeg : P.natDegree<2*s := by
    have h1 := natDegree_mul_le (p:=l i) (q:=F j)
    have h2 := natDegree_mul_le (p:=F i) (q:=l j)
    have h3 := natDegree_add_le (l i * F j) (F i*l j)
    dsimp [P]
    have hfi := hDegF i
    have hfj := hDegF j
    have hli := hDegL i
    have hlj := hDegL j
    omega
  have hLi (i k : Fin s) : (l i).eval (c k)=if k=i then 1 else 0 := by
    by_cases h : k=i
    · subst k
      simpa [l,gaussCardinal] using Lagrange.eval_basis_self hc.injOn (Finset.mem_univ i)
    · simpa [l,gaussCardinal,h] using Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ k)
  have hIF : (∫ t in (0:ℝ)..1,P.eval t) =
      (F i).eval 1*(F j).eval 1 := by
    have hed (t : ℝ) : HasDerivAt (fun z => ((F i)*(F j)).eval z) (P.eval t) t := by
      have he := ((F i)*(F j)).hasDerivAt t
      simpa [P,F,derivative_mul,primitiveZero_derivative] using he
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hed t)
      (P.continuous.intervalIntegrable 0 1)]
    simp [F,primitiveZero_eval_zero]
  have hQ := GaussianUnitRule_exact_polynomial c b hMo P hDeg
  rw [hIF,← gaussian_weight_eq_cardinal_primitive hs c b hc hMo i,
    ← gaussian_weight_eq_cardinal_primitive hs c b hc hMo j] at hQ
  simp only [P,eval_add,eval_mul] at hQ
  simp_rw [hLi,mul_add,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq'] at hQ
  simpa [gaussStageMatrix,F,l,add_comm,mul_comm] using hQ

end
end RKPartAHistory



namespace RKPartAHistory
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
variable {s : ℕ}

abbrev RKStageSpace (s : ℕ) := EuclideanSpace ℝ (Fin s)

def lowStagePolynomials (c : Fin s → ℝ) (k : ℕ) : Submodule ℝ (RKStageSpace s) :=
  Submodule.span ℝ (Set.range (fun j : Fin k => WithLp.toLp 2 (nodePower c j.val)))

def modalProjection (c : Fin s → ℝ) (k : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j => ⟪EuclideanSpace.basisFun (Fin s) ℝ i,
    ((lowStagePolynomials c k)ᗮ).starProjection (EuclideanSpace.basisFun (Fin s) ℝ j)⟫_ℝ

theorem modalProjection_symmetric (c : Fin s → ℝ) (k : ℕ) (i j : Fin s) :
    modalProjection c k i j=modalProjection c k j i := by
  change ⟪_,((lowStagePolynomials c k)ᗮ).starProjection _⟫_ℝ =
    ⟪_,((lowStagePolynomials c k)ᗮ).starProjection _⟫_ℝ
  rw [← ((lowStagePolynomials c k)ᗮ).inner_starProjection_left_eq_right,real_inner_comm]

theorem modalProjection_action (c : Fin s → ℝ) (k : ℕ) (x : Fin s → ℝ) (i : Fin s) :
    ((modalProjection c k) *ᵥ x) i =
      (((lowStagePolynomials c k)ᗮ).starProjection (WithLp.toLp 2 x)) i := by
  let e := EuclideanSpace.basisFun (Fin s) ℝ
  let Q := ((lowStagePolynomials c k)ᗮ).starProjection
  have h : (WithLp.toLp 2 x : RKStageSpace s)=∑ j,x j • e j := by
    simpa [e,EuclideanSpace.basisFun_repr] using (e.sum_repr (WithLp.toLp 2 x)).symm
  have he : ∀ y : RKStageSpace s, ⟪e i,y⟫_ℝ = y i := by
    intro y
    rw [← e.repr_apply_apply]
    simp [e,EuclideanSpace.basisFun_repr]
  change (∑ j,⟪e i,Q (e j)⟫_ℝ*x j) = (Q (WithLp.toLp 2 x)) i
  rw [← he (Q (WithLp.toLp 2 x)),h,map_sum,inner_sum]
  simp only [map_smul,real_inner_smul_right,mul_comm]

theorem modalProjection_annihilates_low (c : Fin s → ℝ) (k j : ℕ) (hj : j<k) :
    modalProjection c k *ᵥ nodePower c j = 0 := by
  funext i
  rw [modalProjection_action]
  have hi : WithLp.toLp 2 (nodePower c j)∈lowStagePolynomials c k :=
    Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  have hp :
      ((lowStagePolynomials c k)ᗮ).starProjection (WithLp.toLp 2 (nodePower c j))=0 := by
    apply (((lowStagePolynomials c k)ᗮ).starProjection_apply_eq_zero_iff).mpr
    exact Submodule.le_orthogonal_orthogonal _ hi
  simp [hp]

def correctedGaussStage (c b : Fin s → ℝ) (k : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j => gaussStageMatrix c i j + modalProjection c k i j/(2*b i)

theorem corrected_gauss_energy_matrix
    (hs : 0<s) (c b : Fin s → ℝ) (hc : Function.Injective c) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1)) (k : ℕ) (i j : Fin s) :
    b i*correctedGaussStage c b k i j+b j*correctedGaussStage c b k j i-b i*b j =
      modalProjection c k i j := by
  have h := gauss_collocation_symplectic_identity hs c b hc hMo i j
  rw [correctedGaussStage,correctedGaussStage]
  rw [modalProjection_symmetric c k j i]
  field_simp [ne_of_gt (hb i),ne_of_gt (hb j)]
  linear_combination 2*h

theorem corrected_gauss_C
    (c b : Fin s → ℝ) (hc : Function.Injective c) (k j : ℕ) (hjs : j<s) (hjk : j<k) (i : Fin s) :
    (∑ l,correctedGaussStage c b k i l*(c l)^j)=(c i)^(j+1)/((j:ℝ)+1) := by
  have hA := congrFun (gauss_collocation_C_all c hc j hjs) i
  have hp := congrFun (modalProjection_annihilates_low c k j hjk) i
  change (∑ l,gaussStageMatrix c i l*(c l)^j)=_ at hA
  change (∑ l,modalProjection c k i l*(c l)^j)=0 at hp
  simp only [correctedGaussStage,add_mul,Finset.sum_add_distrib,hA]
  have hsum :
      (∑ l,modalProjection c k i l/(2*b i)*(c l)^j) =
        (∑ l,modalProjection c k i l*(c l)^j)/(2*b i) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum,hp,zero_div,add_zero]

theorem corrected_gauss_D
    (hs : 0<s) (c b : Fin s → ℝ) (hc : Function.Injective c) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (k j : ℕ) (hjs : j<s) (hjk : j<k) (i : Fin s) :
    (∑ l, b l*(c l)^j*correctedGaussStage c b k l i) =
      b i*(1-(c i)^(j+1))/((j:ℝ)+1) := by
  have hE (l : Fin s) :
      b l*correctedGaussStage c b k l i =
        modalProjection c k i l+b i*b l-b i*correctedGaussStage c b k i l := by
    have h := corrected_gauss_energy_matrix hs c b hc hb hMo k i l
    linarith
  have hC := corrected_gauss_C c b hc k j hjs hjk i
  have hR := congrFun (modalProjection_annihilates_low c k j hjk) i
  change (∑ l,modalProjection c k i l*(c l)^j)=0 at hR
  have he :
      (∑ l,b l*(c l)^j*correctedGaussStage c b k l i) =
        (∑ l,modalProjection c k i l*(c l)^j) +
          b i*(∑ l,b l*(c l)^j)-b i*(∑ l,correctedGaussStage c b k i l*(c l)^j) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = (b l*correctedGaussStage c b k l i)*(c l)^j := by ring
      _ = _ := by rw [hE]; ring
  rw [he,hC,hR,hMo j (by omega)]
  ring

end
end RKPartAHistory


namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]

def m {I : Type*} (a : I → I → ℝ) (b : I → ℝ) (i j : I) : ℝ :=
  b i * a i j + b j * a j i - b i * b j

theorem energy {I : Type*} [Fintype I] (a : I → I → ℝ) (b : I → ℝ) (u : E) (h : ℝ) (k : I → E) :
    ‖u + h • ∑ i, b i • k i‖^2 - ‖u‖^2 =
      2*h*(∑ i, b i * ⟪u + h • ∑ j, a i j • k j, k i⟫_ℝ) -
      h^2*(∑ i, ∑ j, m a b i j * ⟪k i,k j⟫_ℝ) := by
  classical
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, b i • k i)]
  simp only [inner_smul_right, inner_add_left, real_inner_smul_left, sum_inner,
    m, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hs : (∑ i, ∑ j, b i * a i j * ⟪k i,k j⟫_ℝ) =
      ∑ i, ∑ j, b j * a j i * ⟪k i,k j⟫_ℝ := by
    rw [Finset.sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    rw [real_inner_comm]
  have hsum : (∑ i, b i * ⟪k i, ∑ j, b j • k j⟫_ℝ) =
      ∑ i, ∑ j, b i * b j * ⟪k i,k j⟫_ℝ := by
    simp_rw [inner_sum, inner_smul_right, Finset.mul_sum, mul_assoc]
  have hstage : (∑ i, b i * (⟪u,k i⟫_ℝ + h * ∑ j, a i j * ⟪k j,k i⟫_ℝ)) =
      (∑ i, b i * ⟪u,k i⟫_ℝ) + h * ∑ i, ∑ j, b i * a i j * ⟪k i,k j⟫_ℝ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (k j)]
    ring
  rw [hsum, hstage, ← hs]
  ring


def pairing (S : Matrix I I ℝ) (k : I → E) : ℝ :=
  ∑ i, ∑ j, S i j * ⟪k i,k j⟫_ℝ

theorem outer_pairing (d : I → ℝ) (k : I → E) :
    pairing (fun i j => d i * d j) k = ‖∑ i, d i • k i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, pairing, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (k i) (k j)]

theorem psd_pairing (S : Matrix I I ℝ) (hS : S.PosSemidef) (k : I → E) :
    0 ≤ pairing S k := by
  let U : Matrix I I ℝ := hS.isHermitian.eigenvectorUnitary
  let e := hS.isHermitian.eigenvalues
  have hentry (i j : I) : S i j = ∑ l, e l * (U i l * U j l) := by
    nth_rw 1 [hS.isHermitian.spectral_theorem]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, U, e]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hs : pairing S k = ∑ l, e l * pairing (fun i j => U i l * U j l) k := by
    unfold pairing
    simp_rw [hentry, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ l, ∑ j, e l * (U i l * U j l) * ⟪k i,k j⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum, mul_assoc]
  rw [hs]
  apply Finset.sum_nonneg
  intro l _
  rw [outer_pairing]
  exact mul_nonneg (hS.eigenvalues_nonneg l) (sq_nonneg _)

variable {n : ℕ}

structure Tableau (n : ℕ) where
  a : Fin n → Fin n → ℝ
  b : Fin n → ℝ
  c : Fin n → ℝ
  explicit : ∀ i j, i.val ≤ j.val → a i j = 0

def stage (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) : E :=
  u + h • ∑ j : Fin n, if _hj : j.val < i.val then
    A.a i j • f (t + A.c j * h) (stage A t h u f j) else 0
termination_by i.val

def slope (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) : E :=
  f (t+A.c i*h) (stage A t h u f i)

def step (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) : E :=
  u + h • ∑ i, A.b i • slope A t h u f i

theorem stage_full (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) :
    stage A t h u f i = u + h • ∑ j, A.a i j • slope A t h u f j := by
  conv_lhs => rw [stage]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [A.explicit i j (Nat.le_of_not_gt hj), zero_smul]

def Edges (A : Tableau n) := {e : Fin n × Fin n // e.1 < e.2 ∧ A.c e.1 = A.c e.2}

noncomputable instance (A : Tableau n) : Fintype (Edges A) := by
  classical
  unfold Edges
  infer_instance

def rowDiff (A : Tableau n) (e : Edges A) (i : Fin n) : ℝ :=
  A.a e.val.1 i - A.a e.val.2 i

def basisDiff (A : Tableau n) (e : Edges A) (i : Fin n) : ℝ :=
  (if i = e.val.1 then 1 else 0) - (if i = e.val.2 then 1 else 0)

def q (A : Tableau n) (ρ : ℝ) (e : Edges A) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ρ^2 * (rowDiff A e i * rowDiff A e j) - basisDiff A e i * basisDiff A e j

def certificate (A : Tableau n) (ρ : ℝ) (γ : Edges A → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => m A.a A.b i j - ∑ e, γ e * q A ρ e i j

theorem q_pairing (A : Tableau n) (ρ : ℝ) (e : Edges A) (k : Fin n → E) :
    pairing (q A ρ e) k = ρ^2 * ‖∑ i, rowDiff A e i • k i‖^2 -
      ‖k e.val.1 - k e.val.2‖^2 := by
  have hD : (∑ i, basisDiff A e i • k i) = k e.val.1 - k e.val.2 := by
    simp [basisDiff, sub_smul, Finset.sum_sub_distrib, ite_smul]
  rw [← hD, ← outer_pairing, ← outer_pairing]
  simp [q, pairing, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem certificate_pairing (A : Tableau n) (ρ : ℝ) (γ : Edges A → ℝ) (k : Fin n → E) :
    pairing (fun i j => m A.a A.b i j) k = pairing (certificate A ρ γ) k +
      ∑ e, γ e * pairing (q A ρ e) k := by
  unfold pairing certificate
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hh : (∑ i, ∑ j, ∑ e, γ e * (q A ρ e i j * ⟪k i,k j⟫_ℝ)) =
      ∑ e, ∑ i, ∑ j, γ e * (q A ρ e i j * ⟪k i,k j⟫_ℝ) := by
    calc
      _ = ∑ i, ∑ e, ∑ j, γ e * (q A ρ e i j * ⟪k i,k j⟫_ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [hh]
  ring

theorem q_true_stage_nonneg (A : Tableau n) (ρ t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hcfl : h*L ≤ ρ)
    (hlip : ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x-y‖) (e : Edges A) :
    0 ≤ pairing (q A ρ e) (slope A t h u f) := by
  let k := slope A t h u f
  let Z := ∑ j, rowDiff A e j • k j
  have hstate : stage A t h u f e.val.1 - stage A t h u f e.val.2 = h • Z := by
    rw [stage_full, stage_full, add_sub_add_left_eq_sub, ← smul_sub]
    simp [Z, k, rowDiff, sub_smul, Finset.sum_sub_distrib]
  have hK : ‖k e.val.1 - k e.val.2‖ ≤ L * (h * ‖Z‖) := by
    have ht : A.c e.val.1 = A.c e.val.2 := e.property.2
    have hbound := hlip (t+A.c e.val.2*h) (stage A t h u f e.val.1) (stage A t h u f e.val.2)
    rw [hstate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh] at hbound
    simpa only [k,slope,ht] using hbound
  have hB : ‖k e.val.1 - k e.val.2‖ ≤ ρ*‖Z‖ := by
    calc
      _ ≤ L*(h*‖Z‖) := hK
      _ = (h*L)*‖Z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcfl (norm_nonneg _)
  have hm := pow_le_pow_left₀ (norm_nonneg _) hB 2
  rw [q_pairing]
  change 0 ≤ ρ^2 * ‖Z‖^2 - ‖k e.val.1-k e.val.2‖^2
  rw [mul_pow] at hm
  exact sub_nonneg.mpr hm

theorem sufficient (A : Tableau n) (ρ t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hρ : 0 < ρ) (hh : 0 ≤ h) (hL : 0 ≤ L) (hcfl : h*L ≤ ρ)
    (hb : ∀ i, 0 ≤ A.b i)
    (hdiss : ∀ t x, ⟪x,f t x⟫_ℝ ≤ 0)
    (hlip : ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x-y‖)
    (γ : Edges A → ℝ) (hγ : ∀ e, 0 ≤ γ e)
    (hcert : (certificate A ρ γ).PosSemidef) :
    ‖step A t h u f‖ ≤ ‖u‖ := by
  let k := slope A t h u f
  have hgram : 0 ≤ pairing (fun i j => m A.a A.b i j) k := by
    rw [certificate_pairing A ρ γ]
    exact add_nonneg (psd_pairing _ hcert k)
      (Finset.sum_nonneg fun e _ => mul_nonneg (hγ e)
        (q_true_stage_nonneg A ρ t h L u f hh hL hcfl hlip e))
  have hd : (∑ i, A.b i * ⟪u + h • ∑ j, A.a i j • k j,k i⟫_ℝ) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [← stage_full]
    exact mul_nonpos_of_nonneg_of_nonpos (hb i) (hdiss _ _)
  have he := energy A.a A.b u h k
  change ‖step A t h u f‖^2 - ‖u‖^2 = _ - h^2 * pairing (fun i j => m A.a A.b i j) k at he
  have hm := mul_nonneg (sq_nonneg h) hgram
  have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*h by positivity) hd
  nlinarith [norm_nonneg u, norm_nonneg (step A t h u f)]

#print axioms sufficient

end
end RKPartAHistory



namespace RKPartAHistory
open scoped BigOperators Matrix
noncomputable section
variable {s : ℕ}

def picardStageIndex (m : ℕ) (j : Fin (m+1)) (i : Fin s) : Fin (1+(m+1)*s) :=
  ⟨1+j.val*s+i.val,by
    have hb := Nat.mul_lt_mul_of_pos_right j.isLt (Nat.zero_lt_of_lt i.isLt)
    have hi : 1+j.val*s+i.val < 1+(j.val+1)*s := by rw [Nat.add_mul,one_mul]; omega
    exact hi.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.succ_le_iff.mpr j.isLt)) _)⟩

def picardIndexOrder (m : ℕ) :
    (Fin (1+(m+1)*s)) ≃ (Unit ⊕ (Fin (m+1) × Fin s)) :=
  (finSumFinEquiv (m:=1) (n:=(m+1)*s)).symm.trans
    (Equiv.sumCongr finOneEquiv (finProdFinEquiv (m:=m+1) (n:=s)).symm)

/- The actual one-row tableau independent of f and h, using all correction blocks. -/
def picardCoefficient (m : ℕ) (a : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (v w : Unit ⊕ (Fin (m+1) × Fin s)) : ℝ :=
  match v,w with
  | .inl _, _ => 0
  | .inr (j,i), .inl _ => if j.val=0 then c i else 0
  | .inr (j,i), .inr (r,k) => if r.val+1=j.val then a i k else 0

def orderedPicardCoefficient (m : ℕ) (a : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (i j : Fin (1+(m+1)*s)) : ℝ :=
  picardCoefficient m a c (picardIndexOrder m i) (picardIndexOrder m j)

def orderedPicardWeight (m : ℕ) (b : Fin s → ℝ) (i : Fin (1+(m+1)*s)) : ℝ :=
  match picardIndexOrder m i with
  | .inl _ => 0
  | .inr (r,k) => if r.val=m then b k else 0

def orderedPicardTime (m : ℕ) (c : Fin s → ℝ) (i : Fin (1+(m+1)*s)) : ℝ :=
  match picardIndexOrder m i with
  | .inl _ => 0
  | .inr (_,k) => c k

def orderedPicardTableau (m : ℕ) (a : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) :
    Tableau (1+(m+1)*s) where
  a := orderedPicardCoefficient m a c
  b := orderedPicardWeight m b
  c := orderedPicardTime m c
  explicit := by
    intro i j hij
    let e := picardIndexOrder (s:=s) m
    obtain ⟨A,rfl⟩ := e.symm.surjective i
    obtain ⟨B,rfl⟩ := e.symm.surjective j
    change picardCoefficient m a c (e (e.symm A)) (e (e.symm B))=0
    rw [e.apply_symm_apply,e.apply_symm_apply]
    rcases A with u|⟨r,k⟩ <;> rcases B with w|⟨q,l⟩
    · rfl
    · rfl
    · simp only [picardCoefficient]
      have hI : (e.symm (Sum.inr (r,k))).val=1+(k.val+s*r.val) := rfl
      have hJ : (e.symm (Sum.inl w)).val=0 := by
        cases w
        rfl
      rw [hI,hJ] at hij
      omega
    · simp only [picardCoefficient]
      rw [if_neg]
      intro h
      have hI : (e.symm (Sum.inr (r,k))).val=1+(k.val+s*r.val) := rfl
      have hJ : (e.symm (Sum.inr (q,l))).val=1+(l.val+s*q.val) := rfl
      rw [hI,hJ,← h,Nat.mul_add,Nat.mul_one] at hij
      omega

theorem sum_picardRow (m : ℕ) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (a : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (K : Unit⊕(Fin (m+1) × Fin s) → V) :
    (∀ u, (∑ j,picardCoefficient m a c (Sum.inl u) j • K j)=0) ∧
    (∀ (r : Fin (m+1)) i, r.val=0 →
      (∑ j,picardCoefficient m a c (Sum.inr (r,i)) j • K j)=c i • K (Sum.inl ())) ∧
    (∀ (r q : Fin (m+1)) i, q.val+1=r.val →
      (∑ j,picardCoefficient m a c (Sum.inr (r,i)) j • K j)=
        ∑ k,a i k • K (Sum.inr (q,k))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro u; simp [picardCoefficient]
  · intro r i hr
    rw [Fintype.sum_sum_type]
    simp [picardCoefficient,hr]
  · intro r q i hr
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    have hr0 : r.val≠0 := by omega
    simp only [picardCoefficient,if_neg hr0,zero_smul,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single q]
    · simp [hr]
    · intro j _ hj
      have hne : j.val+1≠r.val := fun he => hj (Fin.ext (by omega))
      simp [hne]
    · simp

theorem sum_picard_final_weight (m : ℕ) {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (b : Fin s → ℝ) (K : Unit⊕(Fin (m+1) × Fin s) → V) :
    (∑ i,orderedPicardWeight m b i • K (picardIndexOrder m i)) =
      ∑ j,b j • K (Sum.inr (Fin.last m,j)) := by
  classical
  let e := picardIndexOrder (s:=s) m
  let W (x : Unit⊕(Fin (m+1) × Fin s)) : V :=
    (match x with | .inl _ => (0:ℝ) | .inr (r,k) => if r.val=m then b k else 0) • K x
  change (∑ i,W (e i))=_
  rw [e.sum_comp W]
  dsimp only [W]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [zero_smul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro j _ hj
    have hne : j.val≠m := fun he => hj (Fin.ext he)
    simp [hne]
  · simp

theorem ordered_picard_tableau_row_sums
    (m : ℕ) (a : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    (ha : ∀ i, (∑ j,a i j)=c i) :
    ∀ i, (orderedPicardTableau m a b c).c i=∑ j,(orderedPicardTableau m a b c).a i j := by
  classical
  intro i
  let e := picardIndexOrder (s:=s) m
  obtain ⟨hInit,hPred,hNext⟩ := sum_picardRow m a c
    (fun _ : Unit⊕(Fin (m+1) × Fin s) => (1:ℝ))
  simp only [smul_eq_mul,mul_one] at hInit hPred hNext
  change (match e i with | .inl _ => 0 | .inr (_,j) => c j)=
    ∑ j,picardCoefficient m a c (e i) (e j)
  rw [e.sum_comp]
  rcases he : e i with q|⟨r,k⟩
  · exact (hInit q).symm
  · by_cases hn : r.val=0
    · exact (hPred r k hn).symm
    · let q : Fin (m+1) := ⟨r.val-1,by omega⟩
      have hq : q.val+1=r.val := by dsimp [q]; omega
      rw [hNext r q k hq,ha]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def paperPicardStage (a : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (t h : ℝ) (u : E) (f : ℝ → E → E) : ℕ → Fin s → E
  | 0,i => u + h • (c i • f t u)
  | r+1,i => u + h • ∑ j,a i j • f (t+c j*h) (paperPicardStage a c t h u f r j)

private theorem picard_exact_sample_slope {n : ℕ}
    (A : Tableau n) (t h : ℝ) (u : E) (Y K : Fin n → E) (f : ℝ → E → E)
    (hY : ∀ i,Y i=u+h • ∑ j,A.a i j • K j)
    (hK : ∀ i,f (t+A.c i*h) (Y i)=K i) (i : Fin n) :
    slope A t h u f i=K i := by
  unfold slope
  have hsi : stage A t h u f i = Y i := by
    rw [stage_full,hY i]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val
    · rw [picard_exact_sample_slope A t h u Y K f hY hK j]
    · rw [A.explicit i j (Nat.le_of_not_gt hj),zero_smul,zero_smul]
  rw [hsi,hK]
termination_by i.val

theorem ordered_picard_actual_step (m : ℕ) (a : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    step (orderedPicardTableau m a b c) t h u f =
      u+h • ∑ j,b j • f (t+c j*h) (paperPicardStage a c t h u f m j) := by
  classical
  let e := picardIndexOrder (s:=s) m
  let A := orderedPicardTableau m a b c
  let y (z : Unit⊕(Fin (m+1) × Fin s)) : E :=
    match z with
    | .inl _ => u
    | .inr (j,i) => paperPicardStage a c t h u f j.val i
  let k (z : Unit⊕(Fin (m+1) × Fin s)) : E :=
    match z with
    | .inl _ => f t u
    | .inr (j,i) => f (t+c i*h) (paperPicardStage a c t h u f j.val i)
  have hY (i : Fin (1+(m+1)*s)) :
      y (e i)=u+h • ∑ j,A.a i j • k (e j) := by
    let V (x : Unit⊕(Fin (m+1) × Fin s)) := picardCoefficient m a c (e i) x • k x
    change y (e i)=u+h • ∑ j,V (e j)
    rw [e.sum_comp V]
    dsimp only [V]
    obtain ⟨hInit,hPred,hNext⟩ := sum_picardRow m a c k
    rcases hnode : e i with w|⟨r,d⟩
    · rw [hInit]
      simp [y]
    · by_cases hr : r.val=0
      · rw [hPred r d hr]
        simp [y,k,paperPicardStage,hr]
      · let q : Fin (m+1) := ⟨r.val-1,by omega⟩
        have hq : q.val+1=r.val := by dsimp [q]; omega
        rw [hNext r q d hq]
        change paperPicardStage a c t h u f r.val d =
          u+h • ∑ j,a d j • f (t+c j*h) (paperPicardStage a c t h u f q.val j)
        rw [← hq]
        rfl
  have hK (i : Fin (1+(m+1)*s)) : f (t+A.c i*h) (y (e i))=k (e i) := by
    change f (t+orderedPicardTime m c i*h) (y (e i))=k (e i)
    cases he : e i <;> simp [orderedPicardTime,e,y,k,he]
  have hs (i : Fin (1+(m+1)*s)) :
      slope A t h u f i=k (e i) :=
    picard_exact_sample_slope A t h u (y∘e) (k∘e) f hY hK i
  unfold step
  simp_rw [show orderedPicardTableau m a b c=A from rfl,hs]
  congr 2
  simpa [A,k,e] using (sum_picard_final_weight m b k)

end

end
end RKPartAHistory



namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual finite Picard convergence estimate. The local fixed-point existence and
confinement of both stage paths are separate steps in the endpoint. -/
theorem paper_picard_stage_error
    (a : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (t h : ℝ) (u : E) (f : ℝ → E → E) (Y : Fin s → E)
    (hNonneg : 0≤h) (L C K : ℝ) (hL : 0≤L) (hC : 0≤C) (hK : 0≤K)
    (hRow : ∀ i,(∑ j,|a i j|)≤K)
    (hStage : ∀ i, Y i = u+h • ∑ j,a i j • f (t+c j*h) (Y j))
    (hInit : ∀ i, ‖paperPicardStage a c t h u f 0 i-Y i‖≤C*h)
    (hLip : ∀ (r : ℕ) i, ‖f (t+c i*h) (paperPicardStage a c t h u f r i)-
        f (t+c i*h) (Y i)‖≤L*‖paperPicardStage a c t h u f r i-Y i‖) :
    ∀ (r : ℕ) i, ‖paperPicardStage a c t h u f r i-Y i‖≤C*h*(h*K*L)^r := by
  intro r
  induction r with
  | zero => simpa using hInit
  | succ r ih =>
      intro i
      let U (j : Fin s) := f (t+c j*h) (paperPicardStage a c t h u f r j) -
        f (t+c j*h) (Y j)
      have he : paperPicardStage a c t h u f (r+1) i - Y i =
          h • ∑ j,a i j • U j := by
        rw [paperPicardStage,hStage i]
        dsimp [U]
        simp only [smul_sub,Finset.sum_sub_distrib]
        abel
      have hB : 0≤L*(C*h*(h*K*L)^r) := by positivity
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hNonneg]
      calc
        _ ≤ h*∑ j,‖a i j • U j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hNonneg
        _ ≤ h*∑ j,|a i j| * (L*(C*h*(h*K*L)^r)) := by
          apply mul_le_mul_of_nonneg_left _ hNonneg
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hLip r j).trans (mul_le_mul_of_nonneg_left (ih j) hL)) (abs_nonneg _)
        _ ≤ h*(K*(L*(C*h*(h*K*L)^r))) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRow i) hB) hNonneg
        _ = _ := by rw [pow_succ]; ring

theorem actual_picard_output_error
    (m : ℕ) (a : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    (t h : ℝ) (u : E) (f : ℝ → E → E) (Y : Fin s → E)
    (hNonneg : 0≤h) (L C K : ℝ) (hL : 0≤L) (hC : 0≤C) (hK : 0≤K)
    (hRow : ∀ i,(∑ j,|a i j|)≤K)
    (hStage : ∀ i,Y i=u+h • ∑ j,a i j • f (t+c j*h) (Y j))
    (hInit : ∀ i, ‖paperPicardStage a c t h u f 0 i-Y i‖≤C*h)
    (hLip : ∀ (r : ℕ) i, ‖f (t+c i*h) (paperPicardStage a c t h u f r i)-
        f (t+c i*h) (Y i)‖≤L*‖paperPicardStage a c t h u f r i-Y i‖) :
    ‖step (orderedPicardTableau m a b c) t h u f -
      (u+h • ∑ j,b j • f (t+c j*h) (Y j))‖ ≤
      ((∑ j,|b j|) * L*C*(K*L)^m)*h^(m+2) := by
  have hStages := paper_picard_stage_error a c t h u f Y hNonneg L C K hL hC hK hRow hStage hInit hLip m
  rw [ordered_picard_actual_step]
  have e :
      (u+h • ∑ j,b j • f (t+c j*h) (paperPicardStage a c t h u f m j))-
        (u+h • ∑ j,b j • f (t+c j*h) (Y j)) =
      h • ∑ j,b j • (f (t+c j*h) (paperPicardStage a c t h u f m j)-f (t+c j*h) (Y j)) := by
    simp only [smul_sub,Finset.sum_sub_distrib]
    abel
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hNonneg]
  calc
    _ ≤ h*∑ j,‖b j • (f (t+c j*h) (paperPicardStage a c t h u f m j)-f (t+c j*h) (Y j))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hNonneg
    _ ≤ h*∑ j,|b j| * (L*(C*h*(h*K*L)^m)) := by
      apply mul_le_mul_of_nonneg_left _ hNonneg
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hLip m j).trans
        (mul_le_mul_of_nonneg_left (hStages j) hL)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,pow_add,show h*K*L=h*(K*L) by ring,mul_pow]; ring

end
end RKPartAHistory

#print axioms RKPartAHistory.corrected_gauss_D
#print axioms RKPartAHistory.ordered_picard_actual_step
#print axioms RKPartAHistory.actual_picard_output_error



namespace RKPartAHistory
open Set Metric
open scoped BigOperators InnerProductSpace Matrix NNReal
noncomputable section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def paperPicardMap (a : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (t h : ℝ) (u : E) (f : ℝ → E → E) (Y : Fin s → E) (i : Fin s) : E :=
  u+h • ∑ j,a i j • f (t+c j*h) (Y j)

theorem actual_comparison_stage_family_in_product_ball
    (a : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (t h R K L M Cp : ℝ) (u : E) (f : ℝ → E → E)
    (hh : 0≤h) (hR : 0<R) (hK : 0≤K) (hL : 0≤L) (hM : 0≤M) (hCp : 0≤Cp)
    (hRow : ∀ i,(∑ j,|a i j|)≤K) (hc : ∀ i,|c i|≤Cp)
    (hMax : ∀ i x, ‖x-u‖≤R → ‖f (t+c i*h) x‖≤M)
    (hMax0 : ‖f t u‖≤M)
    (hLip : ∀ i x y, ‖x-u‖≤R → ‖y-u‖≤R →
      ‖f (t+c i*h) x-f (t+c i*h) y‖≤L*‖x-y‖)
    (hIn : h*K*M≤R) (hPred : h*Cp*M≤R)
    (hSmall : h*K*L<1) :
    ∃ Y : Fin s → E,
      (∀ i,Y i=u+h • ∑ j,a i j • f (t+c j*h) (Y j)) ∧
      (∀ i,‖Y i-u‖≤h*K*M) ∧
      (∀ r i,‖paperPicardStage a c t h u f r i-u‖≤R) ∧
      (∀ i,‖paperPicardStage a c t h u f 0 i-Y i‖≤(Cp+K)*M*h) ∧
      ∀ r i, ‖f (t+c i*h) (paperPicardStage a c t h u f r i) -
        f (t+c i*h) (Y i)‖≤L*‖paperPicardStage a c t h u f r i-Y i‖ := by
  classical
  let base : Fin s → E := fun _ => u
  let S : Set (Fin s → E) := closedBall base R
  let Φ := paperPicardMap a c t h u f
  have hBelong (Y : Fin s → E) : Y∈S ↔ ∀ i,‖Y i-u‖≤R := by
    change dist Y base≤R ↔ _
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hR.le]
    rfl
  have hΦ (Y : Fin s → E) (hY : Y∈S) (i : Fin s) : ‖Φ Y i-u‖≤h*K*M := by
    change ‖u+h • (∑ j,a i j • f (t+c j*h) (Y j))-u‖≤_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh,mul_assoc h K M]
    apply mul_le_mul_of_nonneg_left _ hh
    calc
      _ ≤ ∑ j, ‖a i j • f (t+c j*h) (Y j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, |a i j| * M := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMax j (Y j) ((hBelong Y).mp hY j)) (abs_nonneg _)
      _ ≤ K*M := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hRow i) hM
  have hMap : MapsTo Φ S S := fun Y hY => (hBelong _).2 (fun i => (hΦ _ hY i).trans hIn)
  have hΦLip (Y Z : Fin s → E) (hY : Y∈S) (hZ : Z∈S) :
      ‖Φ Y-Φ Z‖≤(h*K*L)*‖Y-Z‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he : (Φ Y-Φ Z) i = h • ∑ j,a i j •
        (f (t+c j*h) (Y j)-f (t+c j*h) (Z j)) := by
      change (u+h • (∑ j,a i j • f (t+c j*h) (Y j)))-
        (u+h • (∑ j,a i j • f (t+c j*h) (Z j))) = _
      simp only [smul_sub,Finset.sum_sub_distrib]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh).trans
    have hA : L*‖Y-Z‖≥0 := by positivity
    calc
      _ ≤ h*∑ j,|a i j| * (L*‖Y-Z‖) := by
        apply mul_le_mul_of_nonneg_left _ hh
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (hLip j _ _ ((hBelong Y).mp hY j) ((hBelong Z).mp hZ j)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y-Z) j) hL)
      _ ≤ h*(K*(L*‖Y-Z‖)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRow i) hA) hh
      _ = _ := by ring
  let rate : ℝ≥0 := ⟨h*K*L,by positivity⟩
  have hContraction : ContractingWith rate (hMap.restrict Φ S S) := by
    refine ⟨hSmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro Y Z
    change dist (Φ Y) (Φ Z)≤(rate:ℝ)*dist Y.val Z.val
    simpa only [dist_eq_norm,rate] using hΦLip Y Z Y.property Z.property
  have hb : base∈S := mem_closedBall_self hR.le
  obtain ⟨Y,hY,hYfix,_,_⟩ := hContraction.exists_fixedPoint' isClosed_closedBall.isComplete hMap hb
    (edist_ne_top base (Φ base))
  have hYeq (i : Fin s) : Y i=u+h • ∑ j,a i j • f (t+c j*h) (Y j) :=
    congrFun (show Y=Φ Y from hYfix.symm) i
  have hYb (i : Fin s) : ‖Y i-u‖≤h*K*M := by
    rw [hYeq i]
    change ‖Φ Y i-u‖≤_
    exact hΦ Y hY i
  have hPredBound (i : Fin s) : ‖paperPicardStage a c t h u f 0 i-u‖≤h*Cp*M := by
    rw [paperPicardStage,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hc i) hMax0 (norm_nonneg _) hCp) hh).trans_eq (by ring)
  have hPicB (r : ℕ) : paperPicardStage a c t h u f r ∈ S := by
    induction r with
    | zero => exact (hBelong _).2 (fun i => (hPredBound i).trans hPred)
    | succ r ih => exact hMap ih
  refine ⟨Y,hYeq,hYb,fun r i => (hBelong _).mp (hPicB r) i,?_,?_⟩
  · intro i
    calc
      _ ≤ ‖paperPicardStage a c t h u f 0 i-u‖+‖u-Y i‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ h*Cp*M+h*K*M := by rw [norm_sub_rev u]; exact add_le_add (hPredBound i) (hYb i)
      _ = _ := by ring
  · intro r i
    exact hLip i _ _ ((hBelong _).mp (hPicB r) i) ((hBelong _).mp hY i)

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_comparison_stage_family_in_product_ball



namespace RKPartAHistory
open Polynomial
open scoped BigOperators
noncomputable section

/-- A uniform coefficient bound from the actual finite Lagrange cardinal basis. -/
theorem finite_interpolation_coefficient_bound
    {s : ℕ} (c : Fin s → ℝ) (hc : Function.Injective c) :
    ∃ C : ℝ, 0<C ∧ ∀ p : ℝ[X], p.degree<(s:WithBot ℕ) →
      ∀ A : ℝ, 0≤A → (∀ i, |p.eval (c i)|≤A) →
        ∀ j : ℕ, |p.coeff j|≤C*A := by
  classical
  let f (i : Fin s) := gaussCardinal c i
  let C₀ (i : Fin s) := ∑ j ∈ (f i).support, |(f i).coeff j|
  let Cbound := 1+∑ i,C₀ i
  have hC₀ (i : Fin s) : 0≤C₀ i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0<Cbound := by dsimp [Cbound]; positivity
  have hcf (i : Fin s) (j : ℕ) : |(f i).coeff j|≤C₀ i := by
    by_cases h : j∈(f i).support
    · exact Finset.single_le_sum (fun k _ => abs_nonneg ((f i).coeff k)) h
    · have hz : (f i).coeff j=0 := by
        by_contra hz
        exact h (Polynomial.mem_support_iff.mpr hz)
      rw [hz,abs_zero]
      exact hC₀ i
  refine ⟨Cbound,hC,?_⟩
  intro p hp A hA hNode j
  have he : p=∑ i,C (p.eval (c i))*f i := by
    have he := Lagrange.eq_interpolate (s:=Finset.univ) hc.injOn
      (show p.degree<(Finset.univ : Finset (Fin s)).card from by simpa using hp)
    simpa [f,gaussCardinal,Lagrange.interpolate] using he
  have hcj : p.coeff j = ∑ i,p.eval (c i)*(f i).coeff j := by
    conv_lhs => rw [he,Polynomial.finset_sum_coeff]
    simp only [coeff_C_mul]
  rw [hcj]
  calc
    _ ≤ ∑ i, |p.eval (c i)*(f i).coeff j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, A*C₀ i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hNode i) (hcf i j) (abs_nonneg _) hA
    _ ≤ Cbound*A := by rw [← Finset.mul_sum]; dsimp [Cbound]; nlinarith [hA]

end
end RKPartAHistory



namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def vecPolyEval (a : Fin (k+1) → E) (t : ℝ) : E :=
  ∑ i,t^i.val • a i

def vecPolyDerivEval (a : Fin (k+1) → E) (t : ℝ) : E :=
  ∑ i,((i.val:ℝ)*t^(i.val-1)) • a i

def vecPolyNormSquare (a : Fin (k+1) → E) : ℝ[X] :=
  ∑ i, ∑ j, C (⟪a i,a j⟫_ℝ) * X^(i.val+j.val)

theorem vecPolyNormSquare_correct (a : Fin (k+1) → E) (t : ℝ) :
    (vecPolyNormSquare a).eval t = ‖vecPolyEval a t‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold vecPolyNormSquare vecPolyEval
  simp only [Polynomial.eval_finset_sum,eval_C,eval_mul,eval_pow,eval_X,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add,real_inner_comm (a i) (a j)]
  ring

theorem vecPolyNormSquare_natDegree_le (a : Fin (k+1) → E) :
    (vecPolyNormSquare a).natDegree≤2*k := by
  unfold vecPolyNormSquare
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow,zero_add]
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem vec_monomial_deriv_product (i j : ℕ) (t : ℝ) :
    ((i+j:ℕ):ℝ)*t^(i+j-1) =
      (i:ℝ)*t^(i-1)*t^j + (j:ℝ)*t^(j-1)*t^i := by
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => simp
    | succ j =>
      have he : i.succ+j.succ-1=(i+j)+1 := by omega
      rw [he,pow_succ,pow_add]
      simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_succ,pow_succ]
      ring

theorem vecPolyNormSquare_deriv (a : Fin (k+1) → E) (t : ℝ) :
    (vecPolyNormSquare a).derivative.eval t =
      2*⟪vecPolyEval a t,vecPolyDerivEval a t⟫_ℝ := by
  unfold vecPolyNormSquare vecPolyEval vecPolyDerivEval
  simp only [derivative_sum,derivative_C_mul,derivative_X_pow,Polynomial.eval_finset_sum,
    eval_C,eval_mul,eval_X,eval_pow,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right]
  let B (i j : Fin (k+1)) := (t^i.val)*((j.val:ℝ)*t^(j.val-1))*⟪a i,a j⟫_ℝ
  have hSwap : (∑ i,∑ j,B j i) = ∑ i,∑ j,B i j := Finset.sum_comm
  have hP (i j : Fin (k+1)) :
      ⟪a i,a j⟫_ℝ * (((i.val+j.val:ℕ):ℝ)*t^(i.val+j.val-1)) =
      B j i+B i j := by
    rw [vec_monomial_deriv_product]
    dsimp [B]
    rw [real_inner_comm (a i) (a j)]
    ring
  calc
    _ = ∑ i,∑ j,(B j i+B i j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simpa [mul_assoc] using hP i j
    _ = 2*(∑ i,∑ j,B i j) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hSwap,← two_mul]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      dsimp [B]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end
end RKPartAHistory



namespace RKPartAHistory
open Polynomial Filter
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem polynomial_degree_deriv_of_natDegree_le
    {p : ℝ[X]} {k : ℕ} (hk : 0<k) (hp : p.natDegree≤k) :
    p.derivative.degree<(k:WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+1),zero_mul]

theorem scalar_norm_polynomial_const
    {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Fin (k+1) → E) :
    (vecPolyNormSquare a).coeff 0=‖a 0‖^2 := by
  rw [Polynomial.coeff_zero_eq_eval_zero,vecPolyNormSquare_correct]
  congr 1
  unfold vecPolyEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have h : i.val≠0 := fun h => hi (Fin.ext h)
    simp [zero_pow h]
  · simp

theorem scalar_norm_deriv_coeff_controls_nonconstant_coeff
    {p : ℝ[X]} (D : ℝ) (hD : 0≤D)
    (h : ∀ j, |p.derivative.coeff j|≤D) (j : ℕ) (hj : j≠0) :
    |p.coeff j|≤D := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hh := h n
  rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)] at hh
  have hn : (1:ℝ)≤(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hh' := (mul_le_mul_of_nonneg_left hn (abs_nonneg (p.coeff (n+1)))).trans hh
  simpa only [mul_one,Nat.succ_eq_add_one] using hh'

theorem scalar_norm_polynomial_bound_rescaled
    {k : ℕ} (p : ℝ[X]) (C h R : ℝ) (hC : 0≤C) (hh : 0<h) (hh₁ : h≤1) (hR : 1≤R)
    (hDeg : p.natDegree≤k) (hZero : p.coeff 0=0)
    (hCoeff : ∀ j : ℕ, j≠0 → |p.coeff j|≤C)
    (x : ℝ) (hx : |x|≤R) :
    |p.eval (x/h)|≤((k+1:ℕ):ℝ)*C*(R/h)^k := by
  classical
  have hseed : 1≤R/h := (le_div_iff₀ hh).mpr (by linarith)
  have hAbs : |x/h|≤R/h := by rw [abs_div,abs_of_pos hh]; exact div_le_div_of_nonneg_right hx hh.le
  have hCoeff' (j : ℕ) : |p.coeff j|≤C := by
    by_cases h : j=0
    · subst j; simpa [hZero] using hC
    · exact hCoeff j h
  have hv : p.eval (x/h)=∑ j ∈ Finset.range (k+1),p.coeff j*(x/h)^j := by
    conv_lhs => rw [p.as_sum_range' (k+1) (by omega)]
    simp only [Polynomial.eval_finset_sum,eval_monomial]
  rw [hv]
  calc
    _ ≤ ∑ j∈Finset.range (k+1), |p.coeff j*(x/h)^j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈Finset.range (k+1), C*(R/h)^k := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_pow]
      have hj' : j≤k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hPow := (pow_le_pow_left₀ (abs_nonneg _) hAbs _).trans
        (pow_le_pow_right₀ hseed hj')
      exact mul_le_mul (hCoeff' j) hPow (pow_nonneg (abs_nonneg _) _) hC
    _ = _ := by simp <;> ring

end
end RKPartAHistory

#print axioms RKPartAHistory.finite_interpolation_coefficient_bound
#print axioms RKPartAHistory.vecPolyNormSquare_deriv
#print axioms RKPartAHistory.scalar_norm_polynomial_bound_rescaled



namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scalarRescaledTrace (a : Fin (k+1) → E) (v : E) (R h : ℝ) : ℝ[X] :=
  ∑ i,C (((R/h)^i.val)*⟪v,a i⟫_ℝ)*X^i.val

theorem scalarRescaledTrace_eval (a : Fin (k+1) → E) (v : E) (R h t : ℝ) :
    (scalarRescaledTrace a v R h).eval t=⟪v,vecPolyEval a (R*t/h)⟫_ℝ := by
  unfold scalarRescaledTrace vecPolyEval
  simp only [eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [show R*t/h=R/h*t by ring,mul_pow]
  ring

theorem scalarRescaledTrace_coeff_one (hk : 0<k) (a : Fin (k+1) → E) (v : E) (R h : ℝ) :
    (scalarRescaledTrace a v R h).coeff 1=(R/h)*⟪v,a ⟨1,by omega⟩⟫_ℝ := by
  classical
  unfold scalarRescaledTrace
  rw [finset_sum_coeff,Finset.sum_eq_single (⟨1,by omega⟩:Fin (k+1))]
  · simp [coeff_C_mul_X_pow]
  · intro i _ hi
    have h : i.val≠1 := fun e => hi (Fin.ext e)
    rw [coeff_C_mul_X_pow]; simp [h,Ne.symm h]
  · simp

theorem scalarRescaledTrace_degree_lt (a : Fin (k+1) → E) (v : E) (R h : ℝ) :
    (scalarRescaledTrace a v R h).degree < ((k+1:ℕ):WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  unfold scalarRescaledTrace
  rw [finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow]
  have hne : i.val≠j := by have := i.isLt; omega
  simp [hne,Ne.symm hne]

theorem scaled_trace_coefficient_forces_large_radius
    (hk : 0<k) (v : E) (M ν : ℝ) (hM : 0≤M) (hν : 0<ν) :
    ∃ R : ℝ, 1≤R ∧ ∀ h : ℝ, 0<h → ∀ a : Fin (k+1) → E,
      ν ≤ |⟪v,a ⟨1,by omega⟩⟫_ℝ|/h →
      ¬ (∀ x : ℝ, |x|≤R → ‖vecPolyEval a (x/h)‖≤M) := by
  let c (i : Fin (k+1)) : ℝ := i.val/(k+1:ℕ)
  have hc : Function.Injective c := by
    intro i j h
    have hk' : ((k+1:ℕ):ℝ)≠0 := by positivity
    apply Fin.ext
    change (i.val:ℝ)/((k+1:ℕ):ℝ)=(j.val:ℝ)/((k+1:ℕ):ℝ) at h
    have he : (i.val:ℝ)=(j.val:ℝ) := by field_simp [hk'] at h; exact h
    exact_mod_cast he
  obtain ⟨C,hC,hCb⟩ := finite_interpolation_coefficient_bound c hc
  let R := 1+C*(‖v‖*M)/ν
  have hR : 1≤R := by
    dsimp [R]
    apply le_add_of_nonneg_right
    positivity
  refine ⟨R,hR,?_⟩
  intro h hh a hL hB
  have hV (i : Fin (k+1)) : |(scalarRescaledTrace a v R h).eval (c i)|≤‖v‖*M := by
    rw [scalarRescaledTrace_eval]
    have hc0 : 0≤c i := by dsimp [c]; positivity
    have hc1 : c i≤1 := by
      dsimp [c]
      apply (div_le_iff₀ (by positivity)).mpr
      norm_num
      exact_mod_cast i.isLt.le
    have hr : |R*c i|≤R := by rw [abs_of_nonneg (mul_nonneg (by linarith) hc0)]; nlinarith
    exact (abs_real_inner_le_norm v _).trans
      (mul_le_mul_of_nonneg_left (hB _ hr) (norm_nonneg _))
  have hcb := hCb (scalarRescaledTrace a v R h) (scalarRescaledTrace_degree_lt a v R h)
    (‖v‖*M) (by positivity) hV 1
  rw [scalarRescaledTrace_coeff_one hk,abs_mul,abs_of_nonneg (by positivity : 0≤R/h)] at hcb
  have hb : R*ν≤C*(‖v‖*M) := by
    apply (mul_le_mul_of_nonneg_left hL (by linarith)).trans
    convert hcb using 1 <;> ring
  have hEq : R*ν=ν+C*(‖v‖*M) := by
    dsimp [R]
    field_simp [ne_of_gt hν]
    <;> ring
  linarith

end
end RKPartAHistory

#print axioms RKPartAHistory.scaled_trace_coefficient_forces_large_radius



namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quantitative dimension-independent damping margin from the exact polynomial
trace estimates of the comparison method. Applying it still requires proving
the trace hypotheses from the actual projected slopes. -/
theorem projected_comparison_trace_forces_power_damping
    (hk : 0<k) (c : Fin (2*k) → ℝ) (hc : Function.Injective c)
    (u v : E) (Dconst ν : ℝ) (hDconst : 0≤Dconst) (hν : 0<ν) :
    ∃ A : ℝ, 0<A ∧ ∀ (h D : ℝ), 0<h → h≤1 → 0≤D →
      ∀ a : Fin (k+1) → E,
        a 0=u →
        ν≤|⟪v,a ⟨1,by omega⟩⟫_ℝ|/h →
        (∀ i, |(vecPolyNormSquare a).derivative.eval (c i)|≤Dconst*Real.sqrt D) →
        A*h^(4*k)≤D := by
  obtain ⟨Cb,hCb,hBound⟩ := finite_interpolation_coefficient_bound c hc
  let M := Real.sqrt (‖u‖^2+1)
  have hM : 0≤M := Real.sqrt_nonneg _
  obtain ⟨R,hR,hNoLarge⟩ := scaled_trace_coefficient_forces_large_radius hk v M ν hM hν
  let K := (((2*k+1:ℕ):ℝ)*Cb*Dconst)*R^(2*k)
  have hK : 0≤K := by dsimp [K]; positivity
  let A := (1/(K+1))^2
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro h D hh hh₁ hD a ha hSlope hNode
  by_contra! hSmall
  let p := vecPolyNormSquare a - Polynomial.C (‖u‖^2)
  have hp0 : p.coeff 0=0 := by
    dsimp [p]
    rw [coeff_sub,coeff_C_zero,scalar_norm_polynomial_const,ha,sub_self]
  have hpDeg : p.natDegree≤2*k := by
    dsimp [p]
    exact (natDegree_sub_le _ _).trans (max_le (vecPolyNormSquare_natDegree_le a) (by simp))
  have hpder : p.derivative=(vecPolyNormSquare a).derivative := by
    dsimp [p]
    rw [derivative_sub,derivative_C,sub_zero]
  have hdegree : p.derivative.degree < ((2*k:ℕ):WithBot ℕ) :=
    polynomial_degree_deriv_of_natDegree_le (by omega) hpDeg
  have hb := hBound p.derivative hdegree (Dconst*Real.sqrt D) (by positivity)
    (by simpa [hpder] using hNode)
  have hpCoeff (j : ℕ) (hj : j≠0) : |p.coeff j|≤Cb*(Dconst*Real.sqrt D) :=
    scalar_norm_deriv_coeff_controls_nonconstant_coeff (p:=p) _ (by positivity) hb j hj
  have hS : Real.sqrt D≤(1/(K+1))*h^(2*k) := by
    have hnon : 0≤(1/(K+1))*h^(2*k) := by positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hnon).mp
    rw [Real.sq_sqrt hD]
    have he : ((1/(K+1))*h^(2*k))^2=A*h^(4*k) := by
      dsimp [A]
      rw [mul_pow,← pow_mul]
      ring_nf
    exact hSmall.le.trans_eq he.symm
  apply hNoLarge h hh a hSlope
  intro x hx
  have hPoly := scalar_norm_polynomial_bound_rescaled p (Cb*(Dconst*Real.sqrt D)) h R
    (by positivity) hh hh₁ hR hpDeg hp0 hpCoeff x hx
  have H : (((2*k+1:ℕ):ℝ)* (Cb*(Dconst*Real.sqrt D))*(R/h)^(2*k)) ≤ 1 := by
    calc
      _ ≤ (((2*k+1:ℕ):ℝ)*(Cb*(Dconst*((1/(K+1))*h^(2*k))))*(R/h)^(2*k)) := by
        gcongr
      _ = K/(K+1) := by
        dsimp [K]
        rw [div_pow]
        field_simp [ne_of_gt hh,ne_of_gt (by positivity : 0<K+1)]
        <;> ring
      _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hPoly1 := hPoly.trans H
  have hv :
      p.eval (x/h)=‖vecPolyEval a (x/h)‖^2-‖u‖^2 := by
    dsimp [p]
    rw [eval_sub,eval_C,vecPolyNormSquare_correct]
  rw [hv] at hPoly1
  apply (sq_le_sq₀ (norm_nonneg _) hM).mp
  change ‖vecPolyEval a (x/h)‖^2≤(Real.sqrt (‖u‖^2+1))^2
  rw [Real.sq_sqrt (by positivity)]
  linarith [le_abs_self (‖vecPolyEval a (x/h)‖^2-‖u‖^2)]

end
end RKPartAHistory

#print axioms RKPartAHistory.projected_comparison_trace_forces_power_damping




namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stageMatrixAction (A : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → E) (i : Fin s) : E :=
  ∑ j,A i j • x j

theorem stageMatrixAction_mul (A B : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → E) (i : Fin s) :
    stageMatrixAction (A*B) x i=stageMatrixAction A (stageMatrixAction B x) i := by
  unfold stageMatrixAction
  simp_rw [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

theorem projection_pairing_eq_actual_remainder_norm
    (P : Matrix (Fin s) (Fin s) ℝ) (hSym : ∀ i j,P i j=P j i)
    (hId : P*P=P) (K : Fin s → E) :
    pairing (fun i j => P i j) K =
      ∑ i,‖stageMatrixAction P K i‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq,stageMatrixAction]
  unfold pairing
  simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  have he (i j : Fin s) : (∑ l,P l i*P l j)=P i j := by
    have h := congrFun (congrFun hId i) j
    change (∑ l,P i l*P l j)=P i j at h
    rw [← h]
    exact Finset.sum_congr rfl (fun l _ => by rw [hSym l i])
  calc
    _ = ∑ i,∑ j, (∑ l,P l i*P l j)*⟪K i,K j⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [he]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      calc
        _ = ∑ i,∑ l,∑ j,P l i*P l j*⟪K i,K j⟫_ℝ := by
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring

theorem comparison_actual_implicit_dissipation
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (h : ℝ) (u : E)
    (K Y : Fin s → E) (P : Matrix (Fin s) (Fin s) ℝ)
    (hY : ∀ i,Y i=u+h • stageMatrixAction A K i)
    (hM : ∀ i j, m A b i j=P i j) (hSym : ∀ i j,P i j=P j i) (hId : P*P=P) :
    ‖u‖^2-‖u+h • ∑ i,b i • K i‖^2 =
      2*h*(∑ i,b i*(-⟪Y i,K i⟫_ℝ))+h^2*(∑ i,‖stageMatrixAction P K i‖^2) := by
  have hE := energy A b u h K
  have hh : pairing (m A b) K = ∑ i,‖stageMatrixAction P K i‖^2 := by
    unfold pairing
    simp_rw [hM]
    exact projection_pairing_eq_actual_remainder_norm P hSym hId K
  have hYY (i : Fin s) : u+h • (∑ j,A i j • K j)=Y i := (hY i).symm
  change _ = 2*h*(∑ i,b i*⟪u+h • (∑ j,A i j • K j),K i⟫_ℝ)-h^2*pairing (m A b) K at hE
  simp_rw [hYY] at hE
  rw [hh] at hE
  have he : (∑ i,b i*(-⟪Y i,K i⟫_ℝ)) = -(∑ i,b i*⟪Y i,K i⟫_ℝ) := by
    simp [Finset.sum_neg_distrib]
  rw [he]
  linarith

end
end RKPartAHistory




namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ}

theorem low_modal_projection_has_actual_coefficient_matrix (c : Fin s → ℝ) :
    ∃ coef : Fin k → Fin s → ℝ, ∀ i j,
      ((1 : Matrix (Fin s) (Fin s) ℝ)-modalProjection c k) i j =
        ∑ r : Fin k, coef r j*(c i)^r.val := by
  classical
  let V := lowStagePolynomials c k
  let e := EuclideanSpace.basisFun (Fin s) ℝ
  have hlow (j : Fin s) : V.starProjection (e j) ∈ V := by
    rw [Submodule.starProjection_apply]
    exact (V.orthogonalProjection (e j)).property
  have hslot (j : Fin s) :
      ∃ w : Fin k → ℝ, ∑ r,w r • WithLp.toLp 2 (nodePower c r.val) = V.starProjection (e j) := by
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hlow j)
  choose coef hcoef using hslot
  refine ⟨fun r j => coef j r,?_⟩
  intro i j
  have hcoef : ⟪e i,V.starProjection (e j)⟫_ℝ =
      ∑ r : Fin k, coef j r*(c i)^r.val := by
    rw [← hcoef j,inner_sum]
    simp [e,nodePower,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  rw [← hcoef,show V.starProjection = 1-(Vᗮ).starProjection by
    rw [Submodule.starProjection_orthogonal']; abel]
  change ((1 : Matrix (Fin s) (Fin s) ℝ)-modalProjection c k) i j =
    ⟪e i,(e j)-(Vᗮ).starProjection (e j)⟫_ℝ
  rw [Matrix.sub_apply,inner_sub_right]
  congr 1
  simp [e,Matrix.one_apply,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

end
end RKPartAHistory





namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_trace_samples_from_comparison_energy
    (A : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) (h D Kb Yb β row : ℝ)
    (q : Fin (k+1) → E) (Y K r : Fin s → E)
    (hh : 0≤h) (hh₁ : h≤1) (hD : 0≤D) (hD₁ : D≤1)
    (hβ : 0<β) (hB : ∀ i,β≤b i)
    (hKb : 0≤Kb) (hYb : 0≤Yb) (hrow : 0≤row)
    (hA : ∀ i,(∑ j,|A i j|)≤row)
    (hK : ∀ i,‖K i‖≤Kb) (hY : ∀ i,‖Y i‖≤Yb)
    (hRad : ∀ i, ⟪Y i,K i⟫_ℝ≤0)
    (hE : D=2*h*(∑ i,b i*(-⟪Y i,K i⟫_ℝ))+h^2*(∑ i,‖r i‖^2))
    (hq : ∀ i, Y i-vecPolyEval q (c i)=h • stageMatrixAction A r i)
    (hq' : ∀ i, h • K i-vecPolyDerivEval q (c i)=h • r i) :
    ∀ i, |(vecPolyNormSquare q).derivative.eval (c i)| ≤
      2*(1/(2*β)+row*Kb+Yb+row)*Real.sqrt D := by
  classical
  intro i
  let d (j : Fin s) := -⟪Y j,K j⟫_ℝ
  have hd (j) : 0≤d j := neg_nonneg.mpr (hRad j)
  have hb (j) : 0≤b j := hβ.le.trans (hB j)
  have hs (j : Fin s) : h*‖r j‖≤Real.sqrt D := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD,mul_pow]
    have hsum : ‖r j‖^2≤∑ j,‖r j‖^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (‖r j‖)) (Finset.mem_univ j)
    have he := mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
    have hPos : 0≤2*h*(∑ j,b j*d j) := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hb j) (hd j))
    change D=2*h*(∑ j,b j*d j)+h^2*(∑ j,‖r j‖^2) at hE
    linarith
  have hds : h*d i≤(1/(2*β))*Real.sqrt D := by
    have hPos : 0≤h^2*(∑ j,‖r j‖^2) := by positivity
    have hsum : b i*d i≤∑ j,b j*d j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hb j) (hd j)) (Finset.mem_univ i)
    have hrad := mul_le_mul_of_nonneg_left hsum (show 0≤2*h by positivity)
    have hβi := mul_le_mul_of_nonneg_right (hB i) (hd i)
    have hrad' := mul_le_mul_of_nonneg_left hβi (show 0≤2*h by positivity)
    have hD' : D≤Real.sqrt D := by
      have hh := Real.sq_sqrt hD
      have hd0 := Real.sqrt_nonneg D
      have hd1 : Real.sqrt D≤1 := by nlinarith
      nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd1)]
    have he : h*d i ≤ Real.sqrt D/(2*β) := by
      apply (le_div_iff₀ (by positivity)).2
      change D=2*h*(∑ j,b j*d j)+h^2*(∑ j,‖r j‖^2) at hE
      nlinarith
    convert he using 1 <;> ring
  have hrt : ‖Y i-vecPolyEval q (c i)‖≤row*Real.sqrt D := by
    rw [hq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    unfold stageMatrixAction
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j,|A i j| * Real.sqrt D := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs,show h*(|A i j| * ‖r j‖)=|A i j| * (h*‖r j‖) by ring]
        exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA i) (Real.sqrt_nonneg _)
  have hp' : ‖h • K i-vecPolyDerivEval q (c i)‖≤Real.sqrt D := by
    rw [hq',norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    exact hs i
  have hQ : ‖vecPolyEval q (c i)‖≤Yb+row := by
    have hqnorm := norm_add_le (vecPolyEval q (c i)-Y i) (Y i)
    rw [sub_add_cancel,norm_sub_rev] at hqnorm
    have hd1 : Real.sqrt D≤1 := by nlinarith [Real.sq_sqrt hD,Real.sqrt_nonneg D]
    linarith [mul_le_mul_of_nonneg_left hd1 hrow,hY i]
  have hQdiff :
      ⟪vecPolyEval q (c i),vecPolyDerivEval q (c i)⟫_ℝ =
      h*⟪Y i,K i⟫_ℝ -
        (⟪Y i-vecPolyEval q (c i),h • K i⟫_ℝ +
         ⟪vecPolyEval q (c i),h • K i-vecPolyDerivEval q (c i)⟫_ℝ) := by
    rw [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    ring
  have hnKi : ‖h • K i‖≤Kb := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left (hK i) hh).trans (by simpa using mul_le_mul_of_nonneg_right hh₁ hKb)
  have h1 := (abs_real_inner_le_norm (Y i-vecPolyEval q (c i)) (h • K i)).trans
    (mul_le_mul hrt hnKi (norm_nonneg _) (by positivity))
  have h2 := (abs_real_inner_le_norm (vecPolyEval q (c i)) (h • K i-vecPolyDerivEval q (c i))).trans
    (mul_le_mul hQ hp' (norm_nonneg _) (by positivity))
  rw [vecPolyNormSquare_deriv,hQdiff,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [mul_assoc (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ht := (calc |(h*⟪Y i,K i⟫_ℝ) - (⟪Y i-vecPolyEval q (c i),h • K i⟫_ℝ + ⟪vecPolyEval q (c i),h • K i-vecPolyDerivEval q (c i)⟫_ℝ)| ≤ |h*⟪Y i,K i⟫_ℝ| + |⟪Y i-vecPolyEval q (c i),h • K i⟫_ℝ + ⟪vecPolyEval q (c i),h • K i-vecPolyDerivEval q (c i)⟫_ℝ| := by simpa using abs_sub_le (h*⟪Y i,K i⟫_ℝ) 0 _).trans (add_le_add_left (abs_add_le _ _) _)
  apply ht.trans
  rw [abs_mul,abs_of_nonneg hh,abs_of_nonpos (hRad i)]
  change h*d i+_≤_
  nlinarith [hds,h1,h2]

end
end RKPartAHistory

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem modalProjection_idem (c : Fin s → ℝ) (k : ℕ) :
    modalProjection c k * modalProjection c k = modalProjection c k := by
  classical
  let V := (lowStagePolynomials c k)ᗮ
  let P := modalProjection c k
  change P*P=P
  ext i j
  let x := fun a : Fin s => if a=j then (1:ℝ) else 0
  have hcol : P *ᵥ x = fun a => P a j := by
    ext a
    simp [Matrix.mulVec,dotProduct,x]
  have ha : ((P*P) *ᵥ x) i=(P *ᵥ x) i := by
    rw [← Matrix.mulVec_mulVec]
    simp only [P,modalProjection_action]
    have he : (WithLp.toLp 2 (fun i => (V.starProjection (WithLp.toLp 2 x)) i)
      : RKStageSpace s)=V.starProjection (WithLp.toLp 2 x) := rfl
    change (V.starProjection (WithLp.toLp 2 (P *ᵥ x))) i = (V.starProjection (WithLp.toLp 2 x)) i
    have hpx : P *ᵥ x = fun i => (V.starProjection (WithLp.toLp 2 x)) i := by
      funext i
      exact modalProjection_action c k x i
    rw [hpx,he]
    exact congrArg (fun y : RKStageSpace s => y i)
      (V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem _))
  simpa [Matrix.mulVec,dotProduct,x] using ha

def integratedProjectedTrace (u : E) (h : ℝ) (p : Fin k → E) : Fin (k+1) → E :=
  Fin.cases u (fun r => (h/((r.val:ℝ)+1)) • p r)

theorem integratedProjectedTrace_deriv (u : E) (h : ℝ) (p : Fin k → E) (t : ℝ) :
    vecPolyDerivEval (integratedProjectedTrace u h p) t = h • ∑ r : Fin k,t^r.val • p r := by
  unfold vecPolyDerivEval integratedProjectedTrace
  rw [Fin.sum_univ_succ,Finset.smul_sum]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_smul,zero_add,Fin.cases_succ,
    Fin.val_succ,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,smul_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  have hr : (r.val:ℝ)+1≠0 := by positivity
  field_simp [hr]
  <;> ring

theorem integratedProjectedTrace_eval (u : E) (h : ℝ) (p : Fin k → E) (t : ℝ) :
    vecPolyEval (integratedProjectedTrace u h p) t =
      u+h • ∑ r : Fin k,(t^(r.val+1)/((r.val:ℝ)+1)) • p r := by
  unfold vecPolyEval integratedProjectedTrace
  rw [Fin.sum_univ_succ,Finset.smul_sum]
  simp only [Fin.val_zero,pow_zero,Fin.cases_zero,one_smul,Fin.cases_succ,Fin.val_succ,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ring

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_trace_samples_from_comparison_energy
#print axioms RKPartAHistory.modalProjection_idem

namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem low_modal_constant_coefficient_sum
    (c : Fin s → ℝ) (hc : Function.Injective c) (hk : 0<k) (hks : k≤s)
    (coef : Fin k → Fin s → ℝ)
    (hcoef : ∀ i j, ((1 : Matrix (Fin s) (Fin s) ℝ)-modalProjection c k) i j
      = ∑ r : Fin k,coef r j*(c i)^r.val) :
    ∑ j,coef ⟨0,hk⟩ j=1 := by
  classical
  let p := monomialFromCoefficients (fun r : Fin k => ∑ j,coef r j)
  have hp : p.natDegree≤k-1 := by
    unfold p monomialFromCoefficients
    apply natDegree_sum_le_of_forall_le
    intro r _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  obtain ⟨C,hC,H⟩ := finite_interpolation_coefficient_bound c hc
  have hb (i : Fin s) : p.eval (c i)=1 := by
    have hh := congrFun (modalProjection_annihilates_low c k 0 hk) i
    change (∑ j,modalProjection c k i j*(c j)^0)=0 at hh
    simp only [pow_zero,mul_one] at hh
    simp only [p,monomialFromCoefficients,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← hcoef,Matrix.sub_apply]
    rw [Finset.sum_sub_distrib,hh,sub_zero]
    simp [Matrix.one_apply]
  have hdeg : (p-1).degree<(s:WithBot ℕ) := by
    have hn : (p-1).natDegree<s := by
      calc
        _ ≤ max p.natDegree (1:ℝ[X]).natDegree := natDegree_sub_le _ _
        _ < s := by simp; omega
    exact (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hn))
  have h := H (p-1) hdeg 0 (le_refl _) (fun i => by simp [hb i]) 0
  have hf : (p-1).coeff 0 =0 := abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))
  rw [coeff_sub, coeff_one_zero] at hf
  have h0 := monomialFromCoefficients_coeff (fun r : Fin k => ∑ j,coef r j) ⟨0,hk⟩
  change p.coeff 0 = _ at h0
  linarith

theorem low_modal_actual_trace_nonzero
    (coef : Fin k → Fin s → ℝ) (hk : 0<k) (hcoef : ∑ j,coef ⟨0,hk⟩ j=1)
    (K : Fin s → E) (v : E) (hv : v≠0) (ε : ℝ)
    (hK : ∀ j,‖K j-v‖≤ε)
    (hsmall : (∑ j,|coef ⟨0,hk⟩ j|)*ε≤‖v‖/2) :
    ‖v‖^2/2≤|⟪v,∑ j,coef ⟨0,hk⟩ j • K j⟫_ℝ| := by
  classical
  let r : Fin k := ⟨0,hk⟩
  let w := ∑ j,coef r j • K j
  have hv' : (∑ j,coef r j • v)=v := by
    rw [← Finset.sum_smul,hcoef,one_smul]
  have he : w-v=∑ j,coef r j • (K j-v) := by
    simp_rw [smul_sub,Finset.sum_sub_distrib,hv']
    rfl
  have hn : ‖w-v‖≤‖v‖/2 := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j,|coef r j| * ε := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hK j) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact hsmall
  have hi := (abs_real_inner_le_norm v (w-v)).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hi
  have hh := (abs_le.mp hi).1
  change _ ≤ |⟪v,w⟫_ℝ|
  exact (by nlinarith : ‖v‖^2/2≤⟪v,w⟫_ℝ).trans (le_abs_self _)

end
end RKPartAHistory

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_projected_stage_trace
    (c b : Fin s → ℝ) (hc : Function.Injective c) (hks : k≤s)
    (coef : Fin k → Fin s → ℝ)
    (hcoef : ∀ i j, ((1 : Matrix (Fin s) (Fin s) ℝ)-modalProjection c k) i j
      = ∑ r : Fin k,coef r j*(c i)^r.val)
    (u : E) (h : ℝ) (K Y : Fin s → E)
    (hY : ∀ i,Y i=u+h • stageMatrixAction (correctedGaussStage c b k) K i) :
    let A := correctedGaussStage c b k
    let r := stageMatrixAction (modalProjection c k) K
    let p := fun d : Fin k => ∑ j,coef d j • K j
    let q := integratedProjectedTrace u h p
    (∀ i, Y i-vecPolyEval q (c i)=h • stageMatrixAction A r i) ∧
      (∀ i,h • K i-vecPolyDerivEval q (c i)=h • r i) := by
  classical
  dsimp only
  let P := modalProjection c k
  let A := correctedGaussStage c b k
  let p : Fin k → E := fun d => ∑ j,coef d j • K j
  let r := stageMatrixAction P K
  let Q := stageMatrixAction ((1 : Matrix (Fin s) (Fin s) ℝ)-P) K
  have hQ (i : Fin s) : Q i=∑ d : Fin k,(c i)^d.val • p d := by
    unfold Q stageMatrixAction p
    simp_rw [P,hcoef,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun j _ => by rw [mul_comm]))
  have hs (i : Fin s) : K i=Q i+r i := by
    change _ = (∑ j,((1 : Matrix (Fin s) (Fin s) ℝ)-P) i j • K j)+∑ j,P i j • K j
    rw [← Finset.sum_add_distrib]
    simpa [Matrix.sub_apply,sub_smul,Matrix.one_apply,ite_smul] 
  have ha (i : Fin s) :
      stageMatrixAction A Q i=∑ d : Fin k,((c i)^(d.val+1)/((d.val:ℝ)+1)) • p d := by
    unfold stageMatrixAction
    simp_rw [hQ,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_smul]
    rw [corrected_gauss_C c b hc k d.val (by omega) d.isLt i]
  have ha' (i : Fin s) : stageMatrixAction A K i=stageMatrixAction A Q i+stageMatrixAction A r i := by
    unfold stageMatrixAction
    rw [← Finset.sum_add_distrib]
    simp_rw [← smul_add,← hs]
  constructor
  · intro i
    rw [hY,integratedProjectedTrace_eval]
    change (u+h • stageMatrixAction A K i)-(u+h • _) = _
    rw [← ha i,ha',smul_add]
    abel
  · intro i
    rw [integratedProjectedTrace_deriv]
    change h • K i-h • (∑ d : Fin k,(c i)^d.val • p d)=h • r i
    rw [← hQ,← smul_sub]
    congr 1
    rw [hs i]
    abel

end
end RKPartAHistory

#print axioms RKPartAHistory.low_modal_constant_coefficient_sum
#print axioms RKPartAHistory.low_modal_actual_trace_nonzero
#print axioms RKPartAHistory.actual_projected_stage_trace

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projected_implicit_step_power_damping
    (hk : 0<k) (c b : Fin (2*k) → ℝ) (hc : Function.Injective c)
    (hMo : ∀ j : ℕ, j<2*(2*k) → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (u v : E) (hv : v≠0) (β row Kb Yb : ℝ) (hβ : 0<β) (hB : ∀ i,β≤b i)
    (hRow : 0≤row) (hKb : 0≤Kb) (hYb : 0≤Yb)
    (hA : ∀ i,(∑ j,|correctedGaussStage c b k i j|)≤row) :
    ∃ A ε : ℝ, 0<A ∧ 0<ε ∧
      ∀ (h : ℝ) (Y K : Fin (2*k) → E), 0<h → h≤1 →
        (∀ i,Y i=u+h • stageMatrixAction (correctedGaussStage c b k) K i) →
        (∀ i,⟪Y i,K i⟫_ℝ≤0) →
        (∀ i,‖Y i‖≤Yb) → (∀ i,‖K i‖≤Kb) → (∀ i,‖K i-v‖≤ε) →
        A*h^(4*k)≤‖u‖^2-‖u+h • ∑ i,b i • K i‖^2 := by
  obtain ⟨coef,hcoef⟩ := low_modal_projection_has_actual_coefficient_matrix (k:=k) c
  have hcs := low_modal_constant_coefficient_sum c hc hk (by omega) coef hcoef
  let Cb := ∑ j,|coef ⟨0,hk⟩ j|
  have hCb : 0≤Cb := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let ε := ‖v‖/(2*(Cb+1))
  have hε : 0<ε := div_pos (norm_pos_iff.mpr hv) (by positivity)
  have hεsmall : Cb*ε≤‖v‖/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dsimp [ε]
    have hden : 0<2*(Cb+1) := by positivity
    have ht : Cb*‖v‖≤(Cb+1)*‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    field_simp [ne_of_gt hden]
    nlinarith
  let U := 2*(1/(2*β)+row*Kb+Yb+row)
  let ν := ‖v‖^2/2
  have hν : 0<ν := by dsimp [ν]; exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) (by norm_num)
  obtain ⟨A,hApos,HD⟩ :=
    projected_comparison_trace_forces_power_damping hk c hc u v U ν (by dsimp [U]; positivity) hν
  refine ⟨min A 1,ε,lt_min hApos zero_lt_one,hε,?_⟩
  intro h Y K hh hh₁ hY hRad hYn hKn hNear
  let D := ‖u‖^2-‖u+h • ∑ i,b i • K i‖^2
  let P := modalProjection c k
  let r := stageMatrixAction P K
  let p : Fin k → E := fun d=>∑ j,coef d j • K j
  let q := integratedProjectedTrace u h p
  have hE : D = 2*h*(∑ i,b i*(-⟪Y i,K i⟫_ℝ))+h^2*(∑ i,‖r i‖^2) :=
    comparison_actual_implicit_dissipation _ b h u K Y P hY
      (fun i j => corrected_gauss_energy_matrix (by omega) c b hc (fun i => hβ.trans_le (hB i))
        hMo k i j) (modalProjection_symmetric c k) (modalProjection_idem c k)
  have hD : 0≤D := by
    rw [hE]
    have hs : 0≤∑ i,b i*(-⟪Y i,K i⟫_ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hβ.le.trans (hB i)) (neg_nonneg.mpr (hRad i))
    positivity
  by_cases hD₁ : D≤1
  · obtain ⟨hQ,hQ'⟩ := actual_projected_stage_trace c b hc (by omega) coef hcoef u h K Y hY
    have hNode :=
      actual_trace_samples_from_comparison_energy _ b c h D Kb Yb β row q Y K r
        hh.le hh₁ hD hD₁ hβ hB hKb hYb hRow hA hKn hYn hRad hE hQ hQ'
    have hSlope : ν≤|⟪v,q ⟨1,by omega⟩⟫_ℝ|/h := by
      have hEq : (⟨1,by omega⟩ : Fin (k+1))=Fin.succ ⟨0,hk⟩ := rfl
      rw [hEq]
      change ν≤|⟪v,integratedProjectedTrace u h p (Fin.succ ⟨0,hk⟩)⟫_ℝ|/h
      simp only [integratedProjectedTrace,Fin.cases_succ,Fin.val_zero,Nat.cast_zero,zero_add,div_one,
        real_inner_smul_right,abs_mul,abs_of_pos hh,mul_div_cancel_left₀ _ (ne_of_gt hh)]
      exact low_modal_actual_trace_nonzero coef hk hcs K v hv ε hNear hεsmall
    change _≤D
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (HD h D hh hh₁ hD q rfl hSlope hNode)
  · change _≤D
    have he : h^(4*k)≤1 := pow_le_one₀ hh.le hh₁
    have hp : 0≤h^(4*k) := by positivity
    have hm := mul_le_mul_of_nonneg_right (min_le_right A 1) hp
    linarith

end
end RKPartAHistory

#print axioms RKPartAHistory.projected_implicit_step_power_damping

namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace Matrix
noncomputable section

theorem modalProjection_next_monomial_ne_zero
    {k : ℕ} (hk : 0<k) (c : Fin (2*k) → ℝ) (hc : Function.Injective c) :
    modalProjection c k *ᵥ nodePower c k ≠ 0 := by
  classical
  intro hn
  let V := lowStagePolynomials c k
  let x : RKStageSpace (2*k) := WithLp.toLp 2 (nodePower c k)
  have hp0 : Vᗮ.starProjection x=0 := by
    ext i
    exact (modalProjection_action c k (nodePower c k) i).symm.trans (congrFun hn i)
  have hx : x∈V := by
    have hh := V.starProjection_add_starProjection_orthogonal x
    rw [hp0,add_zero] at hh
    rw [← hh]
    exact V.starProjection_apply_mem _
  obtain ⟨coef,hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let p : ℝ[X] := monomialFromCoefficients coef - X^k
  have hdeg : p.degree < ((2*k:ℕ):WithBot ℕ) := by
    have hh : (monomialFromCoefficients coef).natDegree≤k-1 := by
      unfold monomialFromCoefficients
      apply natDegree_sum_le_of_forall_le
      intro r _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hN : p.natDegree≤k := by
      dsimp [p]
      exact (natDegree_sub_le _ _).trans (max_le (hh.trans (by omega)) (by simp))
    have ht : p.natDegree<2*k := hN.trans_lt (by omega)
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ht)
  have hEval (i : Fin (2*k)) : p.eval (c i)=0 := by
    let L : RKStageSpace (2*k) →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ i
    have hh := congrArg L hcoef
    simp only [map_sum,map_smul] at hh
    rw [show p.eval (c i)=(∑ r,coef r*(c i)^r.val)-(c i)^k by
      simp [p,monomialFromCoefficients,Polynomial.eval_finset_sum]]
    exact sub_eq_zero.mpr hh
  obtain ⟨C,hC,H⟩ := finite_interpolation_coefficient_bound c hc
  have hz := H p hdeg 0 (by norm_num) (fun i => by simp [hEval i]) k
  have hz' : p.coeff k=0 := abs_eq_zero.mp
    (le_antisymm (by simpa using hz) (abs_nonneg _))
  have hfirst : (monomialFromCoefficients coef).coeff k=0 := by
    unfold monomialFromCoefficients
    rw [finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    simp [coeff_C_mul_X_pow,show k≠j.val by omega]
  simp [p,hfirst] at hz'

theorem next_monomial_actual_defect_positive
    {k : ℕ} (hk : 0<k) (c : Fin (2*k) → ℝ) (hc : Function.Injective c) :
    0 < ∑ i,∑ j,modalProjection c k i j*(c i)^k*(c j)^k := by
  classical
  let P := modalProjection c k
  let K := nodePower c k
  have hPair := projection_pairing_eq_actual_remainder_norm P (modalProjection_symmetric c k)
    (modalProjection_idem c k) K
  have hEq : (∑ i,∑ j,P i j*(c i)^k*(c j)^k)=pairing (fun i j=>P i j) K := by
    unfold pairing
    simp only [K,nodePower,RCLike.inner_apply,conj_trivial,real_inner_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [show (∑ i,∑ j,modalProjection c k i j*(c i)^k*(c j)^k)=_ from hEq,hPair]
  have hN := modalProjection_next_monomial_ne_zero hk c hc
  have hI : ∃ i, stageMatrixAction P K i≠0 := by
    by_contra! H
    apply hN
    funext i
    simpa [P,K,stageMatrixAction,Matrix.mulVec,dotProduct,smul_eq_mul] using H i
  obtain ⟨i,hi⟩ := hI
  exact Finset.sum_pos' (fun j _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩

end
end RKPartAHistory

#print axioms RKPartAHistory.next_monomial_actual_defect_positive

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section

def triangularPartAField (k : ℕ) (t : ℝ) (x : RKStageSpace 2) : RKStageSpace 2 :=
  WithLp.toLp 2 ![t^k,t^k*(x 0-t^(k+1)/((k:ℝ)+1))]

def stageCoordTwo (i : Fin 2) : RKStageSpace 2 →ₗ[ℝ] ℝ :=
  PiLp.projₗ 2 _ i

theorem actual_picard_triangular_stage_y
    {k s : ℕ} (c : Fin s → ℝ) (A : Matrix (Fin s) (Fin s) ℝ) (h : ℝ)
    (m : ℕ) (i : Fin s) :
    paperPicardStage A c 0 h 0 (triangularPartAField k) (m+1) i 0 =
      h^(k+1) * ∑ j,A i j*(c j)^k := by
  classical
  rw [paperPicardStage]
  change stageCoordTwo 0 (0+h • ∑ j,A i j • triangularPartAField k (0+c j*h) _) = _
  simp only [map_add,map_zero,zero_add,map_smul,smul_eq_mul,map_sum]
  have he (j : Fin s) (v : RKStageSpace 2) :
      stageCoordTwo 0 (triangularPartAField k (c j*h) v)=(c j*h)^k := rfl
  simp_rw [he,mul_pow]
  have hs : (∑ j,A i j*(c j)^k*h^k)=(∑ j,A i j*(c j)^k)*h^k := (Finset.sum_mul ..).symm
  simp_rw [← mul_assoc]
  rw [hs,pow_succ]
  ring

theorem actual_picard_triangular_z_formula
    {k : ℕ} (hk : 0<k) (c b : Fin (2*k) → ℝ)
    (hc : Function.Injective c) (hb : ∀ i,0<b i) (h : ℝ) :
    step (orderedPicardTableau (4*k) (correctedGaussStage c b k) b c)
      0 h 0 (triangularPartAField k) 1 =
        (1/2:ℝ)*h^(2*k+2)*∑ i,∑ j,modalProjection c k i j*(c i)^k*(c j)^k := by
  classical
  let A := correctedGaussStage c b k
  rw [ordered_picard_actual_step]
  change stageCoordTwo 1 (0+h • ∑ i,b i • triangularPartAField k (0+c i*h)
    (paperPicardStage A c 0 h 0 (triangularPartAField k) (4*k) i)) = _
  simp only [map_add,map_zero,zero_add,map_smul,smul_eq_mul,map_sum]
  have hm : 4*k=(4*k-1)+1 := by omega
  have hy (i : Fin (2*k)) : paperPicardStage A c 0 h 0 (triangularPartAField k) (4*k) i 0 =
      h^(k+1)*∑ j,A i j*(c j)^k := by
    rw [show 4*k=(4*k-1)+1 by omega]
    exact actual_picard_triangular_stage_y c A h (4*k-1) i
  have he (i : Fin (2*k)) (v : RKStageSpace 2) :
      stageCoordTwo 1 (triangularPartAField k (c i*h) v)=
        (c i*h)^k*(v 0-(c i*h)^(k+1)/((k:ℝ)+1)) := rfl
  simp_rw [he,hy,mul_pow]
  have hG (i : Fin (2*k)) :
      (∑ j,gaussStageMatrix c i j*(c j)^k)=(c i)^(k+1)/((k:ℝ)+1) := by
    exact congrFun (gauss_collocation_C_all c hc k (by omega)) i
  have hA (i : Fin (2*k)) :
      (∑ j,A i j*(c j)^k)-(c i)^(k+1)/((k:ℝ)+1)=
        (∑ j,modalProjection c k i j*(c j)^k)/(2*b i) := by
    simp only [A,correctedGaussStage,add_mul,Finset.sum_add_distrib,hG,add_sub_cancel_left]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hTerm (i : Fin (2*k)) :
      b i*((c i)^k*h^k*(h^(k+1)*(∑ j,A i j*(c j)^k) -
        (c i)^(k+1)*h^(k+1)/((k:ℝ)+1))) =
      (1/2:ℝ)*(h^k*h^(k+1))*(∑ j,modalProjection c k i j*(c i)^k*(c j)^k) := by
    have hh : h^(k+1)*(∑ j,A i j*(c j)^k) -
        (c i)^(k+1)*h^(k+1)/((k:ℝ)+1) =
        h^(k+1)*((∑ j,A i j*(c j)^k)-(c i)^(k+1)/((k:ℝ)+1)) := by ring
    rw [hh,hA i]
    have hsum : (∑ j,modalProjection c k i j*(c i)^k*(c j)^k) =
        (c i)^k*(∑ j,modalProjection c k i j*(c j)^k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    rw [hsum]
    field_simp [ne_of_gt (hb i)]
    <;> ring
  simp_rw [hTerm]
  rw [← Finset.mul_sum,show 2*k+2=k+(k+1)+1 by omega,pow_succ,pow_add]
  ring

end
end RKPartAHistory

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section

def triangularPartAExact (k : ℕ) (t : ℝ) : RKStageSpace 2 :=
  WithLp.toLp 2 ![t^(k+1)/((k:ℝ)+1),0]

theorem triangular_partA_exact_initial (k : ℕ) : triangularPartAExact k 0=0 := by
  ext i
  fin_cases i <;> simp [triangularPartAExact]

theorem triangular_partA_exact_solves (k : ℕ) (t : ℝ) :
    HasDerivAt (triangularPartAExact k) (triangularPartAField k t (triangularPartAExact k t)) t := by
  have hA : HasDerivAt (fun h : ℝ => h^(k+1)/((k:ℝ)+1)) (t^k) t := by
    have hh := ((hasDerivAt_id t).pow (k+1)).div_const ((k:ℝ)+1)
    convert hh using 1
    simp only [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    field_simp [show (k:ℝ)+1≠0 by positivity]
  have hB : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 t := hasDerivAt_const t 0
  have hF : HasDerivAt (fun h : ℝ => ![h^(k+1)/((k:ℝ)+1),(0:ℝ)]) ![t^k,(0:ℝ)] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using hA
    · simpa using hB
  let L : (Fin 2 → ℝ) →L[ℝ] RKStageSpace 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have hh : HasDerivAt (fun x => L ![x^(k+1)/((k:ℝ)+1),0]) (L ![t^k,0]) t :=
    L.hasFDerivAt.comp_hasDerivAt t hF
  convert hh using 1
  ext i
  fin_cases i <;> simp [L,triangularPartAExact,triangularPartAField]

theorem partA_actual_triangular_defect_exact_and_positive
    {k : ℕ} (hk : 0<k) (c b : Fin (2*k) → ℝ)
    (hc : Function.Injective c) (hb : ∀ i,0<b i)
    : ∃ D : ℝ, 0<D ∧ ∀ h : ℝ,
      (step (orderedPicardTableau (4*k) (correctedGaussStage c b k) b c)
        0 h 0 (triangularPartAField k) 1 - triangularPartAExact k h 1) = D*h^(2*k+2) := by
  let D := (1/2:ℝ)*∑ i,∑ j,modalProjection c k i j*(c i)^k*(c j)^k
  have hD : 0<D := mul_pos (by norm_num) (next_monomial_actual_defect_positive hk c hc)
  refine ⟨D,hD,?_⟩
  intro h
  rw [actual_picard_triangular_z_formula hk c b hc hb h,
    show triangularPartAExact k h 1=0 by rfl,sub_zero]
  dsimp [D]
  ring

end
end RKPartAHistory
#print axioms RKPartAHistory.triangular_partA_exact_solves
#print axioms RKPartAHistory.partA_actual_triangular_defect_exact_and_positive

namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ}

def adjointPrimitive (p : ℝ[X]) : ℝ[X] :=
  C ((primitiveZero p).eval 1)-primitiveZero p

theorem adjointPrimitive_natDegree (p : ℝ[X]) :
    (adjointPrimitive p).natDegree≤p.natDegree+1 := by
  unfold adjointPrimitive
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (primitiveZero_degree_le _))

theorem corrected_gauss_D_polynomial (hs : 0<s) (c b : Fin s → ℝ)
    (hc : Function.Injective c) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (hks : k≤s) (p : ℝ[X]) (hp : p.natDegree<k) (i : Fin s) :
    (∑ l,b l*p.eval (c l)*correctedGaussStage c b k l i) =
      b i*(adjointPrimitive p).eval (c i) := by
  classical
  have hev (x : ℝ) : p.eval x=∑ j∈p.support,p.coeff j*x^j := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  simp_rw [hev,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have hD (j : ℕ) (hj : j∈p.support) :
      (∑ l,b l*(p.coeff j*(c l)^j)*correctedGaussStage c b k l i) =
      b i*(p.coeff j*(1-(c i)^(j+1))/((j:ℝ)+1)) := by
    have hlt := (le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans_lt hp
    rw [show (∑ l,b l*(p.coeff j*(c l)^j)*correctedGaussStage c b k l i) =
      p.coeff j * ∑ l,b l*(c l)^j*correctedGaussStage c b k l i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _=>by ring)]
    rw [corrected_gauss_D hs c b hc hb hMo k j (hlt.trans_le hks) hlt i]
    ring
  simp only [adjointPrimitive,primitiveZero,eval_sub,eval_C,eval_finset_sum,eval_mul,eval_pow,
    eval_X,one_pow,mul_one,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hD j hj]
  ring

theorem low_polynomial_dot_projected_column_zero (c : Fin s → ℝ)
    (p : ℝ[X]) (hp : p.natDegree<k) (j : Fin s) :
    ∑ i,p.eval (c i)*modalProjection c k i j=0 := by
  classical
  have hev (x : ℝ) : p.eval x=∑ l∈p.support,p.coeff l*x^l := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  simp_rw [hev,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l hl
  have hlt := (le_natDegree_of_ne_zero (mem_support_iff.mp hl)).trans_lt hp
  have he := congrFun (modalProjection_annihilates_low c k l hlt) j
  change (∑ i,modalProjection c k j i*(c i)^l)=0 at he
  simp_rw [show ∀ i, p.coeff l*(c i)^l*modalProjection c k i j =
    p.coeff l*(modalProjection c k j i*(c i)^l) by
      intro i; rw [modalProjection_symmetric c k i j]; ring]
  rw [← Finset.mul_sum,he,mul_zero]

end
end RKPartAHistory

#print axioms RKPartAHistory.corrected_gauss_D_polynomial
#print axioms RKPartAHistory.low_polynomial_dot_projected_column_zero

namespace RKPartAHistory
open Polynomial
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weightedStageTrace (c b : Fin s → ℝ) (p : ℝ[X]) (Y : Fin s → E) : E :=
  ∑ i,(b i*p.eval (c i)) • Y i

def inverseWeightedProjectedResidual (c b : Fin s → ℝ) (k : ℕ) (Y : Fin s → E) : Fin s → E :=
  fun i=>(b i)⁻¹ • stageMatrixAction (modalProjection c k) Y i

theorem weighted_trace_projected_residual_zero (c b : Fin s → ℝ) (hb : ∀ i,0<b i)
    (p : ℝ[X]) (hp : p.natDegree<k) (Y : Fin s → E) :
    weightedStageTrace c b p (inverseWeightedProjectedResidual c b k Y)=0 := by
  classical
  unfold weightedStageTrace inverseWeightedProjectedResidual stageMatrixAction
  simp_rw [smul_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_smul]
  have hc (i : Fin s) : b i*p.eval (c i)*(b i)⁻¹*modalProjection c k i j =
      p.eval (c i)*modalProjection c k i j := by
    field_simp [ne_of_gt (hb i)]
  simp_rw [hc]
  rw [low_polynomial_dot_projected_column_zero c p hp j,zero_smul]

theorem weighted_trace_actual_stage_matrix
    (hs : 0<s) (c b : Fin s → ℝ) (hc : Function.Injective c) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (hks : k≤s) (p : ℝ[X]) (hp : p.natDegree<k) (Y : Fin s → E) :
    weightedStageTrace c b p (stageMatrixAction (correctedGaussStage c b k) Y)
      =weightedStageTrace c b (adjointPrimitive p) Y := by
  classical
  unfold weightedStageTrace stageMatrixAction
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul,corrected_gauss_D_polynomial hs c b hc hb hMo hks p hp j]

theorem weighted_stage_trace_actual_jacobian_factor
    (c b : Fin s → ℝ) (p : ℝ[X]) (d : ℕ) (T : E →L[ℝ] E) (Y : Fin s → E) :
    weightedStageTrace c b p (fun i=>(c i)^d • T (Y i)) =
      T (weightedStageTrace c b (p*X^d) Y) := by
  classical
  unfold weightedStageTrace
  simp_rw [map_sum,map_smul,eval_mul,eval_pow,eval_X,smul_smul,mul_assoc]

inductive AdjointStageLetter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  | stage
  | jacobian (d : ℕ) (T : E →L[ℝ] E)

def AdjointStageLetter.cost : AdjointStageLetter E → ℕ
  | .stage => 1
  | .jacobian d _ => d

def orderStageWordCost : List (AdjointStageLetter E) → ℕ
  | [] => 0
  | a::w => a.cost+orderStageWordCost w

def orderStageWordAct (A : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ) :
    List (AdjointStageLetter E) → (Fin s → E) → (Fin s → E)
  | [],Y => Y
  | .stage::w,Y => stageMatrixAction A (orderStageWordAct A c w Y)
  | .jacobian d T::w,Y => fun i=>(c i)^d • T (orderStageWordAct A c w Y i)

theorem actual_rk_adjoint_word_cancellation
    (hs : 0<s) (c b : Fin s → ℝ) (hc : Function.Injective c) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (hks : k≤s) (Y : Fin s → E)
    (w : List (AdjointStageLetter E)) (p : ℝ[X]) (hp : p.natDegree+orderStageWordCost w<k) :
    weightedStageTrace c b p
      (orderStageWordAct (correctedGaussStage c b k) c w (inverseWeightedProjectedResidual c b k Y))=0 := by
  induction w generalizing p with
  | nil =>
    exact weighted_trace_projected_residual_zero c b hb p (by simpa [orderStageWordCost] using hp) Y
  | cons a w ih =>
    cases a with
    | stage =>
      have hp0 : p.natDegree<k := by
        simp only [orderStageWordCost,AdjointStageLetter.cost] at hp
        omega
      simp only [orderStageWordAct]
      rw [weighted_trace_actual_stage_matrix hs c b hc hb hMo hks p hp0]
      apply ih
      have he := adjointPrimitive_natDegree p
      simp only [orderStageWordCost,AdjointStageLetter.cost] at hp
      omega
    | jacobian d T =>
      simp only [orderStageWordAct]
      rw [weighted_stage_trace_actual_jacobian_factor,ih, map_zero]
      have he : (p*X^d).natDegree ≤ p.natDegree+d := by simpa using natDegree_mul_le (p:=p) (q:=X^d)
      simp only [orderStageWordCost,AdjointStageLetter.cost] at hp
      omega

end
end RKPartAHistory
#print axioms RKPartAHistory.actual_rk_adjoint_word_cancellation

namespace RKPartAHistory
open Polynomial MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def finiteFlowTaylor (a : Fin s → E) (t : ℝ) : E := ∑ j,t^j.val • a j

theorem finiteFlowTaylor_continuous (a : Fin s → E) : Continuous (finiteFlowTaylor a) := by
  unfold finiteFlowTaylor
  exact continuous_finset_sum _ (fun j _ => (continuous_id.pow _).smul continuous_const)

theorem finiteFlowTaylor_integral (a : Fin s → E) (t : ℝ) :
    (∫ x in (0:ℝ)..t, finiteFlowTaylor a x) =
      ∑ j,(t^(j.val+1)/((j.val:ℝ)+1)) • a j := by
  unfold finiteFlowTaylor
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_smul_const,integral_pow]
    simp
  · intro j _
    exact ((continuous_id.pow _).smul continuous_const).intervalIntegrable ..

theorem actual_gauss_flow_taylor_exact_stage (c : Fin s → ℝ)
    (hc : Function.Injective c) (h : ℝ) (i : Fin s) (a : Fin s → E) :
    h • stageMatrixAction (gaussStageMatrix c) (fun j=>finiteFlowTaylor a (c j*h)) i =
      ∫ x in (0:ℝ)..(c i*h),finiteFlowTaylor a x := by
  classical
  rw [finiteFlowTaylor_integral]
  unfold stageMatrixAction finiteFlowTaylor
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_pow,← mul_assoc]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  have hsum : (∑ l,h*gaussStageMatrix c i l*(c l)^j.val*h^j.val)=
      h*h^j.val*(∑ l,gaussStageMatrix c i l*(c l)^j.val) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _=>by ring)
  have he := congrFun (gauss_collocation_C_all c hc j.val j.isLt) i
  change (∑ l,gaussStageMatrix c i l*(c l)^j.val)=(c i)^(j.val+1)/((j.val:ℝ)+1) at he
  rw [hsum,he,pow_succ h]
  congr 1
  ring

theorem anchored_integral_actual_gauss_residual
    (c : Fin s → ℝ) (hc : Function.Injective c) (h : ℝ) (hh : 0≤h)
    (hc01 : ∀ i,c i∈Icc (0:ℝ) 1) (hRow : ℝ)
    (hRows : ∀ i,(∑ j,|gaussStageMatrix c i j|)≤hRow)
    (g : ℝ → E) (hg : ContinuousOn g (Icc 0 h)) (a : Fin s → E)
    (S : ℝ) (hS : 0≤S) (hTaylor : ∀ τ∈Icc (0:ℝ) h, ‖g τ-finiteFlowTaylor a τ‖≤S*τ^s) :
    ∀ i, ‖h • stageMatrixAction (gaussStageMatrix c) (fun j=>g (c j*h)) i -
      (∫ x in (0:ℝ)..(c i*h),g x)‖≤(1+hRow)*S*h^(s+1) := by
  classical
  intro i
  let R := fun x=>g x-finiteFlowTaylor a x
  have hNode (i : Fin s) : c i*h∈Icc (0:ℝ) h :=
    ⟨mul_nonneg (hc01 i).1 hh,by simpa using mul_le_mul_of_nonneg_right (hc01 i).2 hh⟩
  have hErr (τ : ℝ) (hτ : τ∈Icc (0:ℝ) h) : ‖R τ‖≤S*h^s :=
    (hTaylor τ hτ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.1 hτ.2 _) hS)
  have hContg : ContinuousOn g (uIcc 0 (c i*h)) := by
    rw [uIcc_of_le (hNode i).1]
    exact hg.mono (Icc_subset_Icc_right (hNode i).2)
  have hintg := hContg.intervalIntegrable (μ:=volume)
  have hinta := (finiteFlowTaylor_continuous a).intervalIntegrable (μ:=volume) 0 (c i*h)
  have hE : ∫ x in (0:ℝ)..(c i*h),R x = (∫ x in (0:ℝ)..(c i*h),g x) -
        (∫ x in (0:ℝ)..(c i*h),finiteFlowTaylor a x) :=
    intervalIntegral.integral_sub hintg hinta
  have hI : ‖∫ x in (0:ℝ)..(c i*h),R x‖≤S*h^s*h := by
    have he : ∀ x∈uIoc (0:ℝ) (c i*h),‖R x‖≤S*h^s := by
      rw [uIoc_of_le (hNode i).1]
      exact fun x hx=>hErr x ⟨hx.1.le,hx.2.trans (hNode i).2⟩
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const he
    rw [sub_zero,abs_of_nonneg (hNode i).1] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (hNode i).2 (by positivity))
  have hA : ‖h • stageMatrixAction (gaussStageMatrix c) (fun j=>R (c j*h)) i‖≤
      h*(hRow*(S*h^s)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    apply mul_le_mul_of_nonneg_left _ hh
    unfold stageMatrixAction
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j,|gaussStageMatrix c i j| * (S*h^s) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hErr _ (hNode j)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hRows i) (by positivity)
  have heq : h • stageMatrixAction (gaussStageMatrix c) (fun j=>g (c j*h)) i -
      (∫ x in (0:ℝ)..(c i*h),g x) =
      h • stageMatrixAction (gaussStageMatrix c) (fun j=>R (c j*h)) i -
      (∫ x in (0:ℝ)..(c i*h),R x) := by
    rw [hE,← actual_gauss_flow_taylor_exact_stage c hc h i a]
    simp only [R,stageMatrixAction,smul_sub,Finset.sum_sub_distrib]
    abel
  rw [heq]
  have hn := (norm_sub_le _ _).trans (add_le_add hA hI)
  rw [pow_succ]
  nlinarith only [hn]

end
end RKPartAHistory
#print axioms RKPartAHistory.anchored_integral_actual_gauss_residual

namespace RKPartAHistory
open Polynomial MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stageMatrixAction_actual_low_flow_taylor_zero
    (c : Fin s → ℝ) (h : ℝ) (a : Fin k → E) (i : Fin s) :
    stageMatrixAction (modalProjection c k) (fun j=>finiteFlowTaylor a (c j*h)) i=0 := by
  classical
  unfold stageMatrixAction finiteFlowTaylor
  simp_rw [Finset.smul_sum,smul_smul,mul_pow,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  rw [← Finset.sum_smul,← Finset.sum_mul]
  have he := congrFun (modalProjection_annihilates_low c k r.val r.isLt) i
  change (∑ j,modalProjection c k i j*(c j)^r.val)=0 at he
  rw [he,zero_mul,zero_smul]

theorem actual_projected_flow_residual_bound
    (c b : Fin s → ℝ) (h : ℝ) (hh : 0≤h) (hc01 : ∀ i,c i∈Icc (0:ℝ) 1)
    (β : ℝ) (hβ : 0<β) (hB : ∀ i,β≤b i)
    (g : ℝ → E) (a : Fin k → E) (S Q : ℝ) (hS : 0≤S)
    (hQ : ∀ i, (∑ j,|modalProjection c k i j|)≤Q)
    (hTaylor : ∀ τ∈Icc (0:ℝ) h,‖g τ-finiteFlowTaylor a τ‖≤S*τ^k) :
    ∀ i, ‖inverseWeightedProjectedResidual c b k (fun j=>g (c j*h)) i‖≤Q*S/β*h^k := by
  classical
  intro i
  have hNode (j : Fin s) : c j*h∈Icc (0:ℝ) h :=
    ⟨mul_nonneg (hc01 j).1 hh,by simpa using mul_le_mul_of_nonneg_right (hc01 j).2 hh⟩
  let R := fun j : Fin s => g (c j*h)-finiteFlowTaylor a (c j*h)
  have hErr (j : Fin s) : ‖R j‖≤S*h^k :=
    (hTaylor _ (hNode j)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hNode j).1 (hNode j).2 _) hS)
  have he : stageMatrixAction (modalProjection c k) (fun j=>g (c j*h)) i =
      stageMatrixAction (modalProjection c k) R i := by
    dsimp [R]
    unfold stageMatrixAction
    simp_rw [smul_sub,Finset.sum_sub_distrib]
    rw [show (∑ j,modalProjection c k i j • finiteFlowTaylor a (c j*h))=0
      from stageMatrixAction_actual_low_flow_taylor_zero c h a i,sub_zero]
  have hQ0 : 0≤Q := (Finset.sum_nonneg fun j _=>abs_nonneg (modalProjection c k i j)).trans (hQ i)
  have hRn : ‖stageMatrixAction (modalProjection c k) R i‖≤Q*(S*h^k) := by
    unfold stageMatrixAction
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j,|modalProjection c k i j| * (S*h^k) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hErr j) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hQ i) (by positivity)
  unfold inverseWeightedProjectedResidual
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hβ.le.trans (hB i)))]
  have hbInv : (b i)⁻¹≤β⁻¹ := inv_anti₀ hβ (hB i)
  calc
    _ ≤ β⁻¹*(Q*(S*h^k)) :=
      mul_le_mul hbInv hRn (norm_nonneg _) (inv_nonneg.mpr hβ.le)
    _ = _ := by ring

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_projected_flow_residual_bound

namespace RKPartAHistory
open Polynomial MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_flow_curve_taylor_coefficients {g : ℝ → E} {r : ℝ} (hr : 0≤r)
    (hs : 0<s) (hg : ContDiffOn ℝ s g (Icc 0 r)) :
    ∃ a : Fin s → E, ∃ S : ℝ, 0≤S ∧
      ∀ τ ∈ Icc (0:ℝ) r, ‖g τ-finiteFlowTaylor a τ‖≤S*τ^s := by
  have he : s-1+1=s := by omega
  have hgs : ContDiffOn ℝ (((s-1+1:ℕ):WithTop ℕ∞)) g (Icc 0 r) := by
    rw [he]; exact hg
  obtain ⟨S,hS⟩ := exists_taylor_mean_remainder_bound hr hgs
  let a : Fin s → E := fun j=>((j.val.factorial:ℝ)⁻¹) • iteratedDerivWithin j.val g (Icc 0 r) 0
  have ha (t : ℝ) : finiteFlowTaylor a t=taylorWithinEval g (s-1) (Icc 0 r) 0 t := by
    rw [taylor_within_apply,he,← Fin.sum_univ_eq_sum_range]
    unfold finiteFlowTaylor a
    simp_rw [sub_zero,smul_smul,mul_comm]
  refine ⟨a,max S 0,le_max_right _ _,?_⟩
  intro τ hτ
  rw [ha]
  calc
    _ ≤ S*τ^(s-1+1) := by
      have hbound := hS τ hτ
      rw [sub_zero] at hbound
      exact hbound
    _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ.1 _)

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_flow_curve_taylor_coefficients

namespace RKPartAHistory
open Polynomial MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_flow_taylor_exact_weighted_output (c b : Fin s → ℝ)
    (hMo : ∀ j : ℕ, j<n → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (h : ℝ) (a : Fin n → E) :
    h • ∑ i,b i • finiteFlowTaylor a (c i*h) =
      ∫ x in (0:ℝ)..h,finiteFlowTaylor a x := by
  classical
  rw [finiteFlowTaylor_integral]
  unfold finiteFlowTaylor
  simp_rw [Finset.smul_sum,smul_smul,mul_pow,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  have hsum : (∑ i,h*b i*(c i)^j.val*h^j.val)=
      h*h^j.val*(∑ i,b i*(c i)^j.val) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [hsum,hMo _ j.isLt,pow_succ h]
  congr 1
  ring

theorem anchored_integral_actual_gauss_output_residual
    (c b : Fin s → ℝ) (hMo : ∀ j : ℕ, j<n → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (h : ℝ) (hh : 0≤h) (hc01 : ∀ i,c i∈Icc (0:ℝ) 1)
    (g : ℝ → E) (hg : ContinuousOn g (Icc 0 h)) (a : Fin n → E)
    (S : ℝ) (hS : 0≤S) (hTaylor : ∀ τ∈Icc (0:ℝ) h, ‖g τ-finiteFlowTaylor a τ‖≤S*τ^n) :
    ‖h • ∑ i,b i • g (c i*h) -(∫ x in (0:ℝ)..h,g x)‖≤(1+(∑ i,|b i|))*S*h^(n+1) := by
  classical
  let R := fun x=>g x-finiteFlowTaylor a x
  have hNode (i : Fin s) : c i*h∈Icc (0:ℝ) h :=
    ⟨mul_nonneg (hc01 i).1 hh,by simpa using mul_le_mul_of_nonneg_right (hc01 i).2 hh⟩
  have hErr (τ : ℝ) (hτ : τ∈Icc (0:ℝ) h) : ‖R τ‖≤S*h^n :=
    (hTaylor τ hτ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.1 hτ.2 _) hS)
  have hContg : ContinuousOn g (uIcc 0 h) := by rwa [uIcc_of_le hh]
  have hintg := hContg.intervalIntegrable (μ:=volume)
  have hinta := (finiteFlowTaylor_continuous a).intervalIntegrable (μ:=volume) 0 h
  have hE : ∫ x in (0:ℝ)..h,R x = (∫ x in (0:ℝ)..h,g x) -
        (∫ x in (0:ℝ)..h,finiteFlowTaylor a x) :=
    intervalIntegral.integral_sub hintg hinta
  have hI : ‖∫ x in (0:ℝ)..h,R x‖≤S*h^n*h := by
    have he : ∀ x∈uIoc (0:ℝ) h,‖R x‖≤S*h^n := by
      rw [uIoc_of_le hh]
      exact fun x hx=>hErr x ⟨hx.1.le,hx.2⟩
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const he
    simpa [sub_zero,abs_of_nonneg hh] using h0
  have hA : ‖h • ∑ i,b i • R (c i*h)‖≤h*((∑ i,|b i|)*(S*h^n)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    apply mul_le_mul_of_nonneg_left _ hh
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hErr _ (hNode i)) (abs_nonneg _)
  have heq : h • ∑ i,b i • g (c i*h) -(∫ x in (0:ℝ)..h,g x) =
      h • ∑ i,b i • R (c i*h) -(∫ x in (0:ℝ)..h,R x) := by
    rw [hE,← actual_flow_taylor_exact_weighted_output c b hMo h a]
    simp only [R,smul_sub,Finset.sum_sub_distrib]
    abel
  rw [heq,pow_succ]
  have hn := (norm_sub_le _ _).trans (add_le_add hA hI)
  nlinarith only [hn]

end
end RKPartAHistory

#print axioms RKPartAHistory.anchored_integral_actual_gauss_output_residual

namespace RKPartAHistory
open Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_state_linearization_quadratic_from_local_derivative
    (f : E → E) (D : E → E →L[ℝ] E) (x e : E) (Λ : ℝ) (hΛ : 0≤Λ)
    (hf : ∀ τ∈Icc (0:ℝ) 1, HasFDerivAt f (D (x+τ • e)) (x+τ • e))
    (hLip : ∀ τ∈Icc (0:ℝ) 1,‖D (x+τ • e)-D x‖≤Λ*‖τ • e‖) :
    ‖f (x+e)-f x-D x e‖≤Λ*‖e‖^2 := by
  let w (τ : ℝ) := f (x+τ • e)-τ • D x e
  let F (τ : ℝ) := (D (x+τ • e)-D x) e
  have hτ (τ : ℝ) (ht : τ∈Icc (0:ℝ) 1) : HasDerivAt w (F τ) τ := by
    have he₁ : HasDerivAt (fun t : ℝ=>x+t • e) e τ := by
      simpa using (((hasDerivAt_id τ).smul_const e).const_add x)
    have he₂ : HasDerivAt (fun t : ℝ=>t • D x e) (D x e) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (D x e))
    exact ((hf τ ht).comp_hasDerivAt τ he₁).sub he₂
  have hBound (τ : ℝ) (ht : τ∈Icc (0:ℝ) 1) : ‖F τ‖≤Λ*‖e‖^2 := by
    have hte : ‖τ • e‖≤‖e‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg e)
    calc
      _ ≤ ‖D (x+τ • e)-D x‖*‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Λ*‖e‖)*‖e‖ := mul_le_mul_of_nonneg_right
        ((hLip τ ht).trans (mul_le_mul_of_nonneg_left hte hΛ)) (norm_nonneg e)
      _ = _ := by ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun τ ht=>(hτ τ ht).hasDerivWithinAt) (fun τ ht=>hBound τ ⟨ht.1,ht.2.le⟩)
  have he : w 1-w 0=f (x+e)-f x-D x e := by
    simp [w]
    abel
  rwa [he] at hh

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_state_linearization_quadratic_from_local_derivative

namespace RKPartAHistory
open Set MeasureTheory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualExactFlowSamples (c : Fin (2*k) → ℝ) (t h : ℝ)
    (y : ℝ → E) (f : ℝ → E → E) : Fin (2*k) → E :=
  fun i=>f (t+c i*h) (y (c i*h))

def actualGaussStageFlowDefect (c : Fin (2*k) → ℝ) (t h : ℝ)
    (y : ℝ → E) (f : ℝ → E → E) : Fin (2*k) → E :=
  fun i=>y 0+h • stageMatrixAction (gaussStageMatrix c) (actualExactFlowSamples c t h y f) i-y (c i*h)

theorem actual_corrected_stage_flow_defect_split (c b : Fin (2*k) → ℝ) (t h : ℝ)
    (y : ℝ → E) (f : ℝ → E → E) (i : Fin (2*k)) :
    y 0+h • stageMatrixAction (correctedGaussStage c b k) (actualExactFlowSamples c t h y f) i-y (c i*h) =
      actualGaussStageFlowDefect c t h y f i+
        (h/2) • inverseWeightedProjectedResidual c b k (actualExactFlowSamples c t h y f) i := by
  classical
  unfold actualGaussStageFlowDefect inverseWeightedProjectedResidual stageMatrixAction
  simp only [correctedGaussStage,add_smul,Finset.sum_add_distrib,smul_add,smul_smul,Finset.smul_sum]
  have he (j : Fin (2*k)) : h*(modalProjection c k i j/(2*b i)) =
      h/2*(b i)⁻¹*modalProjection c k i j := by ring
  simp_rw [he,← mul_assoc]
  abel

theorem actual_flow_stage_and_output_defect_rates
    (hk : 0<k) (c b : Fin (2*k) → ℝ) (hc : Function.Injective c)
    (hc01 : ∀ i,c i∈Icc (0:ℝ) 1) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*(2*k) → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (t R : ℝ) (hR : 0<R) (y : ℝ → E) (f : ℝ → E → E)
    (hODE : ∀ τ∈Icc (0:ℝ) R, HasDerivAt y (f (t+τ) (y τ)) τ)
    (hSmooth : ContDiffOn ℝ (2*k+1:ℕ) (fun τ=>f (t+τ) (y τ)) (Icc 0 R)) :
    ∃ Cg Cp Co : ℝ, 0≤Cg ∧ 0≤Cp ∧ 0≤Co ∧
      ∀ h : ℝ, 0≤h → h≤R →
        (∀ i,‖actualGaussStageFlowDefect c t h y f i‖≤Cg*h^(2*k+1)) ∧
        (∀ i,‖inverseWeightedProjectedResidual c b k (actualExactFlowSamples c t h y f) i‖≤Cp*h^k) ∧
        ‖y 0+h • ∑ i,b i • actualExactFlowSamples c t h y f i-y h‖≤Co*h^(2*k+2) := by
  classical
  let g := fun τ=>f (t+τ) (y τ)
  have hg : ContinuousOn g (Icc 0 R) := hSmooth.continuousOn
  have hSg : ContDiffOn ℝ (2*k:ℕ) g (Icc 0 R) := hSmooth.of_le (by exact_mod_cast Nat.le_succ (2*k))
  have hSp : ContDiffOn ℝ k g (Icc 0 R) := hSmooth.of_le (by exact_mod_cast (show k≤2*k+1 by omega))
  obtain ⟨a,S,hS,ha⟩ := actual_flow_curve_taylor_coefficients hR.le (s:=2*k) (by omega) hSg
  obtain ⟨ap,Sp,hSp0,hap⟩ := actual_flow_curve_taylor_coefficients hR.le hk hSp
  obtain ⟨ao,So,hSo,hao⟩ := actual_flow_curve_taylor_coefficients hR.le (s:=2*k+1) (by omega) hSmooth
  let Qg := ∑ i,∑ j,|gaussStageMatrix c i j|
  let Qp := ∑ i,∑ j,|modalProjection c k i j|
  have hQg : 0≤Qg := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hQp : 0≤Qp := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hQg' (i : Fin (2*k)) : (∑ j,|gaussStageMatrix c i j|)≤Qg :=
    Finset.single_le_sum (fun l _=>show 0≤∑ j,|gaussStageMatrix c l j| from
      Finset.sum_nonneg fun j _=>abs_nonneg _) (Finset.mem_univ i)
  have hQp' (i : Fin (2*k)) : (∑ j,|modalProjection c k i j|)≤Qp :=
    Finset.single_le_sum (fun l _=>show 0≤∑ j,|modalProjection c k l j| from
      Finset.sum_nonneg fun j _=>abs_nonneg _) (Finset.mem_univ i)
  haveI : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨iβ,_,hiβ⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  let β := b iβ
  have hβ : 0<β := hb _
  have hB (i : Fin (2*k)) : β≤b i := hiβ _ (Finset.mem_univ _)
  refine ⟨(1+Qg)*S,Qp*Sp/β,(1+∑ i,|b i|)*So,by positivity,by positivity,by positivity,?_⟩
  intro h hh hhR
  have hI (τ : ℝ) (hτ : τ∈Icc (0:ℝ) R) :
      (∫ v in (0:ℝ)..τ,g v)=y τ-y 0 := by
    have hs : uIcc (0:ℝ) τ⊆Icc 0 R := by
      rw [uIcc_of_le hτ.1]
      exact Icc_subset_Icc_right hτ.2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv=>hODE v (hs hv)) ((hg.mono hs).intervalIntegrable (μ:=volume))
  have hNode (i : Fin (2*k)) : c i*h∈Icc (0:ℝ) R :=
    ⟨mul_nonneg (hc01 i).1 hh,
      (by simpa using mul_le_mul_of_nonneg_right (hc01 i).2 hh : c i*h≤h).trans hhR⟩
  have hg_h := hg.mono (Icc_subset_Icc_right hhR)
  have hE := anchored_integral_actual_gauss_residual c hc h hh hc01 Qg hQg' g hg_h a S hS
    (fun v hv=>ha v ⟨hv.1,hv.2.trans hhR⟩)
  have hO := anchored_integral_actual_gauss_output_residual c b
    (fun j hj=>hMo j (by omega)) h hh hc01 g hg_h ao So hSo
    (fun v hv=>hao v ⟨hv.1,hv.2.trans hhR⟩)
  refine ⟨?_,?_,?_⟩
  · intro i
    have he := hE i
    rw [hI _ (hNode i)] at he
    convert he using 2
    unfold actualGaussStageFlowDefect actualExactFlowSamples g
    abel
  · exact actual_projected_flow_residual_bound c b h hh hc01 β hβ hB g ap Sp Qp hSp0 hQp'
      (fun v hv=>hap v ⟨hv.1,hv.2.trans hhR⟩)
  · rw [hI h ⟨hh,hhR⟩] at hO
    convert hO using 2
    unfold actualExactFlowSamples g
    abel

end
end RKPartAHistory
#print axioms RKPartAHistory.actual_flow_stage_and_output_defect_rates

namespace RKPartAHistory
open Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stageMatrixLinear (A : Matrix (Fin s) (Fin s) ℝ) : (Fin s → E) →ₗ[ℝ] (Fin s → E) where
  toFun := stageMatrixAction A
  map_add' X Y := by
    funext i
    unfold stageMatrixAction
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' h Y := by
    funext i
    unfold stageMatrixAction
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl (fun j _=>by rw [mul_comm])

def stageMonomialLinear (c : Fin s → ℝ) (d : ℕ) (T : E →L[ℝ] E) :
    (Fin s → E) →ₗ[ℝ] (Fin s → E) where
  toFun Y := fun i=>(c i)^d • T (Y i)
  map_add' X Y := by ext i; simp [smul_add]
  map_smul' h Y := by ext i; simp only [RingHom.id_apply,Pi.smul_apply,map_smul,smul_smul,mul_comm]

def weightedTraceLinear (c b : Fin s → ℝ) (p : Polynomial ℝ) : (Fin s → E) →ₗ[ℝ] E where
  toFun := weightedStageTrace c b p
  map_add' X Y := by simp [weightedStageTrace,smul_add,Finset.sum_add_distrib]
  map_smul' h Y := by simp [weightedStageTrace,Finset.smul_sum,smul_smul,mul_comm]

def stageJacobianTaylorLinear (c : Fin s → ℝ) (J : Fin k → E →L[ℝ] E) (h : ℝ) :
    (Fin s → E) →ₗ[ℝ] (Fin s → E) :=
  ∑ d : Fin k,h^d.val • stageMonomialLinear c d.val (J d)

def alternatingStageNeumannWords (J : Fin k → E →L[ℝ] E) :
    ℕ → List (List (AdjointStageLetter E))
  | 0 => List.ofFn (fun d : Fin k=>[.jacobian d.val (J d)])
  | n+1 => (List.ofFn fun d : Fin k=>d).flatMap (fun d=>
      (alternatingStageNeumannWords J n).map (fun w=>.jacobian d.val (J d) :: .stage :: w))

def evaluatedStageWords (A : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ) (h : ℝ)
    (W : List (List (AdjointStageLetter E))) (Y : Fin s → E) : Fin s → E :=
  (W.map (fun w=>h^orderStageWordCost w • orderStageWordAct A c w Y)).sum

lemma evaluatedStageWords_base (A : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (h : ℝ) (J : Fin k → E →L[ℝ] E) (Y : Fin s → E) :
    evaluatedStageWords A c h (alternatingStageNeumannWords J 0) Y =
      stageJacobianTaylorLinear c J h Y := by
  simp [evaluatedStageWords,alternatingStageNeumannWords,List.map_ofFn,
    stageJacobianTaylorLinear,orderStageWordCost,orderStageWordAct,AdjointStageLetter.cost,
    stageMonomialLinear,List.sum_ofFn]

lemma stageWord_succ_summand (A : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (h : ℝ) (J : Fin k → E →L[ℝ] E) (d : Fin k)
    (w : List (AdjointStageLetter E)) (Y : Fin s → E) :
    h^orderStageWordCost (.jacobian d.val (J d) :: .stage :: w) •
      orderStageWordAct A c (.jacobian d.val (J d) :: .stage :: w) Y =
    h • h^d.val • stageMonomialLinear c d.val (J d)
      (stageMatrixLinear A (h^orderStageWordCost w • orderStageWordAct A c w Y)) := by
  rw [map_smul,map_smul]
  simp only [orderStageWordCost,AdjointStageLetter.cost,orderStageWordAct,pow_add,pow_one,smul_smul]
  congr 1
  ring

private theorem sum_map_flatMap_aux {α β G : Type*} [AddMonoid G]
    (l : List α) (g : α→List β) (F : β→G) :
    ((l.flatMap g).map F).sum=(l.map (fun x=>(g x).map F |>.sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem evaluatedStageWords_succ (A : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ)
    (h : ℝ) (J : Fin k → E →L[ℝ] E) (n : ℕ) (Y : Fin s → E) :
    evaluatedStageWords A c h (alternatingStageNeumannWords J (n+1)) Y =
      h • stageJacobianTaylorLinear c J h (stageMatrixLinear A
        (evaluatedStageWords A c h (alternatingStageNeumannWords J n) Y)) := by
  let W := alternatingStageNeumannWords J n
  unfold evaluatedStageWords
  rw [alternatingStageNeumannWords,sum_map_flatMap_aux]
  simp only [List.map_ofFn,List.sum_ofFn, List.map_map,Function.comp_def,stageWord_succ_summand]
  unfold stageJacobianTaylorLinear
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  let T := stageMonomialLinear c d.val (J d)
  let M := stageMatrixLinear (E:=E) A
  let Z := fun w=>h^orderStageWordCost w • orderStageWordAct A c w Y
  change (W.map (fun w=>h • h^d.val • T (M (Z w)))).sum =
     h • h^d.val • T (M (W.map Z).sum)
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons,List.sum_cons,map_add,smul_add]
    rw [ih]

end
end RKPartAHistory
#print axioms RKPartAHistory.evaluatedStageWords_succ

namespace RKPartAHistory
open Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stageWordNormCoefficient (ρ : ℝ) : List (AdjointStageLetter E) → ℝ
  | [] => 1
  | .stage::w => ρ*stageWordNormCoefficient ρ w
  | .jacobian _ T::w => ‖T‖*stageWordNormCoefficient ρ w

lemma stageWordNormCoefficient_nonneg (ρ : ℝ) (hρ : 0≤ρ) (w : List (AdjointStageLetter E)) :
    0≤stageWordNormCoefficient ρ w := by
  induction w with
  | nil => simp [stageWordNormCoefficient]
  | cons a w ih => cases a <;> simp only [stageWordNormCoefficient] <;> positivity

lemma stageMatrixAction_pointwise_bound (A : Matrix (Fin s) (Fin s) ℝ)
    (ρ M : ℝ) (hM : 0≤M) (hρ : ∀ i,(∑ j,|A i j|)≤ρ)
    (Y : Fin s → E) (hY : ∀ i,‖Y i‖≤M) (i : Fin s) :
    ‖stageMatrixAction A Y i‖≤ρ*M := by
  unfold stageMatrixAction
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j,|A i j| * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hY j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hρ i) hM

lemma weightedStageTrace_one_pointwise_bound (c b : Fin s → ℝ)
    (M : ℝ) (hM : 0≤M) (Y : Fin s → E) (hY : ∀ i,‖Y i‖≤M) :
    ‖weightedStageTrace c b 1 Y‖≤(∑ i,|b i|)*M := by
  unfold weightedStageTrace
  simp only [Polynomial.eval_one,mul_one]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hY i) (abs_nonneg _)

theorem orderStageWordAct_pointwise_bound (A : Matrix (Fin s) (Fin s) ℝ)
    (c : Fin s → ℝ) (hc : ∀ i,|c i|≤1) (ρ : ℝ) (hρ0 : 0≤ρ)
    (hρ : ∀ i,(∑ j,|A i j|)≤ρ) (M : ℝ) (hM : 0≤M)
    (Y : Fin s → E) (hY : ∀ i,‖Y i‖≤M) (w : List (AdjointStageLetter E)) (i : Fin s) :
    ‖orderStageWordAct A c w Y i‖≤stageWordNormCoefficient ρ w*M := by
  induction w generalizing i with
  | nil => simpa [orderStageWordAct,stageWordNormCoefficient] using hY i
  | cons a w ih =>
    cases a with
    | stage =>
      simp only [orderStageWordAct,stageWordNormCoefficient]
      rw [mul_assoc]
      exact stageMatrixAction_pointwise_bound A ρ _ (mul_nonneg
        (stageWordNormCoefficient_nonneg ρ hρ0 w) hM) hρ _ ih i
    | jacobian d T =>
      simp only [orderStageWordAct,stageWordNormCoefficient]
      rw [norm_smul,Real.norm_eq_abs,abs_pow,← one_mul (_*M)]
      have hp : |c i|^d≤1 := pow_le_one₀ (abs_nonneg _) (hc i)
      have he : ‖T (orderStageWordAct A c w Y i)‖≤‖T‖*(stageWordNormCoefficient ρ w*M) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (ih i) (norm_nonneg _))
      rw [mul_assoc]
      exact mul_le_mul hp he (norm_nonneg _) zero_le_one

end
end RKPartAHistory

namespace RKPartAHistory
open Polynomial Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_weighted_stage_word_high_power
    (hs : 0<s) (c b : Fin s → ℝ) (hc : Function.Injective c) (hc1 : ∀ i,|c i|≤1) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*s → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (hks : k≤s) (ρ M : ℝ) (hρ0 : 0≤ρ) (hM : 0≤M)
    (hρ : ∀ i,(∑ j,|correctedGaussStage c b k i j|)≤ρ)
    (R : Fin s → E) (hR : ∀ i,‖inverseWeightedProjectedResidual c b k R i‖≤M)
    (h : ℝ) (hh : 0≤h) (hh1 : h≤1) (W : List (List (AdjointStageLetter E))) :
    ‖weightedStageTrace c b 1 (evaluatedStageWords (correctedGaussStage c b k) c h W
      (inverseWeightedProjectedResidual c b k R))‖≤
      (W.map (fun w=>stageWordNormCoefficient ρ w)).sum*((∑ i,|b i|)*M*h^k) := by
  let L := weightedTraceLinear (E:=E) c b 1
  let Y := inverseWeightedProjectedResidual c b k R
  let A := correctedGaussStage c b k
  change ‖L (evaluatedStageWords A c h W Y)‖≤_
  have hW : 0≤∑ i,|b i| := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hterm (w : List (AdjointStageLetter E)) :
      ‖L (h^orderStageWordCost w • orderStageWordAct A c w Y)‖≤
        stageWordNormCoefficient ρ w*((∑ i,|b i|)*M*h^k) := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hh _)]
    have hn := stageWordNormCoefficient_nonneg ρ hρ0 w
    by_cases hl : orderStageWordCost w<k
    · have hz : L (orderStageWordAct A c w Y)=0 :=
        actual_rk_adjoint_word_cancellation hs c b hc hb hMo hks R w 1 (by simpa using hl)
      rw [hz,norm_zero,mul_zero]
      positivity
    · have hv := orderStageWordAct_pointwise_bound A c hc1 ρ hρ0 hρ M hM Y hR w
      have hn1 : ‖L (orderStageWordAct A c w Y)‖ ≤
          (∑ i,|b i|)*(stageWordNormCoefficient ρ w*M) :=
        weightedStageTrace_one_pointwise_bound c b _ (mul_nonneg hn hM) _ hv
      have hpow := pow_le_pow_of_le_one hh hh1 (not_lt.mp hl)
      calc
        _ ≤ h^k*((∑ i,|b i|)*(stageWordNormCoefficient ρ w*M)) :=
          mul_le_mul hpow hn1 (norm_nonneg _) (pow_nonneg hh _)
        _ = _ := by ring
  induction W with
  | nil => simp [evaluatedStageWords]
  | cons w W ih =>
    have he : evaluatedStageWords A c h (w::W) Y =
      h^orderStageWordCost w • orderStageWordAct A c w Y+evaluatedStageWords A c h W Y := by rfl
    rw [he,map_add]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (hterm w) ih).trans_eq (by simp [add_mul])

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_weighted_stage_word_high_power

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem actual_finite_neumann_substitution
    (S : V →L[ℝ] V) (X U E : V) (h : ℝ) (hX : X=U+h • S X+E) (n : ℕ) :
    X=(∑ j ∈ Finset.range n,((h • S)^j) (U+E))+((h • S)^n) X := by
  let T := h • S
  have hh : X=U+E+T X := hX.trans (by dsimp [T]; abel)
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ j ∈ Finset.range n,(T^j) (U+E))+(T^n) X := ih
      _ = (∑ j ∈ Finset.range n,(T^j) (U+E))+(T^n) (U+E+T X) := by
        exact congrArg (fun z=> (∑ j ∈ Finset.range n,(T^j) (U+E))+(T^n) z) hh
      _ = _ := by
        rw [Finset.sum_range_succ,pow_succ]
        simp only [map_add,ContinuousLinearMap.mul_apply]
        abel

theorem actual_finite_neumann_weighted_remainder
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : V →L[ℝ] V) (Tr : V →L[ℝ] W) (X U E : V) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (hX : X=U+h • S X+E)
    (n p : ℕ) (CX CE Cσ : ℝ) (hCX : 0≤CX) (hCE : 0≤CE)
    (hXn : ‖X‖≤CX*h^p) (hEn : ‖E‖≤CE*h^(p+n))
    (hσ : ‖∑ j ∈ Finset.range n,Tr (((h • S)^j) U)‖≤Cσ*h^(p+n)) :
    ‖Tr X‖ ≤ (Cσ+‖Tr‖*(CE*(∑ j ∈ Finset.range n,‖S‖^j)+‖S‖^n*CX))*h^(p+n) := by
  classical
  let T := h • S
  have hT (j : ℕ) (z : V) : ‖(T^j) z‖≤(h^j*‖S‖^j)*‖z‖ := by
    by_cases hj : j=0
    · subst j; simp
    have he := (T^j).le_opNorm z
    have hpow := norm_pow_le' T (Nat.pos_of_ne_zero hj)
    have ht : ‖T‖=h*‖S‖ := by
      dsimp [T]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
    rw [ht,mul_pow] at hpow
    exact he.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  have hsum : ‖∑ j ∈ Finset.range n,(T^j) E‖ ≤
      (∑ j ∈ Finset.range n,‖S‖^j)*‖E‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    refine (hT j E).trans ?_
    exact mul_le_mul_of_nonneg_right (by
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n:=j)) (pow_nonneg (norm_nonneg S) _))
      (norm_nonneg _)
  have htail := (hT n X).trans
    (mul_le_mul_of_nonneg_left hXn (show 0≤h^n*‖S‖^n by positivity))
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hEn
    (Finset.sum_nonneg fun j _=>pow_nonneg (norm_nonneg S) _))
  have he : Tr X=(∑ j ∈ Finset.range n,Tr ((T^j) U))+
      Tr ((∑ j ∈ Finset.range n,(T^j) E)+(T^n) X) := by
    conv_lhs => rw [actual_finite_neumann_substitution S X U E h hX n]
    change _ = _
    simp only [T, map_add, Finset.sum_add_distrib, map_sum]
    abel
  rw [he]
  have hz := norm_add_le (∑ j ∈ Finset.range n,Tr ((T^j) U))
    (Tr ((∑ j ∈ Finset.range n,(T^j) E)+(T^n) X))
  have hr := Tr.le_opNorm ((∑ j ∈ Finset.range n,(T^j) E)+(T^n) X)
  have hj := (norm_add_le (∑ j ∈ Finset.range n,(T^j) E) ((T^n) X)).trans (add_le_add hsum' htail)
  have hx := (add_le_add hσ (hr.trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))))
  have heq : h^n*h^p=h^(p+n) := by rw [pow_add,mul_comm]
  have htailEq : h^n*‖S‖^n*(CX*h^p)=‖S‖^n*CX*h^(p+n) := by
    rw [← heq]
    ring
  rw [htailEq] at hx
  exact (hz.trans hx).trans_eq (by ring)

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_finite_neumann_weighted_remainder

namespace RKPartAHistory
open Polynomial Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stageRowsNorm (A : Matrix (Fin s) (Fin s) ℝ) : ℝ := ∑ i,∑ j,|A i j|

lemma stageRowsNorm_nonneg (A : Matrix (Fin s) (Fin s) ℝ) : 0≤stageRowsNorm A :=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _

lemma stageRowsNorm_bound (A : Matrix (Fin s) (Fin s) ℝ) (i : Fin s) :
    (∑ j,|A i j|)≤stageRowsNorm A :=
  Finset.single_le_sum (fun l _=>show 0≤∑ j,|A l j| from
    Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ i)

def stageMatrixContinuousLinear (A : Matrix (Fin s) (Fin s) ℝ) :
    (Fin s → E) →L[ℝ] (Fin s → E) :=
  (stageMatrixLinear A).mkContinuous (stageRowsNorm A) (fun Y=>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (stageRowsNorm_nonneg A) (norm_nonneg Y))).mpr
      (stageMatrixAction_pointwise_bound A _ ‖Y‖ (norm_nonneg _) (stageRowsNorm_bound A)
        Y (norm_le_pi_norm Y)))

theorem stageMatrixContinuousLinear_bound (A : Matrix (Fin s) (Fin s) ℝ) :
    ‖stageMatrixContinuousLinear (E:=E) A‖≤stageRowsNorm A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (stageRowsNorm_nonneg A)
  intro Y
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (stageRowsNorm_nonneg A) (norm_nonneg Y))).mpr
    (stageMatrixAction_pointwise_bound A _ ‖Y‖ (norm_nonneg _) (stageRowsNorm_bound A)
      Y (norm_le_pi_norm Y))

def weightedTraceContinuousLinear (c b : Fin s → ℝ) : (Fin s → E) →L[ℝ] E :=
  (weightedTraceLinear c b 1).mkContinuous (∑ i,|b i|) (fun Y=>
    weightedStageTrace_one_pointwise_bound c b ‖Y‖ (norm_nonneg _) Y (norm_le_pi_norm Y))

theorem weightedTraceContinuousLinear_bound (c b : Fin s → ℝ) :
    ‖weightedTraceContinuousLinear (E:=E) c b‖≤∑ i,|b i| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _=>abs_nonneg _)
  intro Y
  exact weightedStageTrace_one_pointwise_bound c b ‖Y‖ (norm_nonneg _) Y (norm_le_pi_norm Y)

def stageFamilyApply (T : Fin s → E →L[ℝ] E) : (Fin s → E) →L[ℝ] (Fin s → E) :=
  ContinuousLinearMap.pi (fun i=>(T i).comp (ContinuousLinearMap.proj i))

theorem stageFamilyApply_bound (T : Fin s → E →L[ℝ] E) (M : ℝ) (hM : 0≤M)
    (hT : ∀ i,‖T i‖≤M) : ‖stageFamilyApply T‖≤M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro Y
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg Y))).mpr
  intro i
  exact ((T i).le_opNorm (Y i)).trans
    (mul_le_mul (hT i) (norm_le_pi_norm Y i) (norm_nonneg _) hM)

def stageJacobianTaylorAtSamples (c : Fin s → ℝ) (a : Fin k → E →L[ℝ] E) (h : ℝ) :
    (Fin s → E) →L[ℝ] (Fin s → E) :=
  stageFamilyApply (fun i=>∑ j,(c i*h)^j.val • a j)

theorem stageJacobianTaylorAtSamples_matches (c : Fin s → ℝ)
    (a : Fin k → E →L[ℝ] E) (h : ℝ) (Y : Fin s → E) :
    stageJacobianTaylorAtSamples c a h Y=stageJacobianTaylorLinear c a h Y := by
  classical
  funext i
  simp only [stageJacobianTaylorAtSamples,stageFamilyApply,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,stageJacobianTaylorLinear,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply]
  simp only [stageMonomialLinear,LinearMap.coe_mk,AddHom.coe_mk,smul_smul,mul_pow,mul_comm]

theorem stageJacobianTaylorAtSamples_uniform (c : Fin s → ℝ) (a : Fin k → E →L[ℝ] E)
    (hc : ∀ i,|c i|≤1) (h : ℝ) (hh : 0≤h) (hh1 : h≤1) :
    ‖stageJacobianTaylorAtSamples c a h‖≤∑ j,‖a j‖ := by
  apply stageFamilyApply_bound _ _ (Finset.sum_nonneg fun _ _=>norm_nonneg _)
  intro i
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_mul,abs_of_nonneg hh]
  have hch : |c i| * h≤1 :=
    (mul_le_mul_of_nonneg_right (hc i) hh).trans (by simpa using hh1)
  simpa using mul_le_mul_of_nonneg_right
    (pow_le_one₀ (mul_nonneg (abs_nonneg _) hh) hch (n:=j.val)) (norm_nonneg (a j))

theorem actual_neumann_operator_terms_match_words (A : Matrix (Fin s) (Fin s) ℝ)
    (c : Fin s → ℝ) (a : Fin k → E →L[ℝ] E) (h : ℝ) (Y : Fin s → E) (n : ℕ) :
    let J := stageJacobianTaylorAtSamples c a h
    ((h • (J.comp (stageMatrixContinuousLinear A)))^n) (J Y) =
      evaluatedStageWords A c h (alternatingStageNeumannWords a n) Y := by
  dsimp only
  induction n with
  | zero => simpa [evaluatedStageWords_base] using stageJacobianTaylorAtSamples_matches c a h Y
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,evaluatedStageWords_succ]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      stageJacobianTaylorAtSamples_matches]
    rfl

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_neumann_operator_terms_match_words

namespace RKPartAHistory
open Polynomial Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_projected_jacobian_neumann_trace_uniform
    (hk : 0<k) (c b : Fin (2*k) → ℝ) (hc : Function.Injective c) (hc1 : ∀ i,|c i|≤1)
    (hb : ∀ i,0<b i) (hMo : ∀ j : ℕ, j<2*(2*k) → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (a : Fin k → E →L[ℝ] E) (M : ℝ) (hM : 0≤M) :
    ∃ Co : ℝ, 0≤Co ∧
      ∀ (h : ℝ) (g : Fin (2*k) → E), 0≤h → h≤1 →
        (∀ i,‖inverseWeightedProjectedResidual c b k g i‖≤M*h^k) →
        let J := stageJacobianTaylorAtSamples c a h
        let A := stageMatrixContinuousLinear (E:=E) (correctedGaussStage c b k)
        let L := weightedTraceContinuousLinear (E:=E) c b
        let R := inverseWeightedProjectedResidual c b k g
        ‖∑ n ∈ Finset.range k,L (((h • J.comp A)^n) ((h/2) • J R))‖≤Co*h^(k+1+k) := by
  classical
  let ρ := stageRowsNorm (correctedGaussStage c b k)
  let W := ∑ i,|b i|
  let C := fun n=>((alternatingStageNeumannWords a n).map
    (fun w=>stageWordNormCoefficient ρ w)).sum
  have hC (n : ℕ) : 0≤C n := by
    unfold C
    apply List.sum_nonneg
    intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact stageWordNormCoefficient_nonneg ρ (stageRowsNorm_nonneg _) w
  have hW : 0≤W := Finset.sum_nonneg fun _ _=>abs_nonneg _
  refine ⟨(∑ n ∈ Finset.range k,C n)*(W*M/2),mul_nonneg
    (Finset.sum_nonneg fun n _=>hC n) (by positivity),?_⟩
  intro h g hh hh1 hg
  dsimp only
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  have hh2 : 0≤h/2 := by positivity
  simp only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh2]
  rw [actual_neumann_operator_terms_match_words]
  have he : ‖weightedStageTrace c b 1
      (evaluatedStageWords (correctedGaussStage c b k) c h (alternatingStageNeumannWords a n)
         (inverseWeightedProjectedResidual c b k g))‖≤C n*(W*(M*h^k)*h^k) :=
    actual_weighted_stage_word_high_power (by omega) c b hc hc1 hb hMo (by omega)
      ρ (M*h^k) (stageRowsNorm_nonneg _) (by positivity) (stageRowsNorm_bound _) g hg h hh hh1 _
  change (h/2)*_≤_
  refine (mul_le_mul_of_nonneg_left he hh2).trans_eq ?_
  rw [show k+1+k=k+k+1 by omega,pow_succ,pow_add]
  ring

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_projected_jacobian_neumann_trace_uniform

namespace RKPartAHistory
open Polynomial Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_collocation_smooth_slope_trace [CompleteSpace E]
    (hk : 0<k) (c b : Fin (2*k) → ℝ) (hc : Function.Injective c) (hc1 : ∀ i,|c i|≤1)
    (hb : ∀ i,0<b i) (hMo : ∀ j : ℕ, j<2*(2*k) → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (a : Fin k → E →L[ℝ] E) (Cg Cp CX CR : ℝ) (hCg : 0≤Cg) (hCp : 0≤Cp) (hCX : 0≤CX) (hCR : 0≤CR) :
    ∃ Co : ℝ, 0≤Co ∧
      ∀ (h t : ℝ) (y : ℝ → E) (f : ℝ → E → E) (Y : Fin (2*k) → E), 0≤h → h≤1 →
        (∀ i,Y i=y 0+h • stageMatrixAction (correctedGaussStage c b k) (fun j=>f (t+c j*h) (Y j)) i) →
        (∀ i,‖actualGaussStageFlowDefect c t h y f i‖≤Cg*h^(2*k+1)) →
        (∀ i,‖inverseWeightedProjectedResidual c b k (actualExactFlowSamples c t h y f) i‖≤Cp*h^k) →
        (∀ i,‖f (t+c i*h) (Y i) - f (t+c i*h) (y (c i*h))‖≤CX*h^(k+1)) →
        (∀ i,‖(f (t+c i*h) (Y i) - f (t+c i*h) (y (c i*h))) -
          ((∑ j,(c i*h)^j.val • a j) (Y i-y (c i*h)))‖≤CR*h^(2*k+1)) →
        ‖∑ i,b i • (f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h)))‖≤Co*h^(2*k+1) := by
  classical
  let A := stageMatrixContinuousLinear (E:=E) (correctedGaussStage c b k)
  let L := weightedTraceContinuousLinear (E:=E) c b
  let B := ∑ j,‖a j‖
  have hB : 0≤B := Finset.sum_nonneg fun _ _=>norm_nonneg _
  let D := B*‖A‖
  have hD : 0≤D := by dsimp [D]; positivity
  let CE := B*Cg+CR
  have hCE : 0≤CE := by dsimp [CE]; positivity
  obtain ⟨Cσ,hCσ,Hσ⟩ := actual_projected_jacobian_neumann_trace_uniform hk c b hc hc1 hb hMo a Cp hCp
  refine ⟨Cσ+‖L‖*(CE*(∑ n ∈ Finset.range k,D^n)+D^k*CX),by positivity,?_⟩
  intro h t y f Y hh hh1 hY hRg hRp hX hRem
  let J := stageJacobianTaylorAtSamples c a h
  let S := J.comp A
  let X : Fin (2*k) → E := fun i=>f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h))
  let g := actualExactFlowSamples c t h y f
  let U := (h/2) • J (inverseWeightedProjectedResidual c b k g)
  let R := actualGaussStageFlowDefect c t h y f
  let Z := fun i=>Y i-y (c i*h)
  let E₀ := X-J Z
  let E₁ := J R+E₀
  have hj : ‖J‖≤B := stageJacobianTaylorAtSamples_uniform c a hc1 h hh hh1
  have hs : ‖S‖≤D := (ContinuousLinearMap.opNorm_comp_le J A).trans
    (mul_le_mul_of_nonneg_right hj (norm_nonneg A))
  have hZ : Z=R+(h/2) • inverseWeightedProjectedResidual c b k g+h • A X := by
    funext i
    change Y i-y (c i*h)
      = (R i+(h/2) • inverseWeightedProjectedResidual c b k g i)+h • stageMatrixAction _ X i
    rw [hY i,← actual_corrected_stage_flow_defect_split c b t h y f i]
    simp only [stageMatrixAction,X,g,actualExactFlowSamples,smul_sub,Finset.sum_sub_distrib]
    abel
  have hxEq : X=U+h • S X+E₁ := by
    dsimp only [U,S,E₁,E₀]
    rw [hZ,map_add,map_add,map_smul,map_smul,ContinuousLinearMap.comp_apply]
    abel
  have hRn : ‖R‖≤Cg*h^(2*k+1) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hRg
  have hE₀ : ‖E₀‖≤CR*h^(2*k+1) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hRem
  have hE₁ : ‖E₁‖≤CE*h^(2*k+1) := by
    have hJr := (J.le_opNorm R).trans (mul_le_mul hj hRn (norm_nonneg _) hB)
    exact ((norm_add_le _ _).trans (add_le_add hJr hE₀)).trans_eq (by dsimp [CE]; ring)
  have hXn : ‖X‖≤CX*h^(k+1) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hX
  have ha (n : ℕ): ‖S‖^n≤D^n := pow_le_pow_left₀ (norm_nonneg S) hs n
  have hEₙ : ‖E₁‖≤CE*h^(k+1+k) := by rwa [show k+1+k=2*k+1 by omega]
  have he := actual_finite_neumann_weighted_remainder S L X U E₁ h hh hh1 hxEq k (k+1)
    CX CE Cσ hCX hCE hXn hEₙ (Hσ h g hh hh1 hRp)
  rw [show k+1+k=2*k+1 by omega] at he
  have hcoeff :
      Cσ+‖L‖*(CE*(∑ n ∈ Finset.range k,‖S‖^n)+‖S‖^k*CX) ≤
      Cσ+‖L‖*(CE*(∑ n ∈ Finset.range k,D^n)+D^k*CX) := by
    gcongr
  have hEq : L X = ∑ i,b i • (f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h))) := by
    change weightedStageTrace c b 1 X = _
    simp [weightedStageTrace,X]
  rw [← hEq]
  exact he.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_collocation_smooth_slope_trace

namespace RKPartAHistory
open Polynomial Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_stage_error_from_smooth_flow_rates
    (c b : Fin (2*k) → ℝ) (h t L Cg Cp : ℝ) (hh : 0≤h) (hh1 : h≤1)
    (hL : 0≤L) (hCg : 0≤Cg) (hCp : 0≤Cp)
    (y : ℝ → E) (f : ℝ → E → E) (Y : Fin (2*k) → E)
    (hY : ∀ i,Y i=y 0+h • stageMatrixAction (correctedGaussStage c b k) (fun j=>f (t+c j*h) (Y j)) i)
    (hRg : ∀ i,‖actualGaussStageFlowDefect c t h y f i‖≤Cg*h^(2*k+1))
    (hRp : ∀ i,‖inverseWeightedProjectedResidual c b k (actualExactFlowSamples c t h y f) i‖≤Cp*h^k)
    (hF : ∀ i, ‖f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h))‖≤L*‖Y i-y (c i*h)‖)
    (hsmall : h*stageRowsNorm (correctedGaussStage c b k)*L≤1/2) :
    ∀ i,‖Y i-y (c i*h)‖≤(2*Cg+Cp)*h^(k+1) := by
  let D : Fin (2*k) → E := fun i=>Y i-y (c i*h)
  let X : Fin (2*k) → E := fun i=>f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h))
  let R := actualGaussStageFlowDefect c t h y f
  let P := inverseWeightedProjectedResidual c b k (actualExactFlowSamples c t h y f)
  let A := stageMatrixContinuousLinear (E:=E) (correctedGaussStage c b k)
  have hEq : D=R+(h/2) • P+h • A X := by
    funext i
    rw [show D i=Y i-y (c i*h) from rfl,hY i]
    change _=R i+(h/2) • P i+h • stageMatrixAction _ X i
    rw [← actual_corrected_stage_flow_defect_split c b t h y f i]
    simp only [stageMatrixAction,X,actualExactFlowSamples,smul_sub,Finset.sum_sub_distrib]
    abel
  have hRn : ‖R‖≤Cg*h^(2*k+1) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hRg
  have hPn : ‖P‖≤Cp*h^k := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hRp
  have hXn : ‖X‖≤L*‖D‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i=>
      (hF i).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm D i) hL))
  have hAn : ‖A X‖≤stageRowsNorm (correctedGaussStage c b k)*(L*‖D‖) :=
    (A.le_opNorm X).trans (mul_le_mul (stageMatrixContinuousLinear_bound _) hXn
      (norm_nonneg _) (stageRowsNorm_nonneg _))
  have hn := (norm_add_le (R+(h/2) • P) (h • A X)).trans
    (add_le_add (norm_add_le _ _) (le_refl _))
  rw [← hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hh (by norm_num)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hh] at hn
  have he := hn.trans (add_le_add (add_le_add hRn (mul_le_mul_of_nonneg_left hPn (by positivity)))
    (mul_le_mul_of_nonneg_left hAn hh))
  have hhalf := mul_le_mul_of_nonneg_right hsmall (norm_nonneg D)
  have he1 : h^(2*k+1)≤h^(k+1) := pow_le_pow_of_le_one hh hh1 (by omega)
  have hDn : ‖D‖≤(2*Cg+Cp)*h^(k+1) := by
    have hAhalf : h*(stageRowsNorm (correctedGaussStage c b k)*(L*‖D‖))≤(1/2)*‖D‖ := by
      convert hhalf using 1 <;> ring
    have hproj : h/2*(Cp*h^k)=(Cp/2)*h^(k+1) := by rw [pow_succ]; ring
    rw [hproj] at he
    have hlinear := mul_le_mul_of_nonneg_left he1 hCg
    nlinarith only [he,hAhalf,hlinear]
  exact fun i=>(norm_le_pi_norm D i).trans hDn

theorem actual_approximate_slope_jacobian_remainder
    (f : E → E) (D : E → E →L[ℝ] E) (z e : E) (Λ H C h : ℝ)
    (hΛ : 0≤Λ) (hH : 0≤H) (hC : 0≤C) (hh : 0≤h) (hh1 : h≤1)
    (j : E →L[ℝ] E) (hNear : ‖e‖≤C*h^(k+1))
    (hf : ∀ τ∈Icc (0:ℝ) 1, HasFDerivAt f (D (z+τ • e)) (z+τ • e))
    (hLip : ∀ τ∈Icc (0:ℝ) 1,‖D (z+τ • e)-D z‖≤Λ*‖τ • e‖)
    (hJ : ‖D z-j‖≤H*h^k) :
    ‖(f (z+e)-f z)-j e‖≤(Λ*C^2+H*C)*h^(2*k+1) := by
  have he : (f (z+e)-f z)-j e=(f (z+e)-f z-D z e)+(D z-j) e := by
    rw [ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  have hquad := actual_state_linearization_quadratic_from_local_derivative f D z e Λ hΛ hf hLip
  have hlin := ((D z-j).le_opNorm e).trans (mul_le_mul hJ hNear (norm_nonneg _) (by positivity))
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg e) hNear 2) hΛ
  have h2 : h^(2*k+2)≤h^(2*k+1) := pow_le_pow_of_le_one hh hh1 (by omega)
  have ht := (norm_add_le _ _).trans (add_le_add (hquad.trans h1) hlin)
  have hp : (C*h^(k+1))^2=C^2*h^(2*k+2) := by rw [mul_pow,← pow_mul,show (k+1)*2=2*k+2 by omega]
  have hs : h^k*h^(k+1)=h^(2*k+1) := by rw [← pow_add]; congr 1 <;> omega
  rw [hp] at ht
  refine ht.trans ?_
  calc
    _ ≤ Λ*(C^2*h^(2*k+1))+H*h^k*(C*h^(k+1)) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg C)) hΛ) le_rfl
    _ = _ := by rw [← hs]; ring

end
end RKPartAHistory

#print axioms RKPartAHistory.actual_stage_error_from_smooth_flow_rates
#print axioms RKPartAHistory.actual_approximate_slope_jacobian_remainder

namespace RKPartAHistory
open Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_operator_curve_coefficients {g : ℝ → E →L[ℝ] E} {r : ℝ} (hr : 0≤r)
    (hk : 0<k) (hg : ContDiffOn ℝ k g (Icc 0 r)) :
    ∃ a : Fin k → E →L[ℝ] E, ∃ S : ℝ, 0≤S ∧
      ∀ τ ∈ Icc (0:ℝ) r, ‖g τ-∑ j,τ^j.val • a j‖≤S*τ^k := by
  have he : k-1+1=k := by omega
  have hgs : ContDiffOn ℝ (((k-1+1:ℕ):WithTop ℕ∞)) g (Icc 0 r) := by
    rw [he]; exact hg
  obtain ⟨S,hS⟩ := exists_taylor_mean_remainder_bound hr hgs
  let a : Fin k → E →L[ℝ] E :=
    fun j=>((j.val.factorial:ℝ)⁻¹) • iteratedDerivWithin j.val g (Icc 0 r) 0
  have ha (t : ℝ) : (∑ j,t^j.val • a j)=taylorWithinEval g (k-1) (Icc 0 r) 0 t := by
    rw [taylor_within_apply,he,← Fin.sum_univ_eq_sum_range]
    simp_rw [a,sub_zero,smul_smul,mul_comm]
  refine ⟨a,max S 0,le_max_right _ _,?_⟩
  intro τ hτ
  rw [ha]
  calc
    _ ≤ S*τ^(k-1+1) := by
      have hbound := hS τ hτ
      rw [sub_zero] at hbound
      exact hbound
    _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hτ.1 _)

end
end RKPartAHistory

namespace RKPartAHistory
open Polynomial Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
theorem partA_actual_explicit_local_order_lower
    (hk : 0<k) (c b : Fin (2*k) → ℝ) (hc : Function.Injective c)
    (hc01 : ∀ i,c i∈Icc (0:ℝ) 1) (hb : ∀ i,0<b i)
    (hMo : ∀ j : ℕ, j<2*(2*k) → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (t R B L M Λ : ℝ) (hR : 0<R) (hB : 0<B) (hL : 0≤L) (hM : 0≤M) (hΛ : 0≤Λ)
    (y : ℝ → E) (f : ℝ → E → E) (D : ℝ → E → E →L[ℝ] E)
    (hODE : ∀ τ∈Icc (0:ℝ) R, HasDerivAt y (f (t+τ) (y τ)) τ)
    (hSmooth : ContDiffOn ℝ (2*k+1:ℕ) (fun τ=>f (t+τ) (y τ)) (Icc 0 R))
    (hDSmooth : ContDiffOn ℝ k (fun τ=>D τ (y τ)) (Icc 0 R))
    (hYS : ∀ τ∈Icc (0:ℝ) R,‖y τ-y 0‖≤B)
    (hLocal : ∀ τ∈Icc (0:ℝ) R, ∀ x,‖x-y 0‖≤B →
      ‖f (t+τ) x‖≤M ∧ HasFDerivAt (f (t+τ)) (D τ x) x)
    (hFLip : ∀ τ∈Icc (0:ℝ) R, ∀ x z,‖x-y 0‖≤B → ‖z-y 0‖≤B →
      ‖f (t+τ) x-f (t+τ) z‖≤L*‖x-z‖ ∧ ‖D τ x-D τ z‖≤Λ*‖x-z‖) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧
      ∀ h : ℝ, 0<h → h≤δ →
        ‖step (orderedPicardTableau (4*k) (correctedGaussStage c b k) b c) t h (y 0) f-y h‖
          ≤C*h^(2*k+2) := by
  classical
  let A := correctedGaussStage c b k
  let ρ := stageRowsNorm A
  have hρ : 0≤ρ := stageRowsNorm_nonneg _
  let u := y 0
  let C₀ := (1+ρ)*M
  have hC₀ : 0≤C₀ := by positivity
  obtain ⟨Cg,Cp,Cout,hCg,hCp,hCout,Hdef⟩ :=
    actual_flow_stage_and_output_defect_rates hk c b hc hc01 hb hMo t R hR y f hODE hSmooth
  obtain ⟨a,H,hH,hTay⟩ := actual_operator_curve_coefficients hR.le hk hDSmooth
  let Cz := 2*Cg+Cp
  have hCz : 0≤Cz := by positivity
  let CX := L*Cz
  let CR := Λ*Cz^2+H*Cz
  have hCX : 0≤CX := by positivity
  have hCR : 0≤CR := by positivity
  have hc1 (i : Fin (2*k)) : |c i|≤1 := by simpa [abs_of_nonneg (hc01 i).1] using (hc01 i).2
  obtain ⟨Ctrace,hCtrace,Htrace⟩ :=
    actual_collocation_smooth_slope_trace hk c b hc hc1 hb hMo a Cg Cp CX CR hCg hCp hCX hCR
  let Cstep := (∑ i,|b i|)*L*C₀*(ρ*L)^(4*k)
  have hCstep : 0≤Cstep := by dsimp [Cstep]; positivity
  let d := 1+ρ*M+M+ρ*L
  have hdRM : 0≤ρ*M := by positivity
  have hdRL : 0≤ρ*L := by positivity
  have hd : 0<d := by dsimp [d]; positivity
  let δ := min 1 (min R (min B (1/2)))/d
  have hδ : 0<δ := by dsimp [δ]; exact div_pos (lt_min zero_lt_one (lt_min hR (lt_min hB (by norm_num)))) hd
  refine ⟨Cstep+Ctrace+Cout,δ,by positivity,hδ,?_⟩
  intro h hh hhδ
  have hhd := (le_div_iff₀ hd).mp hhδ
  have hd1 : 1≤d := by dsimp only [d]; linarith only [hdRM,hdRL,hM]
  have hhD : h≤h*d := by simpa using mul_le_mul_of_nonneg_left hd1 hh.le
  have hh1 : h≤1 := hhD.trans (hhd.trans (min_le_left _ _))
  have hhR : h≤R := hhD.trans (hhd.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hBd : h*d≤B :=
    hhd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhHalf : h*d≤1/2 :=
    hhd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : h*ρ*M≤B := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show ρ*M≤d by dsimp only [d]; linarith only [hM,hdRL]) hh.le).trans hBd
  have hδ2 : h*1*M≤B := by
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left (show M≤d by dsimp only [d]; linarith only [hdRM,hdRL]) hh.le).trans hBd
  have hδ3 : h*ρ*L≤1/2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show ρ*L≤d by dsimp only [d]; linarith only [hdRM,hM]) hh.le).trans hhHalf
  have hNode (i : Fin (2*k)) : c i*h∈Icc (0:ℝ) R :=
    ⟨mul_nonneg (hc01 i).1 hh.le,
      (by simpa using mul_le_mul_of_nonneg_right (hc01 i).2 hh.le : c i*h≤h).trans hhR⟩
  have hM0 : ‖f t u‖≤M := by
    simpa [u] using (hLocal 0 ⟨le_rfl,hR.le⟩ (y 0) (by simpa using hB.le)).1
  obtain ⟨Y,hY,hRY,hRZ,hInit,hLipZ⟩ := actual_comparison_stage_family_in_product_ball
    A c t h B ρ L M 1 u f hh.le hB hρ hL hM zero_le_one (stageRowsNorm_bound A) hc1
    (fun i x hx=>(hLocal _ (hNode i) x hx).1)
    hM0 (fun i x z hx hz=>(hFLip _ (hNode i) x z hx hz).1)
    hδ1 hδ2 (hδ3.trans_lt (by norm_num))
  obtain ⟨hRg,hRp,hOut⟩ := Hdef h hh.le hhR
  have hYB (i : Fin (2*k)) : ‖Y i-u‖≤B := (hRY i).trans hδ1
  have hF (i : Fin (2*k)) := (hFLip _ (hNode i) (Y i) (y (c i*h)) (hYB i) (hYS _ (hNode i))).1
  have hEr := actual_stage_error_from_smooth_flow_rates c b h t L Cg Cp hh.le hh1 hL hCg hCp
    y f Y hY hRg hRp hF hδ3
  have hX (i : Fin (2*k)) :
      ‖f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h))‖≤CX*h^(k+1) := by
    exact ((hF i).trans (mul_le_mul_of_nonneg_left (hEr i) hL)).trans_eq (by dsimp [CX,Cz]; ring)
  have hRem (i : Fin (2*k)) :
      ‖(f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h)))-
        (∑ j,(c i*h)^j.val • a j) (Y i-y (c i*h))‖≤CR*h^(2*k+1) := by
    let z := y (c i*h)
    let e := Y i-z
    have hζ (τ : ℝ) (hτ : τ∈Icc (0:ℝ) 1) : ‖z+τ • e-u‖≤B := by
      have hEq : z+τ • e-u=(1-τ) • (z-u)+τ • (Y i-u) := by
        dsimp [e]
        module
      rw [hEq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hτ.2),
        abs_of_nonneg hτ.1]
      have hz := mul_le_mul_of_nonneg_left (hYS _ (hNode i)) (sub_nonneg.mpr hτ.2)
      have he := mul_le_mul_of_nonneg_left (hYB i) hτ.1
      linarith only [hz,he]
    have hd2 : ‖D (c i*h) z-(∑ j,(c i*h)^j.val • a j)‖≤H*h^k :=
      (hTay _ (hNode i)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hNode i).1
          (by simpa using mul_le_mul_of_nonneg_right (hc01 i).2 hh.le) _) hH)
    have hm := actual_approximate_slope_jacobian_remainder (k:=k) (f (t+c i*h)) (D (c i*h))
      z e Λ H Cz h hΛ hH hCz hh.le hh1 _ (hEr i)
      (fun τ hτ=>(hLocal _ (hNode i) _ (hζ τ hτ)).2)
      (fun τ hτ=>by
        have hx := (hFLip _ (hNode i) (z+τ • e) z (hζ τ hτ) (hYS _ (hNode i))).2
        simpa using hx)
      hd2
    simpa [z,e,CR] using hm
  have htr := Htrace h t y f Y hh.le hh1 hY hRg hRp hX hRem
  have hPic := actual_picard_output_error (4*k) A b c t h u f Y hh.le L C₀ ρ
    hL hC₀ hρ (stageRowsNorm_bound A) hY hInit hLipZ
  let U := u+h • ∑ i,b i • f (t+c i*h) (Y i)
  let U0 := u+h • ∑ i,b i • actualExactFlowSamples c t h y f i
  have hU : ‖U-U0‖≤Ctrace*h^(2*k+2) := by
    have he : U-U0=h • ∑ i,b i • (f (t+c i*h) (Y i)-f (t+c i*h) (y (c i*h))) := by
      simp only [U,U0,actualExactFlowSamples,Finset.sum_sub_distrib,smul_sub]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hh,show 2*k+2=2*k+1+1 by omega,pow_succ]
    exact (mul_le_mul_of_nonneg_left htr hh.le).trans_eq (by ring)
  have hV : ‖step (orderedPicardTableau (4*k) A b c) t h u f-U‖≤Cstep*h^(2*k+2) := by
    refine hPic.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hh1 (by omega)) hCstep
  let Z := step (orderedPicardTableau (4*k) A b c) t h u f
  change ‖Z-y h‖≤_
  have hN1 : ‖(Z-U)+(U-U0)‖≤Cstep*h^(2*k+2)+Ctrace*h^(2*k+2) :=
    (norm_add_le _ _).trans (add_le_add hV hU)
  have hN2 : ‖((Z-U)+(U-U0))+(U0-y h)‖≤
      Cstep*h^(2*k+2)+Ctrace*h^(2*k+2)+Cout*h^(2*k+2) :=
    (norm_add_le _ _).trans (add_le_add hN1 hOut)
  have hEq : ((Z-U)+(U-U0))+(U0-y h)=Z-y h := by abel
  rw [hEq] at hN2
  exact hN2.trans_eq (by ring)

end
end RKPartAHistory

#print axioms RKPartAHistory.partA_actual_explicit_local_order_lower

namespace RKPartAHistory
open Polynomial Set Metric Filter
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1800000 in
theorem partA_local_smooth_ivp_parameters
    (hk : 0<k) (t R₀ : ℝ) (hR₀ : 0<R₀) (y : ℝ → E) (f : ℝ → E → E)
    (hy : ContDiff ℝ (2*k+1:ℕ) y) (hf : ContDiff ℝ (2*k+2:ℕ) (Function.uncurry f))
    (hODE : ∀ τ∈Icc (0:ℝ) R₀, HasDerivAt y (f (t+τ) (y τ)) τ) :
    ∃ (R B L M Λ : ℝ) (D : ℝ → E → E →L[ℝ] E),
      0<R ∧ 0<B ∧ 0≤L ∧ 0≤M ∧ 0≤Λ ∧
      (∀ τ∈Icc (0:ℝ) R, HasDerivAt y (f (t+τ) (y τ)) τ) ∧
      ContDiffOn ℝ (2*k+1:ℕ) (fun τ=>f (t+τ) (y τ)) (Icc 0 R) ∧
      ContDiffOn ℝ k (fun τ=>D τ (y τ)) (Icc 0 R) ∧
      (∀ τ∈Icc (0:ℝ) R,‖y τ-y 0‖≤B) ∧
      (∀ τ∈Icc (0:ℝ) R, ∀ x,‖x-y 0‖≤B →
        ‖f (t+τ) x‖≤M ∧ HasFDerivAt (f (t+τ)) (D τ x) x) ∧
      (∀ τ∈Icc (0:ℝ) R, ∀ x z,‖x-y 0‖≤B → ‖z-y 0‖≤B →
        ‖f (t+τ) x-f (t+τ) z‖≤L*‖x-z‖ ∧ ‖D τ x-D τ z‖≤Λ*‖x-z‖) := by
  let u := y 0
  let z₀ : ℝ×E := (t,u)
  let F := Function.uncurry f
  let I := ContinuousLinearMap.inr ℝ ℝ E
  let Dp := fun p : ℝ×E => (fderiv ℝ F p).comp I
  let D := fun τ x=>Dp (t+τ,x)
  have hf1 : ContDiff ℝ 1 F := hf.of_le (by exact_mod_cast (show 1≤2*k+2 by omega))
  have hDk : ContDiff ℝ k Dp := by
    have hd : ContDiff ℝ k (fderiv ℝ F) := hf.fderiv_right (by exact_mod_cast (show k+1≤2*k+2 by omega))
    exact hd.clm_comp contDiff_const
  have hd1 : ContDiff ℝ 1 Dp := hDk.of_le (by exact_mod_cast hk)
  obtain ⟨L,V,hV,hlip⟩ := hf1.contDiffAt (x:=z₀) |>.exists_lipschitzOnWith
  obtain ⟨Λ,W,hW,hdlip⟩ := hd1.contDiffAt (x:=z₀) |>.exists_lipschitzOnWith
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hW)
  let B := ε/2
  have hB : 0<B := by positivity
  have hu : z₀∈V∩W := hBall (mem_ball_self hε)
  have hyCont := hy.continuous.continuousAt (x:=0)
  have hyEvent : y ⁻¹' ball u B∈nhds (0:ℝ) :=
    hyCont (ball_mem_nhds u hB)
  obtain ⟨r,hr,hyBall⟩ := Metric.mem_nhds_iff.mp hyEvent
  let R := min R₀ (min B (r/2))
  have hR : 0<R := lt_min hR₀ (lt_min hB (by positivity))
  have hR0 : R≤R₀ := min_le_left _ _
  have hRB : R≤B := (min_le_right _ _).trans (min_le_left _ _)
  have hRr : R≤r/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hYS (τ : ℝ) (hτ : τ∈Icc (0:ℝ) R) : ‖y τ-u‖≤B := by
    have hv : τ∈ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hτ.1]
      linarith [hτ.2]
    simpa only [mem_ball,dist_eq_norm] using (mem_ball.mp (hyBall hv)).le
  have hPointBall (τ : ℝ) (hτ : τ∈Icc (0:ℝ) R) (x : E) (hx : ‖x-u‖≤B) :
      (t+τ,x)∈ball z₀ ε := by
    rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
    simp only [z₀,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    exact ⟨hτ.2.trans_lt (hRB.trans_lt (by dsimp [B]; linarith)),
      hx.trans_lt (by dsimp [B]; linarith)⟩
  have hP (τ : ℝ) (hτ : τ∈Icc (0:ℝ) R) (x : E) (hx : ‖x-u‖≤B) :
      (t+τ,x)∈V∩W := hBall (hPointBall τ hτ x hx)
  have hfD (τ : ℝ) (x : E) : HasFDerivAt (f (t+τ)) (D τ x) x := by
    have hfAt : HasFDerivAt F (fderiv ℝ F (t+τ,x)) (t+τ,x) :=
      (hf.differentiable (by exact_mod_cast (show 1≤2*k+2 by omega)) (t+τ,x)).hasFDerivAt
    have hI : HasFDerivAt (fun z : E=>(t+τ,z)) I x := by
      convert (hasFDerivAt_const (t+τ) x).prodMk (hasFDerivAt_id x) using 1
    exact hfAt.comp x hI
  have hfLow : ContDiff ℝ (2*k+1:ℕ) F := hf.of_le (by exact_mod_cast Nat.le_succ (2*k+1))
  have hyLow : ContDiff ℝ k y := hy.of_le (by exact_mod_cast (show k≤2*k+1 by omega))
  have hs₁ : ContDiff ℝ (2*k+1:ℕ) (fun τ : ℝ=>f (t+τ) (y τ)) :=
    hfLow.comp ((contDiff_const.add contDiff_id).prodMk hy)
  have hs₂ : ContDiff ℝ k (fun τ : ℝ=>D τ (y τ)) :=
    hDk.comp ((contDiff_const.add contDiff_id).prodMk hyLow)
  let M := ‖F z₀‖+(L:ℝ)*ε
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨R,B,(L:ℝ),M,(Λ:ℝ),D,hR,hB,NNReal.coe_nonneg _,hM,NNReal.coe_nonneg _,
    (fun τ hτ=>hODE τ ⟨hτ.1,hτ.2.trans hR0⟩),hs₁.contDiffOn,hs₂.contDiffOn,hYS,?_,?_⟩
  · intro τ hτ x hx
    refine ⟨?_,hfD τ x⟩
    have hp := (hP τ hτ x hx).1
    have ht := hlip.dist_le_mul (t+τ,x) hp z₀ hu.1
    rw [dist_eq_norm] at ht
    have hdist : dist ((t+τ,x):ℝ×E) z₀≤ε :=
      (mem_ball.mp (hPointBall τ hτ x hx)).le
    · have he := norm_add_le (F (t+τ,x)-F z₀) (F z₀)
      rw [sub_add_cancel] at he
      change ‖F (t+τ,x)‖≤M
      have ht' : ‖F (t+τ,x)-F z₀‖ ≤ (L:ℝ)*ε :=
        ht.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg L))
      exact (he.trans (add_le_add_right ht' _)).trans_eq (by dsimp [M]; ring)
  · intro τ hτ x z hx hz
    have hx' := hP τ hτ x hx
    have hz' := hP τ hτ z hz
    have hF := hlip.dist_le_mul (t+τ,x) hx'.1 (t+τ,z) hz'.1
    have hD := hdlip.dist_le_mul (t+τ,x) hx'.2 (t+τ,z) hz'.2
    rw [dist_prod_same_left,dist_eq_norm,dist_eq_norm] at hF hD
    exact ⟨hF,hD⟩

end
end RKPartAHistory

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1800000 in
theorem corrected_gauss_explicit_eventually_decreases
    (hk : 0<k) (c b : Fin (2*k) → ℝ) (hc : Function.Injective c)
    (hMo : ∀ j : ℕ, j<2*(2*k) → (∑ i,b i*(c i)^j)=1/((j:ℝ)+1))
    (hb : ∀ i,0<b i) (u : E) (f : E → E) (hv : f u≠0)
    (hRad : ∀ x, ⟪x,f x⟫_ℝ≤0)
    (R L : ℝ) (hR : 0<R) (hL : 0≤L)
    (hLip : ∀ x y, ‖x-u‖≤R → ‖y-u‖≤R → ‖f x-f y‖≤L*‖x-y‖) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ →
      ‖step (orderedPicardTableau (4*k) (correctedGaussStage c b k) b c)
        0 h u (fun _ x => f x)‖ < ‖u‖ := by
  classical
  haveI : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨iβ,_,hiβ⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  let β := b iβ
  have hβ : 0<β := hb _
  let A := correctedGaussStage c b k
  let row := 1+∑ i,∑ j,|A i j|
  have hrow : 0≤row := by dsimp [row]; positivity
  have hRows (i : Fin (2*k)) : (∑ j,|A i j|)≤row := by
    have he : (∑ j,|A i j|)≤∑ i,∑ j,|A i j| :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (A i j))
        (Finset.mem_univ i)
    dsimp [row]
    linarith
  let cp := 1+∑ i,|c i|
  have hcp : 0≤cp := by dsimp [cp]; positivity
  have hC (i : Fin (2*k)) : |c i|≤cp := by
    have he : |c i|≤∑ i,|c i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ i)
    dsimp [cp]
    linarith
  let M := ‖f u‖+L*R
  have hM : 0≤M := by dsimp [M]; positivity
  have hM0 : ‖f u‖≤M := by dsimp [M]; linarith [mul_nonneg hL hR.le]
  have hMax (x : E) (hx : ‖x-u‖≤R) : ‖f x‖≤M := by
    have he := hLip x u hx (by simpa using hR.le)
    have hy := norm_add_le (f x-f u) (f u)
    rw [sub_add_cancel] at hy
    dsimp [M]
    linarith [mul_le_mul_of_nonneg_left hx hL]
  obtain ⟨G,ε,hG,hε,H⟩ := projected_implicit_step_power_damping hk c b hc hMo u (f u) hv
    β row M (‖u‖+R) hβ (fun i => hiβ i (Finset.mem_univ i)) hrow hM (by positivity) hRows
  let W := ∑ i,|b i|
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let B := ‖u‖+W*M
  have hB : 0≤B := by dsimp [B]; positivity
  let J := W*L*((cp+row)*M)*(row*L)^(4*k)
  have hJ : 0≤J := by dsimp [J]; positivity
  let D := 1+row*M+cp*M+row*L+L*row*M+2*B*J
  have hD : 0<D := by dsimp [D]; positivity
  let δ := min 1 (min R (min (1/2) (min ε (G/2))))/D
  have hδ : 0<δ := by
    dsimp [δ]
    exact div_pos (lt_min zero_lt_one (lt_min hR
      (lt_min (by norm_num) (lt_min hε (by positivity))))) hD
  refine ⟨δ,hδ,?_⟩
  intro h hh hhh
  have hU := (le_div_iff₀ hD).mp hhh
  have hU1 : h*D≤1 := hU.trans (min_le_left _ _)
  have hUR : h*D≤R := hU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUhalf : h*D≤1/2 :=
    hU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUeps : h*D≤ε :=
    hU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hUG : h*D≤G/2 :=
    hU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hdRM := mul_nonneg hrow hM
  have hdCM := mul_nonneg hcp hM
  have hdRL := mul_nonneg hrow hL
  have hdLRM := mul_nonneg (mul_nonneg hL hrow) hM
  have hdBJ : 0≤2*B*J := by positivity
  have ht1 : 1≤D := by dsimp only [D]; linarith only [hdRM,hdCM,hdRL,hdLRM,hdBJ]
  have hh₁ : h≤1 := (by simpa using mul_le_mul_of_nonneg_left ht1 hh.le : h≤h*D).trans hU1
  have hδ1 : h*row*M≤R := by
    have he : row*M≤D := by dsimp only [D]; linarith only [hdCM,hdRL,hdLRM,hdBJ]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hh.le).trans hUR
  have hδ2 : h*cp*M≤R := by
    have he : cp*M≤D := by dsimp only [D]; linarith only [hdRM,hdRL,hdLRM,hdBJ]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hh.le).trans hUR
  have hδ3 : h*row*L<1 := by
    have he : row*L≤D := by dsimp only [D]; linarith only [hdRM,hdCM,hdLRM,hdBJ]
    rw [mul_assoc]
    exact ((mul_le_mul_of_nonneg_left he hh.le).trans hUhalf).trans_lt (by norm_num)
  obtain ⟨Y,hY,hR_Y,hR_Z,hInit,hLip'⟩ := actual_comparison_stage_family_in_product_ball
    A c 0 h R row L M cp u (fun _ x=>f x) hh.le hR hrow hL hM hcp hRows hC
      (fun _ => hMax) hM0 (fun _ => hLip) hδ1 hδ2 hδ3
  let K := fun i=>f (Y i)
  let Yout := u+h • ∑ i,b i • K i
  let Zout := step (orderedPicardTableau (4*k) A b c) 0 h u (fun _ x=>f x)
  have heps (i : Fin (2*k)) : ‖K i-f u‖≤ε := by
    have he : L*row*M≤D := by dsimp only [D]; linarith only [hdRM,hdCM,hdRL,hdBJ]
    have h1 := hLip (Y i) u ((hR_Y i).trans hδ1) (by simpa using hR.le)
    have h2 := mul_le_mul_of_nonneg_left (hR_Y i) hL
    change ‖f (Y i)-f u‖≤_
    nlinarith [mul_le_mul_of_nonneg_left he hh.le]
  have hPower := H h Y K hh hh₁ hY (fun i=>hRad _)
    (fun i=>by
      have he := norm_add_le (Y i-u) u
      rw [sub_add_cancel] at he
      linarith [(hR_Y i).trans hδ1])
    (fun i=>hMax _ ((hR_Y i).trans hδ1)) heps
  have hDiff : ‖Zout-Yout‖≤J*h^(4*k+2) :=
    actual_picard_output_error (4*k) A b c 0 h u (fun _ x=>f x) Y hh.le L ((cp+row)*M) row
      hL (by positivity) hrow hRows hY hInit hLip'
  have hBound (U : Fin (2*k) → E) (hU : ∀ i,‖U i‖≤M) :
      ‖u+h • ∑ i,b i • U i‖≤B := by
    have he := norm_add_le u (h • ∑ i,b i • U i)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh] at he
    have hs : ‖∑ i,b i • U i‖≤W*M := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hU i) (abs_nonneg _)
    dsimp [B]
    linarith [mul_le_mul_of_nonneg_left hs hh.le,mul_le_mul_of_nonneg_right hh₁ (mul_nonneg hW hM)]
  have hBY : ‖Yout‖≤B := hBound K (fun i=>hMax _ ((hR_Y i).trans hδ1))
  have hBZ : ‖Zout‖≤B := by
    rw [show Zout=step (orderedPicardTableau (4*k) A b c) 0 h u (fun _ x=>f x) from rfl,
      ordered_picard_actual_step]
    exact hBound _ (fun i=>hMax _ (hR_Z _ i))
  have hNormDiff : ‖Zout‖-‖Yout‖≤‖Zout-Yout‖ := by
    have he := norm_add_le (Zout-Yout) Yout
    rw [sub_add_cancel] at he
    linarith
  have hSquare : ‖Zout‖^2-‖Yout‖^2≤2*B*J*h^(4*k+2) := by
    have hsum : 0≤‖Zout‖+‖Yout‖ := by positivity
    have hsum' : ‖Zout‖+‖Yout‖≤2*B := by linarith
    have he := mul_le_mul_of_nonneg_right (hNormDiff.trans hDiff) hsum
    have hf := mul_le_mul_of_nonneg_left hsum' (show 0≤J*h^(4*k+2) by positivity)
    nlinarith
  have hGoal : 2*B*J*h^(4*k+2)<G*h^(4*k) := by
    have he : 2*B*J≤D := by dsimp only [D]; linarith only [hdRM,hdCM,hdRL,hdLRM]
    have ht : 2*B*J*h^2≤G/2 := by
      have hhD := (mul_le_mul_of_nonneg_left he hh.le).trans hUG
      have hu := mul_le_mul_of_nonneg_right hh₁ (show 0≤h*(2*B*J) by positivity)
      nlinarith
    rw [pow_add]
    nlinarith [mul_lt_mul_of_pos_right (show 2*B*J*h^2<G by linarith) (pow_pos hh (4*k))]
  have he : ‖Zout‖^2<‖u‖^2 := by
    change G*h^(4*k)≤‖u‖^2-‖Yout‖^2 at hPower
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end
end RKPartAHistory

#print axioms RKPartAHistory.corrected_gauss_explicit_eventually_decreases

namespace RKPartAHistory
open scoped BigOperators InnerProductSpace Matrix
noncomputable section

theorem actual_picard_autonomous_fixes_equilibrium
    {s : ℕ} (m : ℕ) (a : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (f : E → E) (hf : f u=0) (h : ℝ) :
    step (orderedPicardTableau m a b c) 0 h u (fun _ x=>f x)=u := by
  have he (n : ℕ) : ∀ i, paperPicardStage a c 0 h u (fun _ x=>f x) n i=u := by
    induction n with
    | zero => intro i; simp [paperPicardStage,hf]
    | succ n ih => intro i; simp [paperPicardStage,ih,hf]
  rw [ordered_picard_actual_step]
  simp [he,hf]

theorem partA_actual_explicit_autonomous_pointwise_energy
    (k : ℕ) (hk : 0<k) :
    ∃ T : Tableau (1+(4*k+1)*(2*k)),
      (∀ i, T.c i=∑ j,T.a i j) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (f : E → E) (u : E) (hRad : ∀ x,⟪x,f x⟫_ℝ≤0)
        (hLocal : ∃ R L : ℝ, 0<R ∧ 0≤L ∧
          ∀ x y, ‖x-u‖≤R → ‖y-u‖≤R → ‖f x-f y‖≤L*‖x-y‖),
        (f u=0 → ∀ h : ℝ, step T 0 h u (fun _ x=>f x)=u) ∧
        (f u≠0 → ∃ δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ →
          ‖step T 0 h u (fun _ x=>f x)‖<‖u‖) := by
  obtain ⟨c,b,hc,_,hb,hMo⟩ := gaussianUnitRule_exists (s:=2*k) (by omega)
  let A := correctedGaussStage c b k
  have hA (i : Fin (2*k)) : (∑ j,A i j)=c i := by
    simpa [A] using corrected_gauss_C c b hc k 0 (by omega) hk i
  refine ⟨orderedPicardTableau (4*k) A b c,ordered_picard_tableau_row_sums _ _ _ _ hA,?_⟩
  intro E _ _ _ f u hRad hLocal
  constructor
  · exact actual_picard_autonomous_fixes_equilibrium (4*k) A b c u f
  · intro hv
    obtain ⟨R,L,hR,hL,hLip⟩ := hLocal
    exact corrected_gauss_explicit_eventually_decreases hk c b hc hMo hb u f hv hRad R L hR hL hLip

end
end RKPartAHistory

#print axioms RKPartAHistory.partA_actual_explicit_autonomous_pointwise_energy

namespace RKPartAHistory
open Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section

universe v

/-- The actual ordinary finite explicit tableau of Part I, Theorem A. The local-order
statement is for smooth nonautonomous equations, as in the manuscript. -/
theorem partA_unbounded_classical_order_pointwise_energy (k : ℕ) (hk : 0<k) :
    ∃ T : Tableau (1+(4*k+1)*(2*k)),
      (∀ i, T.c i=∑ j,T.a i j) ∧
      (∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (f : E → E) (u : E) (hRad : ∀ x,⟪x,f x⟫_ℝ≤0)
        (hLocal : ∃ R L : ℝ, 0<R ∧ 0≤L ∧
          ∀ x y, ‖x-u‖≤R → ‖y-u‖≤R → ‖f x-f y‖≤L*‖x-y‖),
          (f u=0 → ∀ h : ℝ, step T 0 h u (fun _ x=>f x)=u) ∧
          (f u≠0 → ∃ δ : ℝ, 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ →
            ‖step T 0 h u (fun _ x=>f x)‖<‖u‖)) ∧
      (∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (t R : ℝ) (hR : 0<R) (y : ℝ → E) (f : ℝ → E → E)
        (hy : ContDiff ℝ (2*k+1:ℕ) y) (hf : ContDiff ℝ (2*k+2:ℕ) (Function.uncurry f))
        (hODE : ∀ τ∈Icc (0:ℝ) R, HasDerivAt y (f (t+τ) (y τ)) τ),
          ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ →
            ‖step T t h (y 0) f-y h‖≤C*h^(2*k+2)) ∧
      (triangularPartAExact k 0=0) ∧
      (∀ τ : ℝ, HasDerivAt (triangularPartAExact k)
        (triangularPartAField k τ (triangularPartAExact k τ)) τ) ∧
      (∃ D : ℝ, 0<D ∧ ∀ h : ℝ,
        step T 0 h 0 (triangularPartAField k) 1-triangularPartAExact k h 1=D*h^(2*k+2)) := by
  obtain ⟨c,b,hc,hc01,hb,hMo⟩ := gaussianUnitRule_exists (s:=2*k) (by omega)
  let A := correctedGaussStage c b k
  have hA (i : Fin (2*k)) : (∑ j,A i j)=c i := by
    simpa [A] using corrected_gauss_C c b hc k 0 (by omega) hk i
  refine ⟨orderedPicardTableau (4*k) A b c,ordered_picard_tableau_row_sums _ _ _ _ hA,?_,?_,
    triangular_partA_exact_initial k,triangular_partA_exact_solves k,
    partA_actual_triangular_defect_exact_and_positive hk c b hc hb⟩
  · intro E _ _ _ f u hRad hLocal
    constructor
    · exact actual_picard_autonomous_fixes_equilibrium (4*k) A b c u f
    · intro hv
      obtain ⟨R,L,hR,hL,hLip⟩ := hLocal
      exact corrected_gauss_explicit_eventually_decreases hk c b hc hMo hb u f hv hRad R L hR hL hLip
  · intro E _ _ _ t R hR y f hy hf hODE
    obtain ⟨R',B,L,M,Λ,D,hR',hB,hL,hM,hΛ,hODE',hSmooth,hDSmooth,hYS,hLocal,hFLip⟩ :=
      partA_local_smooth_ivp_parameters hk t R hR y f hy hf hODE
    exact partA_actual_explicit_local_order_lower hk c b hc (fun i=>⟨(hc01 i).1.le,(hc01 i).2.le⟩)
      hb hMo t R' B L M Λ hR' hB hL hM hΛ y f D hODE' hSmooth hDSmooth hYS hLocal hFLip

end
end RKPartAHistory

#print axioms RKPartAHistory.partA_unbounded_classical_order_pointwise_energy

namespace RKPartAHistory
open Set
open scoped BigOperators InnerProductSpace Matrix
noncomputable section

theorem partA_triangular_no_order_above (k : ℕ) (T : Tableau (1+(4*k+1)*(2*k)))
    (hDef : ∃ D : ℝ, 0<D ∧ ∀ h : ℝ,
      step T 0 h 0 (triangularPartAField k) 1-triangularPartAExact k h 1=D*h^(2*k+2)) :
    ¬ ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ h : ℝ, 0<h → h≤δ →
      ‖step T 0 h 0 (triangularPartAField k)-triangularPartAExact k h‖≤C*h^(2*k+3) := by
  obtain ⟨D,hD,HD⟩ := hDef
  rintro ⟨C,δ,hC,hδ,H⟩
  let h := min δ (D/(2*(C+1)))
  have hh : 0<h := lt_min hδ (by positivity)
  have hhδ : h≤δ := min_le_left _ _
  have hhD : h≤D/(2*(C+1)) := min_le_right _ _
  have hCH : C*h<D := by
    have hCd : 0<2*(C+1) := by positivity
    have he := (le_div_iff₀ hCd).mp hhD
    nlinarith [mul_nonneg hh.le hC]
  have hnorm : |step T 0 h 0 (triangularPartAField k) 1-triangularPartAExact k h 1| ≤
      ‖step T 0 h 0 (triangularPartAField k)-triangularPartAExact k h‖ := by
    let v : RKStageSpace 2 := step T 0 h 0 (triangularPartAField k)-triangularPartAExact k h
    have hv := PiLp.norm_apply_le (p:=2) v (1 : Fin 2)
    rw [Real.norm_eq_abs] at hv
    exact hv
  have he := hnorm.trans (H h hh hhδ)
  have hpow : h^(2*k+3)=h^(2*k+2)*h := by rw [show 2*k+3=2*k+2+1 by omega,pow_succ]
  rw [HD h,abs_of_pos (mul_pos hD (pow_pos hh _)),hpow] at he
  have hlt := mul_lt_mul_of_pos_right hCH (pow_pos hh (2*k+2))
  nlinarith only [he,hlt]

end
end RKPartAHistory

#print axioms RKPartAHistory.partA_triangular_no_order_above
