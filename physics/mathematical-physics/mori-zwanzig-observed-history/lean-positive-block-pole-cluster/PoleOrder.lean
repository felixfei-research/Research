import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import PoleDivisor
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem analytic_det_entries {F : ℂ→Matrix I I ℂ} {z : ℂ}
    (H : ∀ i j, AnalyticAt ℂ (fun w => F w i j) z) : AnalyticAt ℂ (fun w => (F w).det) z := by
  classical
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro i _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro j _
  exact H _ _

theorem det_order_of_zero_columns (F : ℂ→Matrix I I ℂ) (z : ℂ) (s : Finset I)
    (H : ∀ i j, AnalyticAt ℂ (fun w => F w i j) z)
    (hzero : ∀ j∈s, ∀ i, F z i j = 0) :
    (s.card : ℕ∞) ≤ analyticOrderAt (fun w => (F w).det) z := by
  classical
  have factor (i j : I) : ∃ g : ℂ→ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, F w i j = (if j∈s then w-z else 1)*g w := by
    by_cases hj : j∈s
    · have hh : (1:ℕ) ≤ analyticOrderAt (fun w => F w i j) z := by
        rw [Nat.cast_one,ENat.one_le_iff_ne_zero]
        exact fun h => (H i j).analyticOrderAt_eq_zero.mp h (hzero j hj i)
      obtain ⟨g,hg,h⟩ := (natCast_le_analyticOrderAt (H i j)).mp hh
      exact ⟨g,hg,by simpa only [pow_one,smul_eq_mul,if_pos hj] using h⟩
    · exact ⟨_,H i j,Eventually.of_forall fun w => by simp [hj]⟩
  choose g hg he using factor
  have H' : ∀ᶠ w in 𝓝 z, ∀ i j, F w i j = (if j∈s then w-z else 1)*g i j w := by
    simpa only [Filter.eventually_all] using he
  apply (natCast_le_analyticOrderAt (analytic_det_entries H)).mpr
  refine ⟨fun w => (Matrix.of (fun i j => g i j w)).det,analytic_det_entries hg,?_⟩
  filter_upwards [H'] with w h
  let v : I→ℂ := fun j => if j∈s then w-z else 1
  have Fw : F w = Matrix.of (fun i j => g i j w) * Matrix.diagonal v := by
    ext i j
    rw [Matrix.mul_diagonal,h]
    exact mul_comm _ _
  rw [Fw,Matrix.det_mul,Matrix.det_diagonal]
  have X : (∏ j : I,v j) = (w-z)^s.card := by
    have := Finset.prod_filter (s:=(Finset.univ : Finset I)) (p:=fun j => j∈s) (f:=fun _ => w-z)
    simpa [v] using this.symm
  rw [X,smul_eq_mul,mul_comm]

#print axioms det_order_of_zero_columns
end MZPoleCluster

namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem det_order_ge_kernel_finrank (F : ℂ→Matrix I I ℂ) (z : ℂ)
    (H : ∀ i j, AnalyticAt ℂ (fun w => F w i j) z) :
    (Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (F z))) : ℕ∞) ≤
      analyticOrderAt (fun w => (F w).det) z := by
  classical
  let V := I→ℂ
  let A := Matrix.toLin' (F z)
  let K := LinearMap.ker A
  let b := Module.Free.chooseBasis ℂ K
  let J := Module.Free.ChooseBasisIndex ℂ K
  have vLI : LinearIndependent ℂ (fun j : J => ((b j : K) : V)) :=
    b.linearIndependent.map' K.subtype (by rw [Submodule.ker_subtype])
  let bV := Module.Basis.sumExtend vLI
  let TI := J ⊕ Module.Basis.sumExtendIndex vLI
  letI : Fintype J := Fintype.ofFinite _
  letI : Finite TI := Module.Finite.finite_basis bV
  letI : Fintype TI := Fintype.ofFinite _
  let B : ℂ→Matrix TI TI ℂ := fun w => LinearMap.toMatrix bV bV (Matrix.toLin' (F w))
  have HB (i j : TI) : AnalyticAt ℂ (fun w => B w i j) z := by
    let L : Matrix I I ℂ →ₗ[ℂ] ℂ :=
      ((LinearMap.proj j : (TI → ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.proj i)) ∘ₗ
        (LinearMap.toMatrix bV bV).toLinearMap ∘ₗ Matrix.toLin'.toLinearMap
    have E_F : F = fun w => ∑ i : I, ∑ j : I, F w i j • Matrix.single i j (1:ℂ) := by
      funext w
      conv_lhs => rw [Matrix.matrix_eq_sum_single (F w)]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [Matrix.smul_single]
    have aF : AnalyticAt ℂ F z := by
      rw [E_F]
      apply Finset.analyticAt_fun_sum
      intro i _
      apply Finset.analyticAt_fun_sum
      intro j _
      exact (H i j).smul analyticAt_const
    exact (L.toContinuousLinearMap.analyticAt _).comp aF
  let s : Finset TI := (Finset.univ : Finset J).map ⟨Sum.inl,Sum.inl_injective⟩
  have hzero (j : TI) (hj : j∈s) (i : TI) : B z i j = 0 := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hj
    have E : bV (Sum.inl q) = (b q : V) := by
      unfold bV Module.Basis.sumExtend
      simp only [Module.Basis.reindex_apply,Equiv.symm_symm,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.Set.sumDiffSubset_apply_inl,Module.Basis.extend_apply_self]
      rfl
    change B z i (Sum.inl q)=0
    simp only [B,LinearMap.toMatrix_apply,E]
    have H0 : A (b q) = 0 := (b q).property
    change (bV.repr (A (b q))) i = 0
    rw [H0,map_zero,Finsupp.zero_apply]
  have O := det_order_of_zero_columns B z s HB hzero
  have S : s.card = Module.finrank ℂ K := by
    rw [show s.card = Fintype.card J by simp [s]]
    exact (Module.finrank_eq_card_basis (ι:=J) b).symm
  have EQ : (fun w => (B w).det) = fun w => (F w).det := by
    funext w
    change (LinearMap.toMatrix bV bV (Matrix.toLin' (F w))).det = (F w).det
    have T := LinearMap.det_toMatrix bV (Matrix.toLin' (F w))
    have X := LinearMap.det_toLin' (F w)
    exact T.trans X
  rw [S,EQ] at O
  exact O

#print axioms det_order_ge_kernel_finrank
end MZPoleCluster
