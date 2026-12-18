import TFIMCycleMetric
import TFIMCycleScalar
import TFIMWeightedSchur
import Mathlib.Algebra.BigOperators.Fin

namespace SignedTFIM
open Filter
open scoped BigOperators Matrix Topology

noncomputable def cycleWeightLog {M : ℕ} [NeZero M] (l : ZMod M) (γ δ : ℝ) (k : ZMod M) :=
  γ*(cycleDistFromOrigin (k-l)*δ)

noncomputable def blockCovariance {N : Type*} [DecidableEq N] {M : ℕ} [NeZero M]
    (δ : ℝ) (C : N → ZMod M → ZMod M → ℝ) : Matrix (N × ZMod M) (N × ZMod M) ℝ :=
  fun a b => if a.1=b.1 then δ * C a.1 a.2 b.2 else 0

theorem sumWeightedCycle_row {M : ℕ} [NeZero M]
    (η γ δ : ℝ) (hη : 0 < η) (hγ : 0 ≤ γ) (hlt : γ < 2*η) (hδ : 0 < δ)
    (C : ZMod M → ZMod M → ℝ) (k l : ZMod M)
    (hC : ∀ j, |C k j| ≤ Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ))) :
    δ*(∑ j, |C k j| * Real.cosh (cycleWeightLog l γ δ k-cycleWeightLog l γ δ j))
       ≤ cycleWeightedRow η γ δ := by
  classical
  let e : Fin M ≃ ZMod M := Equiv.ofBijective (fun d : Fin M => (d.val : ZMod M)+k) (by
    constructor
    · intro a b h
      apply Fin.ext
      have hh := congrArg ZMod.val (add_right_cancel h)
      simpa only [ZMod.val_cast_of_lt a.isLt,ZMod.val_cast_of_lt b.isLt] using hh
    · intro j
      refine ⟨⟨(j-k).val,ZMod.val_lt _⟩,?_⟩
      change ((j-k).val : ZMod M)+k=j
      rw [ZMod.natCast_val,ZMod.cast_id,sub_add_cancel])
  have eapp (d : Fin M) : e d = (d.val : ZMod M)+k := rfl
  have he (d : Fin M) : (e d-k).val = d.val := by
    rw [eapp,add_sub_cancel_right,ZMod.val_cast_of_lt d.isLt]
  have H : (∑ j : ZMod M, |C k j| * Real.cosh (cycleWeightLog l γ δ k-cycleWeightLog l γ δ j)) =
      ∑ d ∈ Finset.range M, |C k ((d : ZMod M)+k)| *
        Real.cosh (cycleWeightLog l γ δ k-cycleWeightLog l γ δ ((d : ZMod M)+k)) := by
    rw [← Equiv.sum_comp e (fun j => |C k j| * Real.cosh (cycleWeightLog l γ δ k-cycleWeightLog l γ δ j))]
    simp only [eapp]
    change (∑ d : Fin M, |C k ((d.val : ZMod M)+k)| *
        Real.cosh (cycleWeightLog l γ δ k-cycleWeightLog l γ δ ((d.val : ZMod M)+k))) = _
    exact Fin.sum_univ_eq_sum_range (fun d : ℕ => |C k ((d : ZMod M)+k)| *
      Real.cosh (cycleWeightLog l γ δ k-cycleWeightLog l γ δ ((d : ZMod M)+k))) M
  rw [H]
  apply twoArcWeightedRow_bound η γ δ hη hγ hlt hδ M
  · intro d hd
    have he' := he ⟨d,Finset.mem_range.mp hd⟩
    have hh := (cycleWeightDifference_le_arcs k (e ⟨d,Finset.mem_range.mp hd⟩) l γ δ hγ hδ.le).1
    rwa [he',eapp] at hh
  · intro d hd
    have he' := he ⟨d,Finset.mem_range.mp hd⟩
    have hh := (cycleWeightDifference_le_arcs k (e ⟨d,Finset.mem_range.mp hd⟩) l γ δ hγ hδ.le).2
    rwa [he',eapp] at hh
  · intro d hd
    have he' := he ⟨d,Finset.mem_range.mp hd⟩
    have hh := hC (e ⟨d,Finset.mem_range.mp hd⟩)
    rwa [he',eapp] at hh


theorem blockCovariance_tilted_bound {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (η γ δ : ℝ) (hη : 0 < η) (hγ : 0 ≤ γ) (hlt : γ < 2*η)
    (hδ : 0 < δ) (C : N → ZMod M → ZMod M → ℝ)
    (hSym : ∀ i k j, C i k j=C i j k)
    (hC : ∀ i k j, |C i k j| ≤ Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ)))
    (l : ZMod M) (x : (N × ZMod M) → ℝ) :
    quadratic (expTilted (fun a => cycleWeightLog l γ δ a.2) (blockCovariance δ C)) x
      ≤ cycleWeightedRow η γ δ*(∑ a, (x a)^2) := by
  classical
  apply expTilted_quadratic_schur
  · intro a b
    by_cases h : a.1=b.1
    · simp only [blockCovariance,if_pos h,if_pos h.symm]
      rw [← h,hSym]
    · simp [blockCovariance,h,Ne.symm h]
  · intro a
    rw [Fintype.sum_prod_type]
    have H (i : N) : (∑ j : ZMod M,
        |blockCovariance δ C a (i,j)| *
          Real.cosh (cycleWeightLog l γ δ a.2-cycleWeightLog l γ δ j)) =
        (if a.1=i then δ*(∑ j : ZMod M, |C a.1 a.2 j| *
          Real.cosh (cycleWeightLog l γ δ a.2-cycleWeightLog l γ δ j)) else 0) := by
      by_cases h : a.1=i
      · simp only [blockCovariance,if_pos h,abs_mul, abs_of_pos hδ,← Finset.mul_sum, mul_assoc]
      · simp [blockCovariance,h]
    simp only [H,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact sumWeightedCycle_row η γ δ hη hγ hlt hδ (C a.1) a.2 l (hC a.1 a.2)


noncomputable def sameTimeOperator {N : Type*} {M : ℕ} [NeZero M]
    (A : Matrix N N ℝ) : Matrix (N × ZMod M) (N × ZMod M) ℝ :=
  fun a b => if a.2=b.2 then A a.1 b.1 else 0

theorem expTilted_sameTime {N : Type*} {M : ℕ} [NeZero M]
    (A : Matrix N N ℝ) (d : ZMod M → ℝ) :
    expTilted (fun a : N × ZMod M => d a.2) (sameTimeOperator A) = sameTimeOperator A := by
  ext a b
  by_cases h : a.2=b.2
  · simp [expTilted,sameTimeOperator,h]
  · simp [expTilted,sameTimeOperator,h]

theorem quadratic_sub {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadratic (fun i j => A i j-B i j) x = quadratic A x-quadratic B x := by
  unfold quadratic
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem weightedHessian_uniform_margin (η W γ : ℝ) (hW : 0 < W) (hη : W < η)
    (hγ : 0 ≤ γ) (hg : γ < 2*Real.sqrt (η*(η-W))) :
    ∃ c > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (N : Type*) [Fintype N] [DecidableEq N]
      (M : ℕ) [NeZero M] (Qinv : Matrix N N ℝ) (C : N → ZMod M → ZMod M → ℝ)
      (hSym : ∀ i k j, C i k j=C i j k)
      (hC : ∀ i k j, |C i k j| ≤ Real.exp (-2*η*((j-k).val*δ))+
         Real.exp (-2*η*((M-(j-k).val : ℕ)*δ)))
      (l : ZMod M) (x : (N × ZMod M) → ℝ)
      (hQinv : W⁻¹*(∑ a, (x a)^2) ≤ quadratic (sameTimeOperator Qinv) x),
      c*(∑ a, (x a)^2) ≤ quadratic
       (expTilted (fun a => cycleWeightLog l γ δ a.2)
          (sameTimeOperator Qinv-blockCovariance δ C)) x := by
  have hη0 := hW.trans hη
  have hh : 0 < η*(η-W) := mul_pos hη0 (sub_pos.mpr hη)
  have hs := Real.sq_sqrt hh.le
  have hsp := Real.sqrt_pos.mpr hh
  have hs' : γ^2 < 4*η*(η-W) := by
    nlinarith [mul_pos (sub_pos.mpr hg) (show 0 < 2*Real.sqrt (η*(η-W))+γ by linarith)]
  have hlt : γ < 2*η := by
    by_contra hn
    have hm : 0 ≤ (γ-2*η)*(γ+2*η) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_pos hW hη0]
  let L := 4*η/(4*η^2-γ^2)
  have hL : L < W⁻¹ := by
    have hd : 0 < 4*η^2-γ^2 := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 2*η+γ by linarith)]
    dsimp [L]
    rw [inv_eq_one_div,div_lt_div_iff₀ hd hW]
    nlinarith
  let c := (W⁻¹-L)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have he := (cycleWeightedRow_limit η γ hη0 hγ hlt).eventually_lt
    (tendsto_const_nhds (x := W⁻¹-c)) (show L < W⁻¹-c by dsimp [c]; linarith)
  refine ⟨c,hc,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with δ hd hδ
  intro N _ _ M _ Qinv C hSym hC l x hQinv
  have hblock := blockCovariance_tilted_bound η γ δ hη0 hγ hlt hδ C hSym hC l x
  have hSub : expTilted (fun a : N × ZMod M => cycleWeightLog l γ δ a.2)
    (sameTimeOperator Qinv-blockCovariance δ C) =
      fun i j => (expTilted (fun a => cycleWeightLog l γ δ a.2) (sameTimeOperator Qinv)) i j -
        (expTilted (fun a => cycleWeightLog l γ δ a.2) (blockCovariance δ C)) i j := by
    ext i j
    simp only [expTilted,Matrix.sub_apply,mul_sub]
  rw [hSub,quadratic_sub,expTilted_sameTime]
  have hx : 0 ≤ ∑ a, (x a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Hd := mul_le_mul_of_nonneg_right hd.le hx
  linarith
#print axioms weightedHessian_uniform_margin
#print axioms blockCovariance_tilted_bound
#print axioms sumWeightedCycle_row
end SignedTFIM
