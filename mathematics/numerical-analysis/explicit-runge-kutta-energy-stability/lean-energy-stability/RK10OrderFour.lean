import RK10
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

namespace RK10
open scoped BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def augmentedField (f : ℝ → E → E) (p : ℝ × E) : ℝ × E :=
  (1, f p.1 p.2)

def augmentedStage (t : ℝ) (u : E) (f : ℝ → E → E) (i : I) (h : ℝ) : ℝ × E :=
  (t + c i * h, Y t h u f i)

theorem stage_zero_step (t : ℝ) (u : E) (f : ℝ → E → E) (i : I) :
    Y t 0 u f i = u := by
  rw [Y]
  simp

theorem augmented_recurrence (t : ℝ) (u : E) (f : ℝ → E → E) (i : I) (h : ℝ) :
    augmentedStage t u f i h = (t,u) +
      h • ∑ j, a i j • augmentedField f (augmentedStage t u f j h) := by
  apply Prod.ext
  · change t + c i*h = t + h * (∑ j, a i j * (1:ℝ))
    simp only [mul_one, ← abscissa_is_row_sum]
    ring
  · change Y t h u f i = u + h • ∑ j, a i j • K t h u f j
    exact stage t h u f i

theorem stage_contDiffAt_h (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    ContDiffAt ℝ 5 (fun h : ℝ => Y t h u f i) 0 := by
  have H (n : ℕ) : ∀ j : I, j.val = n →
      ContDiffAt ℝ 5 (fun h : ℝ => Y t h u f j) 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      have hs (k : I) : ContDiffAt ℝ 5
          (fun h : ℝ => if hk : k.val < j.val then
            a j k • f (t + c k * h) (Y t h u f k) else 0) 0 := by
        by_cases hk : k.val < j.val
        · have ht : ContDiffAt ℝ 5 (fun h : ℝ => t+c k*h) 0 := by fun_prop
          have hy := ih k.val (hj ▸ hk) k rfl
          have hp := ht.prodMk hy
          have hc : ContDiffAt ℝ 5
              (Function.uncurry f ∘ fun h : ℝ => (t+c k*h,Y t h u f k)) 0 := by
            apply ContDiffAt.comp _ _ hp
            simpa [stage_zero_step] using hf
          simpa [hk, Function.comp_def, Function.uncurry] using
            ((contDiffAt_const : ContDiffAt ℝ 5 (fun _ : ℝ => a j k) 0).smul hc)
        · simp [hk, contDiffAt_const]
      have hsum := ContDiffAt.sum (s := Finset.univ) (fun k _ => hs k)
      have hid : ContDiffAt ℝ 5 (fun h : ℝ => h) 0 := contDiffAt_id
      have hu : ContDiffAt ℝ 5 (fun _ : ℝ => u) 0 := contDiffAt_const
      convert hu.add (hid.smul hsum) using 1
      funext h
      rw [Y]
  exact H i.val i rfl

end
end RK10

namespace RK10Order
open Filter
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem iterDeriv_differentiable (W : ℝ → X) (x : ℝ) (m : ℕ)
    (h : ContDiffAt ℝ 5 W x) (hm : m < 5) :
    DifferentiableAt ℝ (iteratedDeriv m W) x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m W) x :=
    h.differentiableAt_iteratedFDeriv (by exact_mod_cast hm)
  change DifferentiableAt ℝ (fun y => iteratedDeriv m W y) x
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  exact hd.continuousMultilinear_apply_const _

theorem iterDeriv_mul_time_eventually (W : ℝ → X) (hW : ContDiffAt ℝ 5 W 0)
    (n : ℕ) (hn : n < 4) :
    iteratedDeriv (n+1) (fun h : ℝ => h • W h) =ᶠ[𝓝 (0:ℝ)]
      fun h => h • iteratedDeriv (n+1) W h + (n+1 : ℝ) • iteratedDeriv n W h := by
  induction n with
  | zero =>
    filter_upwards [hW.eventually (by simp)] with x hx
    rw [iteratedDeriv_one, iteratedDeriv_zero]
    have hD := ((hx.differentiableAt (by norm_num)).hasDerivAt)
    simpa only [Nat.cast_zero, zero_add, one_smul, id_eq, iteratedDeriv_one] using ((hasDerivAt_id x).smul hD).deriv
  | succ n ih =>
    have hprev := ih (by omega)
    filter_upwards [hprev.eventuallyEq_nhds, hW.eventually (by simp)] with x hp hx
    rw [iteratedDeriv_succ, hp.deriv_eq]
    have h₁ := (iterDeriv_differentiable W x (n+1) hx (by omega)).hasDerivAt
    have h₂ := (iterDeriv_differentiable W x n hx (by omega)).hasDerivAt
    have hd := (((hasDerivAt_id x).smul h₁).add (h₂.const_smul (n+1:ℝ))).deriv
    change deriv (fun h : ℝ => h • iteratedDeriv (n+1) W h +
      (n+1:ℝ) • iteratedDeriv n W h) x = _ at hd
    rw [hd]
    simp only [id_eq, one_smul, ← iteratedDeriv_succ, Nat.cast_succ]
    module

#print axioms iterDeriv_mul_time_eventually
end RK10Order

namespace RK10Order
open Filter
open scoped Topology BigOperators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finite_sum_jet {I : Type*} (s : Finset I) (W : I → ℝ → X)
    (n : ℕ) (hs : ∀ i ∈ s, ContDiffAt ℝ n (W i) 0) :
    iteratedDeriv n (fun h => ∑ i ∈ s, W i h) 0 =
      ∑ i ∈ s, iteratedDeriv n (W i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases n with
    | zero => simp
    | succ n => simp [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_const_of_ne]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hA := hs i (Finset.mem_insert_self _ _)
    have hS (j : I) (hj : j ∈ s) := hs j (Finset.mem_insert_of_mem hj)
    exact (iteratedDeriv_add hA (ContDiffAt.sum hS)).trans
      (congrArg (fun z => iteratedDeriv n (W i) 0 + z) (ih hS))

theorem affine_sum_jet {I : Type*} [Fintype I] (p : X) (a : I → ℝ)
    (W : I → ℝ → X) (hs : ∀ i, ContDiffAt ℝ 5 (W i) 0)
    (n : ℕ) (hn : n < 4) :
    iteratedDeriv (n+1) (fun h => p + h • ∑ i, a i • W i h) 0 =
      (n+1 : ℝ) • ∑ i, a i • iteratedDeriv n (W i) 0 := by
  have hS : ContDiffAt ℝ 5 (fun h => ∑ i, a i • W i h) 0 :=
    ContDiffAt.sum fun i _ => (contDiffAt_const : ContDiffAt ℝ 5 (fun _ : ℝ => a i) 0).smul (hs i)
  rw [iteratedDeriv_const_add (by omega : 0 < n+1)]
  have H := (iterDeriv_mul_time_eventually _ hS n hn).eq_of_nhds
  rw [H, zero_smul, zero_add]
  congr 1
  rw [finite_sum_jet Finset.univ (fun i h => a i • W i h) n]
  · apply Finset.sum_congr rfl
    intro i _
    exact iteratedDeriv_const_smul ((hs i).of_le (by exact_mod_cast (show n ≤ 5 by omega))) (a i)
  · intro i _
    exact (contDiffAt_const : ContDiffAt ℝ n (fun _ : ℝ => a i) 0).smul
      ((hs i).of_le (by exact_mod_cast (show n ≤ 5 by omega)))

#print axioms affine_sum_jet
end RK10Order



namespace RK10Order
open Filter
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem solution_jets (F : X → X) (U : ℝ → X)
    (hF : ContDiffAt ℝ 3 F (U 0)) (hU : ContDiffAt ℝ 3 U 0)
    (hode : deriv U =ᶠ[𝓝 0] F ∘ U) :
    let p := F (U 0)
    let A := fderiv ℝ F (U 0)
    let B := iteratedFDeriv ℝ 2 F (U 0)
    let C := iteratedFDeriv ℝ 3 F (U 0)
    let v := A p
    let w := A v
    let q := B ![p,p]
    deriv U 0 = p ∧ iteratedDeriv 2 U 0 = v ∧
    iteratedDeriv 3 U 0 = q+w ∧
    iteratedDeriv 4 U 0 = C (fun _ => p) + B ![v,p] +
      2 • B ![p,v] + A (q+w) := by
  dsimp only
  have hF2 : ContDiffAt ℝ 2 F (U 0) := hF.of_le (by norm_num)
  have hU2 : ContDiffAt ℝ 2 U 0 := hU.of_le (by norm_num)
  have h1 : deriv U 0 = F (U 0) := hode.eq_of_nhds
  have h2 : iteratedDeriv 2 U 0 = fderiv ℝ F (U 0) (F (U 0)) := by
    rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ']
    rw [hode.iteratedDeriv_eq 1, iteratedDeriv_one]
    have hf := (hF.differentiableAt (by norm_num)).hasFDerivAt
    have hu := (hU.differentiableAt (by norm_num)).hasDerivAt
    rw [(hf.comp_hasDerivAt 0 hu).deriv, h1]
  have h3 : iteratedDeriv 3 U 0 =
      iteratedFDeriv ℝ 2 F (U 0) ![F (U 0), F (U 0)] +
      fderiv ℝ F (U 0) (fderiv ℝ F (U 0) (F (U 0))) := by
    rw [show (3 : ℕ) = 2+1 by decide, iteratedDeriv_succ']
    rw [hode.iteratedDeriv_eq 2, iteratedDeriv_vcomp_two hF2 hU2, h1, h2]
    congr 1
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨h1, h2, h3, ?_⟩
  rw [show (4 : ℕ) = 3+1 by decide, iteratedDeriv_succ']
  rw [hode.iteratedDeriv_eq 3, iteratedDeriv_vcomp_three hF hU, h1, h2, h3]

#print axioms solution_jets
end RK10Order

namespace RK10
open scoped BigOperators
open RK10Order
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stageSlope (t : ℝ) (u : E) (f : ℝ → E → E) (i : I) :=
  augmentedField f ∘ augmentedStage t u f i

theorem stage_zero_aug (t : ℝ) (u : E) (f : ℝ → E → E) (i : I) :
    augmentedStage t u f i 0 = (t,u) := by
  simp [augmentedStage, stage_zero_step]

theorem augmentedField_smooth (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) :
    ContDiffAt ℝ 5 (augmentedField f) (t,u) := by
  exact (contDiffAt_const : ContDiffAt ℝ 5 (fun _ : ℝ × E => (1:ℝ)) (t,u)).prodMk hf

theorem augmentedStage_smooth (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    ContDiffAt ℝ 5 (augmentedStage t u f i) 0 :=
  (show ContDiffAt ℝ 5 (fun h : ℝ => t + c i*h) 0 by fun_prop).prodMk
    (stage_contDiffAt_h t u f hf i)

theorem stageSlope_smooth (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    ContDiffAt ℝ 5 (stageSlope t u f i) 0 := by
  apply ContDiffAt.comp _ _ (augmentedStage_smooth t u f hf i)
  rw [stage_zero_aug]
  exact augmentedField_smooth t u f hf

theorem true_stage_derivative_recursion (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) (n : ℕ) (hn : n < 4) :
    iteratedDeriv (n+1) (augmentedStage t u f i) 0 =
      (n+1 : ℝ) • ∑ j, a i j • iteratedDeriv n (stageSlope t u f j) 0 := by
  have hh : augmentedStage t u f i =
      fun h => (t,u) + h • ∑ j, a i j • stageSlope t u f j h :=
    funext (augmented_recurrence t u f i)
  rw [hh]
  exact affine_sum_jet (t,u) (a i) (stageSlope t u f) (stageSlope_smooth t u f hf) n hn

theorem true_stage_deriv_one (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    deriv (augmentedStage t u f i) 0 = c i • augmentedField f (t,u) := by
  have hh := true_stage_derivative_recursion t u f hf i 0 (by decide)
  simpa [iteratedDeriv_one, stageSlope, stage_zero_aug, ← Finset.sum_smul,
    ← abscissa_is_row_sum] using hh

theorem true_slope_deriv_one (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    deriv (stageSlope t u f i) 0 = c i •
      fderiv ℝ (augmentedField f) (t,u) (augmentedField f (t,u)) := by
  have hF : ContDiffAt ℝ 5 (augmentedField f) (augmentedStage t u f i 0) := by
    rw [stage_zero_aug]
    exact augmentedField_smooth t u f hf
  have hY := augmentedStage_smooth t u f hf i
  have dF := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have dY := (hY.differentiableAt (by norm_num)).hasDerivAt
  unfold stageSlope
  rw [(dF.comp_hasDerivAt 0 dY).deriv, stage_zero_aug, true_stage_deriv_one t u f hf i, map_smul]

theorem true_stage_deriv_two (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    iteratedDeriv 2 (augmentedStage t u f i) 0 = (2 * ∑ j, a i j * c j) •
      fderiv ℝ (augmentedField f) (t,u) (augmentedField f (t,u)) := by
  have hh := true_stage_derivative_recursion t u f hf i 1 (by decide)
  norm_num [iteratedDeriv_one, true_slope_deriv_one t u f hf, smul_smul, ← Finset.sum_smul,
    ← Finset.mul_sum] at hh ⊢
  exact hh

#print axioms true_stage_derivative_recursion
#print axioms true_stage_deriv_two
theorem true_slope_deriv_two (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    let F := augmentedField f
    let x := (t,u)
    let p := F x
    let A := fderiv ℝ F x
    let B := iteratedFDeriv ℝ 2 F x
    iteratedDeriv 2 (stageSlope t u f i) 0 =
      c i ^ 2 • B (fun _ => p) +
      (2 * ∑ j, a i j * c j) • A (A p) := by
  dsimp only
  have hF : ContDiffAt ℝ 2 (augmentedField f) (augmentedStage t u f i 0) := by
    rw [stage_zero_aug]
    exact (augmentedField_smooth t u f hf).of_le (by norm_num)
  have hY : ContDiffAt ℝ 2 (augmentedStage t u f i) 0 :=
    (augmentedStage_smooth t u f hf i).of_le (by norm_num)
  unfold stageSlope
  rw [iteratedDeriv_vcomp_two hF hY, stage_zero_aug,
    true_stage_deriv_one t u f hf i, true_stage_deriv_two t u f hf i, map_smul]
  congr 1
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

theorem true_stage_deriv_three (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    let F := augmentedField f
    let x := (t,u)
    let p := F x
    let A := fderiv ℝ F x
    let B := iteratedFDeriv ℝ 2 F x
    iteratedDeriv 3 (augmentedStage t u f i) 0 =
      (3 * ∑ j, a i j * c j ^ 2) • B (fun _ => p) +
      (6 * ∑ j, a i j * (∑ k, a j k * c k)) • A (A p) := by
  dsimp only
  have hh := true_stage_derivative_recursion t u f hf i 2 (by decide)
  norm_num at hh
  rw [hh]
  simp_rw [true_slope_deriv_two t u f hf, smul_add, smul_smul, Finset.sum_add_distrib,
    ← Finset.sum_smul]
  simp_rw [smul_add, smul_smul]
  have hscale :
      3 * (∑ j, a i j * (2 * ∑ k, a j k * c k)) =
        6 * ∑ j, a i j * (∑ k, a j k * c k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hscale]

#print axioms true_stage_deriv_three

theorem pair_multilinear_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) X) (r s : ℝ) (x y : X) :
    B ![r • x,s • y] = (r*s) • B ![x,y] := by
  have h : (![r • x,s • y] : Fin 2 → X) = fun i => (![r,s] : Fin 2 → ℝ) i • (![x,y] : Fin 2 → X) i := by
    funext i
    fin_cases i <;> rfl
  rw [h, B.map_smul_univ]
  simp [Fin.prod_univ_two]

theorem true_slope_deriv_three (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (i : I) :
    let F := augmentedField f
    let x := (t,u)
    let p := F x
    let A := fderiv ℝ F x
    let B := iteratedFDeriv ℝ 2 F x
    let C := iteratedFDeriv ℝ 3 F x
    let d := ∑ j, a i j * c j
    let e := ∑ j, a i j * c j ^ 2
    let g := ∑ j, a i j * (∑ k, a j k * c k)
    iteratedDeriv 3 (stageSlope t u f i) 0 =
      c i ^ 3 • C (fun _ => p) +
      (2 * c i * d) • B ![A p,p] +
      (4 * c i * d) • B ![p,A p] +
      (3 * e) • A (B (fun _ => p)) +
      (6 * g) • A (A (A p)) := by
  dsimp only
  have hF : ContDiffAt ℝ 3 (augmentedField f) (augmentedStage t u f i 0) := by
    rw [stage_zero_aug]
    exact (augmentedField_smooth t u f hf).of_le (by norm_num)
  have hY : ContDiffAt ℝ 3 (augmentedStage t u f i) 0 :=
    (augmentedStage_smooth t u f hf i).of_le (by norm_num)
  unfold stageSlope
  rw [iteratedDeriv_vcomp_three hF hY, stage_zero_aug,
    true_stage_deriv_one t u f hf i, true_stage_deriv_two t u f hf i,
    true_stage_deriv_three t u f hf i, pair_multilinear_smul, pair_multilinear_smul,
    ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_add, map_smul]
  module

#print axioms true_slope_deriv_three

end
end RK10

namespace RK10
open scoped BigOperators
noncomputable section

def cInt (i : I) : ℤ := ((i.val % 5 : ℕ) : ℤ)
def dInt (i : I) : ℤ := ∑ j, aInt i j * cInt j
def eInt (i : I) : ℤ := ∑ j, aInt i j * cInt j ^ 2
def gInt (i : I) : ℤ := ∑ j, aInt i j * dInt j
def dStage (i : I) : ℝ := ∑ j, a i j * c j
def eStage (i : I) : ℝ := ∑ j, a i j * c j ^ 2
def gStage (i : I) : ℝ := ∑ j, a i j * dStage j

theorem cScale (i : I) : c i = (cInt i : ℝ)/4 := by simp only [c,cInt,Int.cast_natCast]
theorem dScale (i : I) : dStage i = (dInt i : ℝ)/1200 := by
  simp_rw [dStage, dInt, a, cScale, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div,
    ← Int.cast_sum]
  norm_num
theorem eScale (i : I) : eStage i = (eInt i : ℝ)/4800 := by
  simp_rw [eStage,eInt,a,cScale,div_pow,div_mul_div_comm, ← Int.cast_pow, ← Int.cast_mul,
    ← Finset.sum_div, ← Int.cast_sum]
  norm_num
theorem gScale (i : I) : gStage i = (gInt i : ℝ)/360000 := by
  simp_rw [gStage,gInt,a,dScale,div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div,
    ← Int.cast_sum]
  norm_num

theorem order_b : (∑ i, b i) = 1 := by
  have hi : ∑ i, w i = 24 := by decide
  simp [b, ← Finset.sum_div, ← Int.cast_sum, hi]
theorem order_c : (∑ i, b i * (c i)) = 1/2 := by
  have hi : (∑ i, w i * (cInt i)) = 48 := by decide
  simp_rw [b, cScale, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num
theorem order_c2 : (∑ i, b i * (c i ^ 2)) = 1/3 := by
  have hi : (∑ i, w i * (cInt i ^ 2)) = 128 := by decide
  simp_rw [b, cScale, div_pow, div_mul_div_comm, ← Int.cast_pow, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num
theorem order_c3 : (∑ i, b i * (c i ^ 3)) = 1/4 := by
  have hi : (∑ i, w i * (cInt i ^ 3)) = 384 := by decide
  simp_rw [b, cScale, div_pow, div_mul_div_comm, ← Int.cast_pow, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num
theorem order_d : (∑ i, b i * (dStage i)) = 1/6 := by
  have hi : (∑ i, w i * (dInt i)) = 4800 := by decide
  simp_rw [b, dScale, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num
theorem order_cd : (∑ i, b i * (c i * dStage i)) = 1/8 := by
  have hi : (∑ i, w i * (cInt i * dInt i)) = 14400 := by decide
  simp_rw [b, cScale, dScale, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num
theorem order_e : (∑ i, b i * (eStage i)) = 1/12 := by
  have hi : (∑ i, w i * (eInt i)) = 9600 := by decide
  simp_rw [b, eScale, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num
theorem order_g : (∑ i, b i * (gStage i)) = 1/24 := by
  have hi : (∑ i, w i * (gInt i)) = 360000 := by decide
  simp_rw [b, gScale, div_mul_div_comm, ← Int.cast_mul, ← Finset.sum_div, ← Int.cast_sum, hi]
  norm_num

#print axioms order_g
end
end RK10

namespace RK10
open scoped BigOperators
open RK10Order
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def augmentedStep (t : ℝ) (u : E) (f : ℝ → E → E) (h : ℝ) : ℝ × E :=
  (t+h, step t h u f)

theorem actual_update_recurrence (t : ℝ) (u : E) (f : ℝ → E → E) :
    augmentedStep t u f = fun h => (t,u) + h • ∑ i, b i • stageSlope t u f i h := by
  funext h
  apply Prod.ext
  · change t+h = t+h*(∑ i, b i*(1:ℝ))
    simp [order_b]
  · rfl

theorem actual_update_jet_recurrence (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) (n : ℕ) (hn : n < 4) :
    iteratedDeriv (n+1) (augmentedStep t u f) 0 =
      (n+1 : ℝ) • ∑ j, b j • iteratedDeriv n (stageSlope t u f j) 0 := by
  rw [actual_update_recurrence]
  exact affine_sum_jet (t,u) b (stageSlope t u f) (stageSlope_smooth t u f hf) n hn

theorem factorStageWeight (a : I → ℝ) (r : ℝ) :
    (∑ i, b i * (r * a i)) = r * ∑ i, b i * a i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_update_jets (t : ℝ) (u : E) (f : ℝ → E → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u)) :
    let F := augmentedField f
    let X := (t,u)
    let p := F X
    let A := fderiv ℝ F X
    let B := iteratedFDeriv ℝ 2 F X
    let C := iteratedFDeriv ℝ 3 F X
    let v := A p
    let w := A v
    let q := B ![p,p]
    deriv (augmentedStep t u f) 0 = p ∧
    iteratedDeriv 2 (augmentedStep t u f) 0 = v ∧
    iteratedDeriv 3 (augmentedStep t u f) 0 = q+w ∧
    iteratedDeriv 4 (augmentedStep t u f) 0 = C (fun _ => p) + B ![v,p] +
      2 • B ![p,v] + A (q+w) := by
  dsimp only
  have hpair (v : ℝ × E) : (![v,v] : Fin 2 → ℝ × E) = fun _ => v := by
    funext i
    fin_cases i <;> rfl
  rw [hpair]
  refine ⟨?_,?_,?_,?_⟩
  · have hh := actual_update_jet_recurrence t u f hf 0 (by decide)
    simpa [iteratedDeriv_one, stageSlope, stage_zero_aug, ← Finset.sum_smul, order_b] using hh
  · have hh := actual_update_jet_recurrence t u f hf 1 (by decide)
    norm_num at hh
    rw [hh]
    simp_rw [true_slope_deriv_one t u f hf, smul_smul, ← Finset.sum_smul, order_c]
    module
  · have hh := actual_update_jet_recurrence t u f hf 2 (by decide)
    norm_num at hh
    rw [hh]
    simp_rw [true_slope_deriv_two t u f hf, smul_add, smul_smul, Finset.sum_add_distrib,
      ← Finset.sum_smul]
    change 3 • ((∑ i, b i*c i^2) • _ + (∑ i, b i * (2*dStage i)) • _) = _
    rw [order_c2, factorStageWeight, order_d]
    module
  · have hh := actual_update_jet_recurrence t u f hf 3 (by decide)
    norm_num at hh
    rw [hh]
    simp_rw [true_slope_deriv_three t u f hf, smul_add, smul_smul, Finset.sum_add_distrib,
      ← Finset.sum_smul]
    simp only [map_add]
    have hcd (r : ℝ) : (∑ i, b i * (r*c i*dStage i)) = r/8 := by
      simp_rw [mul_assoc r]
      rw [factorStageWeight, order_cd]
      ring
    change 4 • (((( (∑ i, b i*c i^3) • _ +
      (∑ i, b i*(2*c i*dStage i)) • _) +
      (∑ i, b i*(4*c i*dStage i)) • _) +
      (∑ i, b i*(3*eStage i)) • _) +
      (∑ i, b i*(6*gStage i)) • _) = _
    rw [order_c3,hcd,hcd,factorStageWeight,order_e,factorStageWeight,order_g]
    module

#print axioms actual_update_jets
end
end RK10

namespace RK10Order
open Filter Set
open scoped Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem local_fifth_of_zero_jets (D : ℝ → X)
    (hD : ContDiffAt ℝ 5 D 0) (hz : ∀ k ≤ 4, iteratedDeriv k D 0 = 0) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ → ‖D h‖ ≤ C*h^5 := by
  obtain ⟨s, hs, hDs⟩ := hD.contDiffOn (m := 5) le_rfl (by simp)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsub : Set.Icc 0 δ ⊆ s := by
    intro x hx
    apply hεs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (by dsimp [δ]; linarith)
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := 4) hδ.le (hDs.mono hsub)
  refine ⟨max C 0,δ,le_max_right _ _,hδ,?_⟩
  intro h hh hhδ
  have he : taylorWithinEval D 4 (Icc 0 δ) 0 h = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have h4 : k ≤ 4 := by have := Finset.mem_range.mp hk; omega
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
      (hD.of_le (by exact_mod_cast (show k ≤ 5 by omega))) ⟨le_rfl,hδ.le⟩, hz k h4, smul_zero]
  have hbound := hC h ⟨hh,hhδ⟩
  rw [he,sub_zero,sub_zero] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh _))

end RK10Order

namespace RK10
open Filter RK10Order
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem local_order_four (t : ℝ) (u : E) (f : ℝ → E → E) (y : ℝ → E)
    (hf : ContDiffAt ℝ 5 (Function.uncurry f) (t,u))
    (hy : ContDiffAt ℝ 5 y t) (hy0 : y t = u)
    (hode : ∀ᶠ s in 𝓝 t, HasDerivAt y (f s (y s)) s) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ →
      ‖step t h u f - y (t+h)‖ ≤ C*h^5 := by
  let U : ℝ → ℝ × E := fun h => (t+h, y (t+h))
  let S := augmentedStep t u f
  let F := augmentedField f
  have hU0 : U 0 = (t,u) := by simp [U,hy0]
  have hS0 : S 0 = (t,u) := by simp [S,augmentedStep,step]
  have hshift : ContDiffAt ℝ 5 (fun h : ℝ => t+h) 0 := by fun_prop
  have hU : ContDiffAt ℝ 5 U 0 := hshift.prodMk
    (ContDiffAt.comp 0 (by simpa using hy) hshift)
  have hS : ContDiffAt ℝ 5 S 0 := by
    dsimp only [S]
    rw [actual_update_recurrence]
    exact (contDiffAt_const : ContDiffAt ℝ 5 (fun _ : ℝ => (t,u)) 0).add
      (contDiffAt_id.smul (ContDiffAt.sum fun i _ =>
        (contDiffAt_const : ContDiffAt ℝ 5 (fun _ : ℝ => b i) 0).smul
          (stageSlope_smooth t u f hf i)))
  have hUde : deriv U =ᶠ[𝓝 0] F ∘ U := by
    have hh : Tendsto (fun h : ℝ => t+h) (𝓝 0) (𝓝 t) := by
      simpa using hshift.continuousAt.tendsto
    filter_upwards [hh.eventually hode] with h hh
    have h1 : HasDerivAt (fun a : ℝ => t+a) 1 h := (hasDerivAt_id h).const_add t
    have h2 := hh.scomp h h1
    exact (HasDerivAt.prodMk h1 h2).deriv.trans (by simp [F,U,augmentedField,Function.comp_def])
  have hF3 : ContDiffAt ℝ 3 F (U 0) := by
    rw [hU0]
    exact (augmentedField_smooth t u f hf).of_le (by norm_num)
  have uj := solution_jets F U hF3 (hU.of_le (by norm_num)) hUde
  simp only [hU0] at uj
  have sj := actual_update_jets t u f hf
  have H (k : ℕ) (hk : k≤4) : iteratedDeriv k S 0 = iteratedDeriv k U 0 := by
    interval_cases k
    · simpa using hS0.trans hU0.symm
    · simpa [iteratedDeriv_one] using sj.1.trans uj.1.symm
    · exact sj.2.1.trans uj.2.1.symm
    · exact sj.2.2.1.trans uj.2.2.1.symm
    · exact sj.2.2.2.trans uj.2.2.2.symm
  have hzero (k : ℕ) (hk : k ≤ 4) : iteratedDeriv k (S-U) 0 = 0 := by
    have hc : (k : WithTop ℕ∞) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
    rw [iteratedDeriv_sub (hS.of_le hc) (hU.of_le hc), H k hk, sub_self]
  obtain ⟨C,δ,hC,hδ,hbound⟩ := local_fifth_of_zero_jets (S-U) (hS.sub hU) hzero
  refine ⟨C,δ,hC,hδ,?_⟩
  intro h hnon hle
  exact (norm_snd_le ((S-U) h)).trans (hbound h hnon hle)

#print axioms local_order_four
end
end RK10

