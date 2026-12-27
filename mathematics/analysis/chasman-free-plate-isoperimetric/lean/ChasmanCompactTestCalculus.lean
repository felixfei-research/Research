import ChasmanActualSingleAngularMode
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

abbrev plateSmoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

structure PlateCompactTest (d:ℕ) where
  f:(Fin d→ℝ)→ℝ
  smooth:ContDiff ℝ plateSmoothOrder f
  compact:HasCompactSupport f
  inside:tsupport f⊆actualOriginBall d

lemma plate_smooth_order_one : (1:WithTop ℕ∞)≤plateSmoothOrder:=by simp [plateSmoothOrder]
lemma plate_smooth_order_two : (2:WithTop ℕ∞)≤plateSmoothOrder:=by change ((2:ℕ∞):WithTop ℕ∞)≤((⊤:ℕ∞):WithTop ℕ∞);exact WithTop.coe_le_coe.mpr le_top
lemma plate_smooth_order_succ : plateSmoothOrder+1≤plateSmoothOrder:=by simp [plateSmoothOrder]

lemma plate_partial_smooth {d:ℕ}{f:(Fin d→ℝ)→ℝ}(h:ContDiff ℝ plateSmoothOrder f)(j:Fin d):
    ContDiff ℝ plateSmoothOrder (platePartial f j):=
  (h.fderiv_right plate_smooth_order_succ).clm_apply contDiff_const

lemma plate_partial_tsupport {d:ℕ}(f:(Fin d→ℝ)→ℝ)(j:Fin d):
    tsupport (platePartial f j)⊆tsupport f:=by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply support_fderiv_subset ℝ
  intro hh
  exact hx (by unfold platePartial;rw [hh];rfl)

def PlateCompactTest.partial {d:ℕ}(T:PlateCompactTest d)(j:Fin d):PlateCompactTest d where
  f:=platePartial T.f j
  smooth:=plate_partial_smooth T.smooth j
  compact:=T.compact.fderiv_apply ℝ _
  inside:=(plate_partial_tsupport T.f j).trans T.inside

lemma plate_partial_add {d:ℕ}{f g:(Fin d→ℝ)→ℝ}
    (hf:Differentiable ℝ f)(hg:Differentiable ℝ g)(j:Fin d)(x:Fin d→ℝ):
    platePartial (fun y=>f y+g y) j x=platePartial f j x+platePartial g j x:=by
  exact (plate_partial_line_derivative (hf.add hg) x j).unique
    ((plate_partial_line_derivative hf x j).add (plate_partial_line_derivative hg x j))

lemma plate_partial_const {d:ℕ}(c:ℝ)(j:Fin d)(x:Fin d→ℝ):platePartial (fun _:Fin d→ℝ=>c) j x=0:=by
  unfold platePartial
  change (fderiv ℝ (Function.const (Fin d→ℝ) c) x) _=0
  rw [fderiv_const];rfl

lemma plate_partial_sum {d:ℕ}{ι:Type*}(s:Finset ι)(f:ι→(Fin d→ℝ)→ℝ)
    (h:∀i∈s,Differentiable ℝ (f i))(j:Fin d)(x:Fin d→ℝ):
    platePartial (fun y=>∑i∈s,f i y) j x=∑i∈s,platePartial (f i) j x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact plate_partial_const 0 j x
  | insert a s ha IH=>
    simp only [Finset.sum_insert ha]
    rw [plate_partial_add (h a (Finset.mem_insert_self _ _)) (Differentiable.fun_sum (fun i hi=>h i (Finset.mem_insert_of_mem hi)))]
    rw [IH (fun i hi=>h i (Finset.mem_insert_of_mem hi))]

/-- Classical coordinate partials commute on actual smooth functions,
using the pinned real second derivative symmetry theorem. -/
theorem plate_partial_commute {d:ℕ}{f:(Fin d→ℝ)→ℝ}(hf:ContDiff ℝ plateSmoothOrder f)(j k:Fin d):
    platePartial (platePartial f j) k=platePartial (platePartial f k) j:=by
  funext x
  have hfd:DifferentiableAt ℝ (fderiv ℝ f) x:=
    ((hf.fderiv_right plate_smooth_order_succ).differentiable plate_smooth_order_one) x
  have hSym: IsSymmSndFDerivAt ℝ f x:=
    hf.contDiffAt.isSymmSndFDerivAt (by simpa using plate_smooth_order_two)
  unfold platePartial
  rw [fderiv_clm_apply hfd (differentiableAt_const _),fderiv_clm_apply hfd (differentiableAt_const _)]
  have E (v:Fin d→ℝ):fderiv ℝ (fun _:Fin d→ℝ=>v) x=0:=by
    change fderiv ℝ (Function.const (Fin d→ℝ) v) x=0
    rw [fderiv_const];rfl
  rw [E,E]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact hSym.eq _ _

def plateLaplace {d:ℕ}(f:(Fin d→ℝ)→ℝ)(x:Fin d→ℝ):ℝ:=
  ∑j,platePartial (platePartial f j) j x

lemma plate_laplace_smooth {d:ℕ}{f:(Fin d→ℝ)→ℝ}(hf:ContDiff ℝ plateSmoothOrder f):
    ContDiff ℝ plateSmoothOrder (plateLaplace f):=by
  unfold plateLaplace
  exact ContDiff.sum (fun j _=>plate_partial_smooth (plate_partial_smooth hf j) j)

lemma plate_laplace_tsupport {d:ℕ}(f:(Fin d→ℝ)→ℝ):tsupport (plateLaplace f)⊆tsupport f:=by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hh
  apply hx
  unfold plateLaplace
  apply Finset.sum_eq_zero
  intro j hj
  by_contra h
  exact hh ((plate_partial_tsupport (platePartial f j) j).trans (plate_partial_tsupport f j)
    (subset_tsupport _ h))

def PlateCompactTest.laplace {d:ℕ}(T:PlateCompactTest d):PlateCompactTest d where
  f:=plateLaplace T.f
  smooth:=plate_laplace_smooth T.smooth
  compact:=HasCompactSupport.of_support_subset_isCompact T.compact ((subset_tsupport (plateLaplace T.f)).trans (plate_laplace_tsupport T.f))
  inside:=(plate_laplace_tsupport T.f).trans T.inside

lemma plate_laplace_double_expand {d:ℕ}{f:(Fin d→ℝ)→ℝ}(h:ContDiff ℝ plateSmoothOrder f)(x:Fin d→ℝ):
    plateLaplace (plateLaplace f) x=∑j,∑k,platePartial (platePartial (platePartial (platePartial f k) k) j) j x:=by
  unfold plateLaplace
  have E(j:Fin d):platePartial (fun y=>∑k,platePartial (platePartial f k) k y) j=
    (fun y=>∑k,platePartial (platePartial (platePartial f k) k) j y):=by
    funext y
    exact plate_partial_sum Finset.univ _ (fun k _=>((plate_partial_smooth (plate_partial_smooth h k) k).differentiable plate_smooth_order_one)) j y
  simp_rw [E]
  apply Finset.sum_congr rfl
  intro j hj
  exact plate_partial_sum Finset.univ _ (fun k _=>((plate_partial_smooth (plate_partial_smooth (plate_partial_smooth h k) k) j).differentiable plate_smooth_order_one)) j x

#print axioms plate_partial_commute
#print axioms plate_laplace_double_expand
end
end ChasmanFreePlate
