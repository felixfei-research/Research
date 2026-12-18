import FA1FInteriorOnlyAllTimes
import FA1FInfiniteAttemptMark
open scoped Topology
noncomputable section
namespace FA1FFront

lemma continuous_push : Continuous push := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact continuous_const
  | succ i => exact continuous_apply i

lemma continuous_pop : Continuous pop := by
  apply continuous_pi
  intro i
  have H : Continuous (fun x : State => (x 0,x i,x (i+1))) :=
    (continuous_apply 0).prodMk ((continuous_apply i).prodMk (continuous_apply (i+1)))
  have Ht := (continuous_of_discreteTopology : Continuous (fun v : Bool × Bool × Bool =>
    if v.1 then v.2.2 else v.2.1)).comp H
  convert Ht using 1
  funext x
  by_cases E : x 0 <;> simp [Function.comp,pop,E]

def pushAttemptObs (f : FrontContinuumObs) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x=>f (push x), f.continuous.comp continuous_push⟩

def popAttemptObs (fNow fBack : FrontContinuumObs) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x=>if x 0 then fBack (pop x) else fNow x, by
      have hc : IsClopen {x : State | x 0 = true} :=
        (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)
      exact Continuous.if (p:=fun x : State => x 0=true)
        (by simp [hc.frontier_eq]) (fBack.continuous.comp continuous_pop)
        fNow.continuous⟩

def boundaryObs (q : ℝ) (f : ℤ → FrontContinuumObs) (z : ℤ) : FrontContinuumObs :=
  q • pushAttemptObs (f (z+1)) + (1-q) • popAttemptObs (f z) (f (z-1))

lemma boundaryObs_exact (q : ℝ) (f : ℤ → FrontContinuumObs) (z : ℤ) (x : State) :
    boundaryObs q f z x =
      q * f (z+(boundaryAttempt true x).2) (boundaryAttempt true x).1 +
      (1-q) * f (z+(boundaryAttempt false x).2) (boundaryAttempt false x).1 := by
  by_cases h : x 0
  · simp [boundaryObs,boundaryAttempt,pushAttemptObs,popAttemptObs,h,sub_eq_add_neg,smul_eq_mul]
  · simp [boundaryObs,boundaryAttempt,pushAttemptObs,popAttemptObs,h,pop,smul_eq_mul]

lemma boundaryObs_nonneg {q : ℝ} (hq : 0≤q) (hQ : q≤1) (f : ℤ → FrontContinuumObs)
    (hf : ∀ z x, 0≤f z x) (z : ℤ) (x : State) :
    0≤boundaryObs q f z x := by
  rw [boundaryObs_exact]
  exact add_nonneg (mul_nonneg hq (hf _ _)) (mul_nonneg (sub_nonneg.mpr hQ) (hf _ _))

lemma boundaryObs_one (q : ℝ) (z : ℤ) : boundaryObs q (fun _=>1) z=1 := by
  ext x
  rw [boundaryObs_exact]
  simp

lemma boundaryObs_norm_le {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C)
    (f : ℤ → FrontContinuumObs) (hf : ∀ z, ‖f z‖≤C) (z : ℤ) : ‖boundaryObs q f z‖ ≤ C := by
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  rw [boundaryObs_exact,Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg (sub_nonneg.mpr hQ)]
  have H (i : ℤ) (y : State) : |f i y|≤C := by
    have E := (f i).norm_coe_le_norm y
    rw [Real.norm_eq_abs] at E
    exact E.trans (hf i)
  exact (add_le_add (mul_le_mul_of_nonneg_left (H _ _) hq)
    (mul_le_mul_of_nonneg_left (H _ _) (sub_nonneg.mpr hQ))).trans_eq (by ring)

#print axioms boundaryObs_exact
end FA1FFront
