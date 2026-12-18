import FA1FLineSemigroup
import FA1FLineFrontOneGenerator
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront (End)

def reflectLayout (x : Layout) : Layout := fun j=>x (-j)

lemma reflectLayout_continuous : Continuous reflectLayout := by
  apply continuous_pi
  intro j
  exact continuous_apply (-j)

def reflectPullback : End LayoutObs := layoutPullback reflectLayout reflectLayout_continuous

@[simp] lemma reflectPullback_apply (f : LayoutObs) (x : Layout) :
    reflectPullback f x=f (reflectLayout x) := rfl

lemma refresh_reflect (i : ℤ) (b : Bool) (x : Layout) :
    reflectLayout (refresh (i,b) x)=refresh (-i,b) (reflectLayout x) := by
  funext j
  have H : -j=i ↔ j= -i := by omega
  have H1 : -(-i-1)=i+1 := by omega
  have H2 : -(-i+1)=i-1 := by omega
  simp only [reflectLayout,refresh,H,H1,H2]
  rw [Bool.or_comm]

lemma lineBox_neg (N : ℕ) (i : ℤ) : i∈lineBox N ↔ -i∈lineBox N := by
  simp only [lineBox,Finset.mem_Icc]
  omega

lemma reflect_lineGen_commute (N : ℕ) (q : ℝ) :
    Commute reflectPullback (physicalSiteGenerator (lineBox N) q) := by
  change reflectPullback * physicalSiteGenerator (lineBox N) q =
    physicalSiteGenerator (lineBox N) q * reflectPullback
  ext f x
  simp only [ContinuousLinearMap.mul_apply,reflectPullback_apply,physicalSiteGenerator_apply,refresh_reflect]
  symm
  refine Finset.sum_bij' (fun i _=>-i) (fun i _=>-i)
    (fun i hi=>(lineBox_neg N i).mp hi) (fun i hi=>(lineBox_neg N i).mp hi) ?_ ?_ ?_
  · intro i hi; simp
  · intro i hi; simp
  · intro i hi; rfl

lemma reflect_lineBox_commute (N : ℕ) (q t : ℝ) : Commute reflectPullback (lineBoxOperator N q t) :=
  ((reflect_lineGen_commute N q).smul_right t).exp_right ℝ

theorem actual_line_reflection {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : LayoutObs) (x : Layout) : lineLimit q t f (reflectLayout x)=lineLimit q t (reflectPullback f) x := by
  have E (N : ℕ) : lineBoxOperator N q t f (reflectLayout x) =
      lineBoxOperator N q t (reflectPullback f) x := by
    have H := reflect_lineBox_commute N q t
    change reflectPullback*lineBoxOperator N q t = lineBoxOperator N q t*reflectPullback at H
    exact congrArg (fun v : End LayoutObs => v f x) H
  apply tendsto_nhds_unique
    (((BoundedContinuousFunction.continuous_eval_const (x:=reflectLayout x)).tendsto _).comp
       (lineLimit_tendsto hq hQ ht f))
  exact (((BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto _).comp
       (lineLimit_tendsto hq hQ ht (reflectPullback f))).congr (fun N=>(E N).symm)

lemma reflectLayout_involution (x : Layout) : reflectLayout (reflectLayout x)=x := by
  funext j
  simp [reflectLayout]

#print axioms actual_line_reflection
end FA1FLine
