import FrohlichActualMixedSpinOccupation

noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Jensen's squared norm inequality for an actual normalized nonnegative
weight, proved by integrating the squared deviation. -/
theorem actual_weighted_mean_sq {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (g:X→ℝ)(v:X→E)(hg:Integrable g μ)(hpos:∀ x,0≤g x)
    (hn:∫ x,g x ∂μ=1)
    (hv:Integrable (fun x=>g x • v x) μ)
    (hv2:Integrable (fun x=>g x*‖v x‖^2) μ):
    ‖∫ x,g x • v x ∂μ‖^2≤∫ x,g x*‖v x‖^2 ∂μ:=by
  let m:E:=∫ x,g x • v x ∂μ
  have hI:Integrable (fun x=>g x*inner ℝ (v x) m) μ:=by
    have H:Integrable (fun x=>(innerSL ℝ m) (g x • v x)) μ:=(innerSL ℝ m).integrable_comp hv
    apply H.congr
    apply Eventually.of_forall
    intro x
    change inner ℝ m (g x • v x)=_
    rw [real_inner_smul_right,real_inner_comm]
  have hE:(∫ x,g x*inner ℝ (v x) m ∂μ)=‖m‖^2:=by
    have he(x:X):g x*inner ℝ (v x) m=inner ℝ m (g x • v x):=by
      rw [real_inner_smul_right,real_inner_comm]
    simp_rw [he]
    rw [←real_inner_integral_right m _ hv]
    change inner ℝ m m=_
    exact real_inner_self_eq_norm_sq m
  have hR:Integrable (fun x=>g x*‖m‖^2) μ:=hg.mul_const _
  have H:0≤∫ x,g x*‖v x-m‖^2 ∂μ:=integral_nonneg (fun x=>mul_nonneg (hpos x) (sq_nonneg _))
  have he(x:X):g x*‖v x-m‖^2=(g x*‖v x‖^2-2*(g x*inner ℝ (v x) m))+g x*‖m‖^2:=by
    rw [norm_sub_sq_real]
    ring
  simp_rw [he] at H
  change 0≤∫ x,((fun x=>g x*‖v x‖^2)-(fun x=>2*(g x*inner ℝ (v x) m))) x+g x*‖m‖^2 ∂μ at H
  rw [integral_add (hv2.sub (hI.const_mul 2)) hR] at H
  change 0≤(∫ x,g x*‖v x‖^2-2*(g x*inner ℝ (v x) m) ∂μ)+(∫ x,g x*‖m‖^2 ∂μ) at H
  rw [integral_sub hv2 (hI.const_mul 2),integral_const_mul,hE,integral_mul_const,hn,one_mul] at H
  change ‖m‖^2≤_
  linarith

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_weighted_mean_sq
