import ScottDerivedCutoffGraph

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem smooth_tag_deriv_memLp (U:Space→V)(hU:ContDiff ℝ 2 U)
    (hS:HasCompactSupport U)(i:Fin 3):MemLp (realDirDeriv U (tagBasis i)) 2 volume :=
  (smooth_realDirDeriv_contDiff U hU (tagBasis i)).continuous.memLp_of_hasCompactSupport
    (smooth_realDirDeriv_support U hS (tagBasis i))

theorem smooth_tag_dir_energy_le (U:Space→V)(hU:ContDiff ℝ 2 U)
    (hS:HasCompactSupport U)(i:Fin 3):
    (∫ x:Space,‖realDirDeriv U (tagBasis i) x‖^2)≤∫ x:Space,⟪U x,realNegLap U x⟫_ℝ :=by
  have hD (i:Fin 3):MemLp (realDirDeriv U (tagBasis i)) 2 volume:=smooth_tag_deriv_memLp U hU hS i
  have hh:=smooth_pairing_three_directions U (fun _=>(1:ℝ)) hU hS contDiff_const
  have hd:∀ i:Fin 3, realDirDeriv (fun _:Space=>(1:ℝ)) (tagBasis i) = (fun _=>0):=by
    intro i;funext x;simp [realDirDeriv]
  simp [tagLaplacian,hd,realDirDeriv] at hh
  rw [hh]
  unfold realGradientSq
  rw [integral_finset_sum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (hD i).1).mp (hD i))]
  exact Finset.single_le_sum (f:=fun i:Fin 3=>∫ x:Space,‖realDirDeriv U (tagBasis i) x‖^2)
    (fun i _=>integral_nonneg (fun _=>sq_nonneg _)) (Finset.mem_univ i)

theorem realDirDeriv_sub_rule (F G:Space→V)(hF:ContDiff ℝ 1 F)(hG:ContDiff ℝ 1 G)(e x:Space):
    realDirDeriv (fun y=>F y-G y) e x = realDirDeriv F e x-realDirDeriv G e x :=by
  have hA:HasFDerivAt F (fderiv ℝ F x) x:=((hF.differentiable (by norm_num)) x).hasFDerivAt
  have hB:HasFDerivAt G (fderiv ℝ G x) x:=((hG.differentiable (by norm_num)) x).hasFDerivAt
  unfold realDirDeriv
  change (fderiv ℝ (F-G) x) e=_
  rw [(hA.sub hB).fderiv]
  rfl

theorem realNegLap_sub_rule (F G:Space→V)(hF:ContDiff ℝ 2 F)(hG:ContDiff ℝ 2 G):
    realNegLap (fun y=>F y-G y)=(fun x=>realNegLap F x-realNegLap G x) :=by
  funext x
  unfold realNegLap
  have h (i:Fin 3):realDirDeriv (fun y=>F y-G y) (tagBasis i)=
      (fun x=>realDirDeriv F (tagBasis i) x-realDirDeriv G (tagBasis i) x):=
    funext (realDirDeriv_sub_rule F G (hF.of_le (by norm_num)) (hG.of_le (by norm_num)) (tagBasis i))
  simp_rw [h,realDirDeriv_sub_rule _ _ (smooth_realDirDeriv_contDiff F hF _) (smooth_realDirDeriv_contDiff G hG _),
    Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 1000000 in
/-- Strong negative-Laplacian graph convergence forces strong L²
convergence of all three actual first derivative rows. -/
theorem actual_tag_gradient_exists (U T:Space→V)(seq:ℕ→Space→V)
    (h:TagGraphApprox U T seq):∃ P:Fin 3→Space→V,TagGradientApprox P seq :=by
  have hD (i:Fin 3)(n:ℕ):MemLp (realDirDeriv (seq n) (tagBasis i)) 2 volume:=
    smooth_tag_deriv_memLp _ (h.smooth n).1 (h.smooth n).2 i
  let Q:=fun i n=>(hD i n).toLp (realDirDeriv (seq n) (tagBasis i))
  let A:=fun n=>(h.mem n).toLp (seq n)
  let B:=fun n=>(h.memT n).toLp (realNegLap (seq n))
  have hA:CauchySeq A:=(actual_real_l2_convergence U seq h.hU h.mem h.err).cauchySeq
  have hB:CauchySeq B:=(actual_real_l2_convergence T _ h.hT h.memT h.errT).cauchySeq
  have hBound (i:Fin 3)(m n:ℕ):‖Q i m-Q i n‖^2≤‖A m-A n‖*‖B m-B n‖:=by
    let F:=fun x=>seq m x-seq n x
    have hF:ContDiff ℝ 2 F:=(h.smooth m).1.sub (h.smooth n).1
    have hS:HasCompactSupport F:=(h.smooth m).2.sub (h.smooth n).2
    have hMF:MemLp F 2 volume:=(h.mem m).sub (h.mem n)
    have hML:MemLp (realNegLap F) 2 volume:=by
      rw [realNegLap_sub_rule _ _ (h.smooth m).1 (h.smooth n).1]
      exact (h.memT m).sub (h.memT n)
    have hEq:realDirDeriv F (tagBasis i)=(fun x=>realDirDeriv (seq m) (tagBasis i) x-
        realDirDeriv (seq n) (tagBasis i) x):=funext (realDirDeriv_sub_rule _ _ ((h.smooth m).1.of_le (by norm_num))
        ((h.smooth n).1.of_le (by norm_num)) _)
    have hLE:=smooth_tag_dir_energy_le F hF hS i
    have hPair:=actual_tag_l2_pair_bound F (realNegLap F) hMF hML
    rw [←real_l2_norm_sq_physical F hMF,←real_l2_norm_sq_physical (realNegLap F) hML,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hPair
    have hFA:hMF.toLp F=A m-A n:=MemLp.toLp_sub _ _
    have hFB:hML.toLp (realNegLap F)=B m-B n:=by
      rw [show B m-B n=((h.memT m).sub (h.memT n)).toLp (realNegLap (seq m)-realNegLap (seq n)) by rw [MemLp.toLp_sub]]
      exact hML.toLp_congr _ (ae_of_all _ (congrFun (realNegLap_sub_rule _ _ (h.smooth m).1 (h.smooth n).1)))
    rw [hFA,hFB] at hPair
    change ‖Q i m-Q i n‖^2≤_
    rw [show Q i m-Q i n=((hD i m).sub (hD i n)).toLp _ by rw [MemLp.toLp_sub],real_l2_norm_sq_physical]
    change (∫ x:Space,‖realDirDeriv (seq m) (tagBasis i) x-realDirDeriv (seq n) (tagBasis i) x‖^2)≤_
    simpa only [hEq] using hLE.trans hPair
  have hQ (i:Fin 3):CauchySeq (Q i):=by
    rw [Metric.cauchySeq_iff] at hA hB ⊢
    intro ε hε
    obtain ⟨N,hN⟩:=hA ε hε
    obtain ⟨M,hM⟩:=hB ε hε
    refine ⟨max N M,?_⟩
    intro m hm n hn
    have ha:=hN m ((le_max_left N M).trans hm) n ((le_max_left N M).trans hn)
    have hb:=hM m ((le_max_right N M).trans hm) n ((le_max_right N M).trans hn)
    rw [dist_eq_norm] at ha hb ⊢
    have hP:‖A m-A n‖*‖B m-B n‖<ε^2:=by
      calc
        _≤ε*‖B m-B n‖:=mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
        _<ε*ε:=mul_lt_mul_of_pos_left hb hε
        _=_:=by ring
    nlinarith [hBound i m n,hP,norm_nonneg (Q i m-Q i n)]
  choose P hP using fun i=>cauchySeq_tendsto_of_complete (hQ i)
  refine ⟨fun i x=>P i x,⟨fun i=>Lp.memLp (P i),hD,?_⟩⟩
  intro i
  have hC:=hP i
  have hRep:(Lp.memLp (P i)).toLp (P i)=P i:=Lp.toLp_coeFn _ _
  rw [←hRep] at hC
  rw [tendsto_iff_norm_sub_tendsto_zero] at hC
  have hh:=hC.pow 2
  have hh2:=hh.congr (fun n=>by rw [←MemLp.toLp_sub,real_l2_norm_sq_physical])
  simpa using hh2

end
end ScottFourier
#print axioms ScottFourier.actual_tag_gradient_exists
