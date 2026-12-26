import ScottInnerForceEstimate

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem realDirDeriv_add_rule (F G:Space→V)(hF:ContDiff ℝ 1 F)(hG:ContDiff ℝ 1 G)(e x:Space):
    realDirDeriv (fun y=>F y+G y) e x = realDirDeriv F e x+realDirDeriv G e x :=by
  have hA:HasFDerivAt F (fderiv ℝ F x) x:=((hF.differentiable (by norm_num)) x).hasFDerivAt
  have hB:HasFDerivAt G (fderiv ℝ G x) x:=((hG.differentiable (by norm_num)) x).hasFDerivAt
  unfold realDirDeriv
  change (fderiv ℝ (F+G) x) e=_
  rw [(hA.add hB).fderiv]
  rfl

theorem realDirDeriv_smul_second (U:Space→V)(b:Space→ℝ)
    (hU:ContDiff ℝ 2 U)(hb:ContDiff ℝ 2 b)(e x:Space):
    realDirDeriv (realDirDeriv (fun y=>b y • U y) e) e x =
      realDirDeriv (realDirDeriv b e) e x • U x+
      (2*realDirDeriv b e x) • realDirDeriv U e x+
      b x • realDirDeriv (realDirDeriv U e) e x :=by
  have hU1:ContDiff ℝ 1 U:=hU.of_le (by norm_num)
  have hb1:ContDiff ℝ 1 b:=hb.of_le (by norm_num)
  have hDb:=smooth_realDirDeriv_contDiff b hb e
  have hDU:=smooth_realDirDeriv_contDiff U hU e
  have he:realDirDeriv (fun y=>b y • U y) e =
      (fun y=>realDirDeriv b e y • U y+b y • realDirDeriv U e y):=
    funext (realDirDeriv_smul_rule b U hb1 hU1 e)
  rw [he,realDirDeriv_add_rule _ _ (hDb.smul hU1) (hb1.smul hDU) e x,
    realDirDeriv_smul_rule _ U hDb hU1 e x,realDirDeriv_smul_rule b _ hb1 hDU e x]
  module

theorem actual_smooth_cutoff_negLap (U:Space→V)(b:Space→ℝ)
    (hU:ContDiff ℝ 2 U)(hb:ContDiff ℝ 2 b)(x:Space):
    realNegLap (fun y=>b y • U y) x =
      b x • realNegLap U x-(2:ℝ) • tagGradientCross b (fun i=>realDirDeriv U (tagBasis i)) x-
      tagLaplacian b x • U x :=by
  unfold realNegLap tagGradientCross tagLaplacian
  simp_rw [realDirDeriv_smul_second U b hU hb]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [Finset.smul_sum,Finset.sum_smul,smul_neg,mul_smul]
  module

/-- The genuine strong L² limit of the first-order commutator of a fixed
smooth cutoff with the actual approximating tag derivatives. -/
theorem tag_gradient_cross_convergence (U:Space→V)(seq:ℕ→Space→V)
    (P:Fin 3→Space→V)(b:Space→ℝ){Db:ℝ}(hb:TagCutoff b Db)
    (hP:TagGradientApprox P seq) :
    Tendsto (fun n=>∫ x:Space,‖tagGradientCross b (fun i=>realDirDeriv (seq n) (tagBasis i)) x-
        tagGradientCross b P x‖^2) atTop (𝓝 0) :=by
  let F:=fun i x=>realDirDeriv b (tagBasis i) x • P i x
  let Fs:=fun n i x=>realDirDeriv b (tagBasis i) x • realDirDeriv (seq n) (tagBasis i) x
  have hwM (i:Fin 3):AEStronglyMeasurable (realDirDeriv b (tagBasis i)) volume:=
    (cutoff_dir_continuous b hb.smooth i).aestronglyMeasurable
  have hwb (i:Fin 3):∀ᵐ x ∂volume,|realDirDeriv b (tagBasis i) x|≤Db:=
    ae_of_all _ (cutoff_dir_bound b hb i)
  have hF (i:Fin 3):MemLp (F i) 2 volume:=
    bounded_real_weight_memLp _ (hwM i) hb.nonnegBound (hwb i) _ (hP.mem i)
  have hFs (n:ℕ)(i:Fin 3):MemLp (Fs n i) 2 volume:=
    bounded_real_weight_memLp _ (hwM i) hb.nonnegBound (hwb i) _ (hP.memSeq i n)
  have hE (i:Fin 3):Tendsto (fun n=>∫ x:Space,‖Fs n i x-F i x‖^2) atTop (𝓝 0):=
    bounded_real_weight_graph_convergence _ (hwM i) hb.nonnegBound (hwb i) _ _ (hP.mem i) (hP.memSeq i) (hP.err i)
  have hL (i:Fin 3):Tendsto (fun n=>(hFs n i).toLp (Fs n i)) atTop (𝓝 ((hF i).toLp (F i))):=
    actual_real_l2_convergence _ _ (hF i) (fun n=>hFs n i) (hE i)
  have hs:=tendsto_finset_sum Finset.univ (fun i _=>hL i)
  have hC:=tag_gradient_cross_memLp b hb P hP.mem
  have hCs (n:ℕ):MemLp (tagGradientCross b (fun i=>realDirDeriv (seq n) (tagBasis i))) 2 volume:=
    tag_gradient_cross_memLp b hb _ (fun i=>hP.memSeq i n)
  have hsum:MemLp (∑ i:Fin 3,F i) 2 volume:=memLp_finset_sum' _ (fun i _=>hF i)
  have hsums (n:ℕ):MemLp (∑ i:Fin 3,Fs n i) 2 volume:=memLp_finset_sum' _ (fun i _=>hFs n i)
  have hEq:(∑ i:Fin 3,F i)=tagGradientCross b P:=by funext x;simp [F,tagGradientCross]
  have hEqs (n:ℕ):(∑ i:Fin 3,Fs n i)=tagGradientCross b (fun i=>realDirDeriv (seq n) (tagBasis i)):=by
    funext x;simp [Fs,tagGradientCross]
  have hl:(∑ i,(hF i).toLp (F i))=hC.toLp (tagGradientCross b P):=by
    rw [←real_l2_sum_toLp _ _ hF hsum]
    exact hsum.toLp_congr hC (ae_of_all _ (congrFun hEq))
  rw [hl] at hs
  have hh:Tendsto (fun n=>(hCs n).toLp (tagGradientCross b (fun i=>realDirDeriv (seq n) (tagBasis i)))) atTop
      (𝓝 (hC.toLp (tagGradientCross b P))) :=by
    refine hs.congr ?_
    intro n
    rw [←real_l2_sum_toLp _ _ (hFs n) (hsums n)]
    exact (hsums n).toLp_congr (hCs n) (ae_of_all _ (congrFun (hEqs n)))
  rw [tendsto_iff_norm_sub_tendsto_zero] at hh
  have hh2:=hh.pow 2
  have hh3:=hh2.congr (fun n=>by rw [←MemLp.toLp_sub,real_l2_norm_sq_physical])
  simpa using hh3

end
end ScottFourier
#print axioms ScottFourier.actual_smooth_cutoff_negLap
#print axioms ScottFourier.tag_gradient_cross_convergence
