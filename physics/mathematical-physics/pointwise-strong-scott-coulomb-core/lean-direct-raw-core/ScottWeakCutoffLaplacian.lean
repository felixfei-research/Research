import ScottCutoffLaplacianProduct

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

set_option maxHeartbeats 1000000 in
/-- Actual negative-Laplacian cutoff product rule on the strong physical
tag graph, with the physical first derivatives supplied as L² graph
limits. No cutoff force equation is assumed. -/
theorem actual_weak_cutoff_negLap (U T Tb:Space→V)(seq:ℕ→Space→V)
    (P:Fin 3→Space→V)(b:Space→ℝ){Db L:ℝ}(hb:TagCutoff b Db)(hL:0≤L)
    (hLb:∀ x,|tagLaplacian b x|≤L)
    (h:TagGraphApprox U T seq)
    (hc:TagGraphApprox (fun x=>b x • U x) Tb (fun n x=>b x • seq n x))
    (hP:TagGradientApprox P seq) :
    ∀ᵐ x ∂volume,Tb x=b x • T x-(2:ℝ) • tagGradientCross b P x-tagLaplacian b x • U x :=by
  let F:=fun x=>b x • T x
  let Fs:=fun n x=>b x • realNegLap (seq n) x
  let G:=tagGradientCross b P
  let Gs:=fun n=>tagGradientCross b (fun i=>realDirDeriv (seq n) (tagBasis i))
  let H:=fun x=>tagLaplacian b x • U x
  let Hs:=fun n x=>tagLaplacian b x • seq n x
  have hbM:AEStronglyMeasurable b volume:=hb.smooth.continuous.aestronglyMeasurable
  have hbB:∀ᵐ x ∂volume,|b x|≤1:=ae_of_all _ hb.valueBound
  have hwM:AEStronglyMeasurable (tagLaplacian b) volume:=(tagLaplacian_continuous b hb.smooth).aestronglyMeasurable
  have hwB:∀ᵐ x ∂volume,|tagLaplacian b x|≤L:=ae_of_all _ hLb
  have hF:MemLp F 2 volume:=bounded_real_weight_memLp b hbM zero_le_one hbB _ h.hT
  have hFs (n:ℕ):MemLp (Fs n) 2 volume:=bounded_real_weight_memLp b hbM zero_le_one hbB _ (h.memT n)
  have hG:MemLp G 2 volume:=tag_gradient_cross_memLp b hb P hP.mem
  have hGs (n:ℕ):MemLp (Gs n) 2 volume:=tag_gradient_cross_memLp b hb _ (fun i=>hP.memSeq i n)
  have hH:MemLp H 2 volume:=bounded_real_weight_memLp _ hwM hL hwB _ h.hU
  have hHs (n:ℕ):MemLp (Hs n) 2 volume:=bounded_real_weight_memLp _ hwM hL hwB _ (h.mem n)
  have hFe:=bounded_real_weight_graph_convergence b hbM zero_le_one hbB _ _ h.hT h.memT h.errT
  have hGe:=tag_gradient_cross_convergence U seq P b hb hP
  have hHe:=bounded_real_weight_graph_convergence _ hwM hL hwB _ _ h.hU h.mem h.err
  have hFconv:=actual_real_l2_convergence F Fs hF hFs hFe
  have hGconv:=actual_real_l2_convergence G Gs hG hGs hGe
  have hHconv:=actual_real_l2_convergence H Hs hH hHs hHe
  have hCombConv:=
    (hFconv.sub (hGconv.const_smul (2:ℝ))).sub hHconv
  let K:=F-(2:ℝ) • G-H
  let Ks:=fun n=>Fs n-(2:ℝ) • Gs n-Hs n
  have hK:MemLp K 2 volume:=(hF.sub (hG.const_smul (2:ℝ))).sub hH
  have hKs (n:ℕ):MemLp (Ks n) 2 volume:=
    ((hFs n).sub ((hGs n).const_smul (2:ℝ))).sub (hHs n)
  have hComb:Tendsto (fun n=>(hKs n).toLp (Ks n)) atTop (𝓝 (hK.toLp K)):=by
    simpa only [K,Ks,MemLp.toLp_sub,MemLp.toLp_const_smul] using hCombConv
  have hEq (n:ℕ):realNegLap (fun x=>b x • seq n x)=Ks n:=by
    funext x
    exact actual_smooth_cutoff_negLap (seq n) b (h.smooth n).1 hb.smooth x
  have hComb2:Tendsto (fun n=>(hc.memT n).toLp (realNegLap (fun x=>b x • seq n x))) atTop (𝓝 (hK.toLp K)):=by
    refine hComb.congr ?_
    intro n
    exact (hKs n).toLp_congr (hc.memT n) (ae_of_all _ (congrFun (hEq n).symm))
  have hTc:=actual_real_l2_convergence Tb _ hc.hT hc.memT hc.errT
  have hh:=tendsto_nhds_unique hTc hComb2
  exact (MemLp.toLp_eq_toLp_iff hc.hT hK).mp hh

/-- The strong graph product rule transfers the original tagged equation
to the inner cutoff. Scalar commutation of the physical spectator and
repulsion is stated explicitly as the physical operator identification. -/
theorem actual_inner_force_equation (U T Tb A W Ab Wb:Space→V)(seq:ℕ→Space→V)
    (P:Fin 3→Space→V)(b N:Space→ℝ){Db L:ℝ}(hb:TagCutoff b Db)(hL:0≤L)
    (hLb:∀ x,|tagLaplacian b x|≤L)
    (h:TagGraphApprox U T seq)
    (hc:TagGraphApprox (fun x=>b x • U x) Tb (fun n x=>b x • seq n x))
    (hP:TagGradientApprox P seq)
    (hEq:∀ᵐ x ∂volume,T x+A x+W x=N x • U x)
    (hAb:∀ᵐ x ∂volume,Ab x=b x • A x)
    (hWb:∀ᵐ x ∂volume,Wb x=b x • W x):
    ∀ᵐ x ∂volume,Tb x+Ab x+Wb x=physicalInnerForce U b N P x :=by
  have hTb:=actual_weak_cutoff_negLap U T Tb seq P b hb hL hLb h hc hP
  filter_upwards [hTb,hEq,hAb,hWb] with x hx he ha hw
  rw [hx,ha,hw,physicalInnerForce]
  have he':b x • T x+b x • A x+b x • W x=N x • (b x • U x):=by
    rw [←smul_add,←smul_add,he,smul_smul,smul_smul,mul_comm]
  rw [show b x • T x-(2:ℝ) • tagGradientCross b P x-tagLaplacian b x • U x+b x • A x+b x • W x=
      (b x • T x+b x • A x+b x • W x)-(2:ℝ) • tagGradientCross b P x-tagLaplacian b x • U x by abel,he']

end
end ScottFourier
#print axioms ScottFourier.actual_weak_cutoff_negLap
#print axioms ScottFourier.actual_inner_force_equation
