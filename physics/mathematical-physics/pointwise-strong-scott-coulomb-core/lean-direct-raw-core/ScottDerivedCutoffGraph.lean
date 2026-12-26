import ScottGrowingCoreCaccioppoli

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]


def tagCutoffNegLap (U T:Space→V)(P:Fin 3→Space→V)(b:Space→ℝ)(x:Space):V :=
  b x • T x-(2:ℝ) • tagGradientCross b P x-tagLaplacian b x • U x

set_option maxHeartbeats 1000000 in
/-- Derive the cutoff negative-Laplacian graph approximation, not merely
its identification, from uncut graph convergence and actual first
derivatives. No separate cutoff graph convergence hypothesis is needed. -/
theorem actual_cutoff_graph_approx (U T:Space→V)(seq:ℕ→Space→V)
    (P:Fin 3→Space→V)(b:Space→ℝ){Db L:ℝ}(hb:TagCutoff b Db)(hL:0≤L)
    (hLb:∀ x,|tagLaplacian b x|≤L)
    (h:TagGraphApprox U T seq)
    (hP:TagGradientApprox P seq) :
    TagGraphApprox (fun x=>b x • U x) (tagCutoffNegLap U T P b)
      (fun n x=>b x • seq n x) :=by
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

  have hLapt:MemLp (tagCutoffNegLap U T P b) 2 volume:=hK
  have hLaps (n:ℕ):MemLp (realNegLap (fun x=>b x • seq n x)) 2 volume:=by
    rw [hEq n];exact hKs n
  have hComb2:Tendsto (fun n=>(hLaps n).toLp (realNegLap (fun x=>b x • seq n x))) atTop
      (𝓝 (hLapt.toLp (tagCutoffNegLap U T P b))) :=by
    refine hComb.congr ?_
    intro n
    exact (hKs n).toLp_congr (hLaps n) (ae_of_all _ (congrFun (hEq n).symm))
  have hLapErr:Tendsto (fun n=>∫ x:Space,‖realNegLap (fun x=>b x • seq n x) x-
      tagCutoffNegLap U T P b x‖^2) atTop (𝓝 0):=by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hComb2
    have hh:=hComb2.pow 2
    have hh2:=hh.congr (fun n=>by rw [←MemLp.toLp_sub,real_l2_norm_sq_physical])
    simpa using hh2
  exact ⟨bounded_real_weight_memLp _ hbM zero_le_one hbB _ h.hU,hLapt,
    fun n=>⟨hb.smooth.smul (h.smooth n).1,(h.smooth n).2.smul_left⟩,
    fun n=>bounded_real_weight_memLp _ hbM zero_le_one hbB _ (h.mem n),hLaps,
    bounded_real_weight_graph_convergence _ hbM zero_le_one hbB _ _ h.hU h.mem h.err,
    hLapErr⟩

end
end ScottFourier
#print axioms ScottFourier.actual_cutoff_graph_approx
