import ScottPhysicalTagCutoffProduct
import ScottCurryProductRepresentative

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "T" => Lp F 2 (volume:Measure (Space 3))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local instance : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
set_option maxHeartbeats 1300000

/-- Product L² limits of the actual physical smooth cutoff and
its literal tag component Laplacian. Their curried representatives
are precisely the strong Bochner cutoff graph limits. -/
theorem actual_curried_cutoff_product_limits (e:Fin (d+3)≃Fin d⊕Fin 3)
    (u:(A).domain)(q:SmoothCompactComponentGraphSeq (selectedTagIndices e) u)
    (b:Space 3→ℝ)(hb:ContDiff ℝ ∞s b)
    (G Tb:Space 3→F)
    (h:ScottFourier.TagGraphApprox G Tb
      (fun n x=>b x • compactSpectatorLp e (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n) x)):
    let J:=physicalCoordinateUnitary (H:=H) e
    let f:=fun n=>physicalTagCutoffField e b (q.seq n)
    let hc:=fun n=>physical_tag_cutoff_smooth e b (q.seq n) hb (q.smooth n)
    let hs:=fun n=>physical_tag_cutoff_compact e b (q.seq n) (q.compact n)
    ∃ Gp Tp:P,
      Tendsto (fun n=>J (compactSmoothL2 (f n) ((contDiff_infty.mp (hc n)) 0) (hs n))) atTop (𝓝 Gp) ∧
      Tendsto (fun n=>J (compactComponentLp (selectedTagIndices e) (f n) ((contDiff_infty.mp (hc n)) 2) (hs n))) atTop (𝓝 Tp) ∧
      (∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),G x y=Gp (y,x)) ∧
      (∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),Tb x y=Tp (y,x)):=by
  intro J f hc hs
  let seq:=fun n x=>b x • compactSpectatorLp e (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n) x
  let Gs:=fun n=>J (compactSmoothL2 (f n) ((contDiff_infty.mp (hc n)) 0) (hs n))
  let Ts:=fun n=>J (compactComponentLp (selectedTagIndices e) (f n) ((contDiff_infty.mp (hc n)) 2) (hs n))
  let Q:=physicalCurryIsometry (H:=H) e
  have hUn (n:ℕ):compactSpectatorLp e (f n) ((contDiff_infty.mp (hc n)) 2) (hs n)=seq n:=
    compact_spectator_tag_cutoff e b (q.seq n) hb (q.smooth n) (q.compact n)
  have hEq (n:ℕ):Q (Gs n)=(h.mem n).toLp (seq n) ∧
      Q (Ts n)=(h.memT n).toLp (ScottFourier.realNegLap (seq n)):=by
    obtain ⟨hG,hT,hG',hT'⟩:=compact_curried_graph_toLp e (f n) (hc n) (hs n)
    have hLap:=congrArg ScottFourier.realNegLap (hUn n)
    exact ⟨hG'.symm.trans (hG.toLp_congr (h.mem n) (ae_of_all _ (congrFun (hUn n)))),
      hT'.symm.trans (hT.toLp_congr (h.memT n) (ae_of_all _ (congrFun hLap)))⟩
  have hG:=ScottFourier.actual_real_l2_convergence G seq h.hU h.mem h.err
  have hT:=ScottFourier.actual_real_l2_convergence Tb _ h.hT h.memT h.errT
  have hg:Tendsto (fun n=>Q (Gs n)) atTop (𝓝 (h.hU.toLp G)):=hG.congr (fun n=>(hEq n).1.symm)
  have ht:Tendsto (fun n=>Q (Ts n)) atTop (𝓝 (h.hT.toLp Tb)):=hT.congr (fun n=>(hEq n).2.symm)
  obtain ⟨Gp,hGp,eGp⟩:=product_curry_strong_limit e Gs _ hg
  obtain ⟨Tp,hTp,eTp⟩:=product_curry_strong_limit e Ts _ ht
  exact ⟨Gp,Tp,hGp,hTp,curry_product_representative_ae e Gp G h.hU eGp,
    curry_product_representative_ae e Tp Tb h.hT eTp⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_curried_cutoff_product_limits
