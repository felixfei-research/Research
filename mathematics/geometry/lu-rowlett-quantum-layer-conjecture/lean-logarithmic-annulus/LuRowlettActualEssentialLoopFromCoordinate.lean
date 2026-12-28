import LuRowlettActualEssentialCircleWinding
open Set Filter Metric Real
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section

/-- Any based circle with a continuous inverse angular reparameterization
is essential in a ball whose punctured complex coordinate is continuous
and nowhere zero. -/
theorem essentialCircleFromPuncturedCoordinate {P:Type*} [MetricSpace P]
    (b:P) (L r:ℝ) (hr:0<r) (loop:ℝ→P) (coord:P→ℂ)
    (hc:ContinuousOn coord (closedBall b (2*L)))
    (hne:∀ p∈closedBall b (2*L),coord p≠0)
    (hbr:coord b=(r:ℂ))
    (param:ℝ→ℝ) (hparam:ContinuousOn param (Icc 0 1))
    (hparamU:MapsTo param (Icc 0 1) (Icc 0 1)) (hparam0:param 0=0) (hparam1:param 1=1)
    (hcircle:∀ t∈Icc (0:ℝ) 1,coord (loop (param t))=(r:ℂ)*unitWindingCircle t):
    essentialInBall b (2*L) loop:=by
  rintro ⟨K,hK,hends,hside,hball⟩
  let S:=Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1
  have hp:MapsTo (fun p:ℝ×ℝ=>(p.1,param p.2)) S S:=fun p hp=>⟨hp.1,hparamU hp.2⟩
  have hpc:ContinuousOn (fun p:ℝ×ℝ=>(p.1,param p.2)) S:=
    continuous_fst.continuousOn.prodMk (hparam.comp continuous_snd.continuousOn (fun p hp=>hp.2))
  have hKK:ContinuousOn (fun p:ℝ×ℝ=>K (p.1,param p.2)) S:=hK.comp hpc hp
  have hmap:MapsTo (fun p:ℝ×ℝ=>K (p.1,param p.2)) S (closedBall b (2*L)):=fun p hp=>
    hball _ (hparamU hp.2 |> fun h=>⟨hp.1,h⟩)
  let G:=fun p:ℝ×ℝ=>coord (K (p.1,param p.2))
  apply puncturedCircleNoContinuousContraction r hr G (hc.comp hKK hmap)
    (fun p hp=>hne _ (hmap hp))
  · intro t ht
    change coord (K (0,param t))=_
    rw [(hends (param t) (hparamU ht)).1,hbr]
  · intro t ht
    change coord (K (1,param t))=_
    rw [(hends (param t) (hparamU ht)).2]
    exact hcircle t ht
  · intro s hs
    change coord (K (s,param 0))=_
    rw [hparam0,(hside s hs).1,hbr]
  · intro s hs
    change coord (K (s,param 1))=_
    rw [hparam1,(hside s hs).2,hbr]

#print axioms essentialCircleFromPuncturedCoordinate
end
end LuRowlettLogPotential
