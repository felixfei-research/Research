import ScottLiteralProductMemLp

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "F" => Lp H 2 (volume:Measure (Space d))
variable {ι:Type*}[Fintype ι]
set_option maxHeartbeats 1200000

/-- True singular repulsive cross pairing for the established literal
physical product cutoff graph. Product L² membership of the Coulomb
term follows from the Bochner L² field and its literal slice identity. -/
theorem actual_literal_cutoff_repulsion_cross
    (G T W:Space 3→F)(hG:MemLp G 2 volume)(hT:MemLp T 2 volume)(hW:MemLp W 2 volume)
    (h:LiteralCutoffProductGraph G T)
    {a:ℝ}(ha:0≤a)(c:Space d→ι→Space 3)(hc:∀ j,Measurable (fun y=>c y j))
    (hWrep:∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),
      W x y=ScottFourier.productSmoothedRepulsion a 0 c (y,x) • G x y):
    0≤(∫ x:Space 3,⟪T x,W x⟫_ℂ).re:=by
  obtain ⟨Gp,Tp,seq,hC,hSeq,hSeqT,hErr,hTErr,hGrep,hTrep⟩:=h.witness
  let μ:Measure (Space d):=volume
  let Wp:=fun z:Space d×Space 3=>ScottFourier.productSmoothedRepulsion a 0 c z • Gp z
  have hWrep':∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂μ,W x y=Wp (y,x):=by
    filter_upwards [hWrep,hGrep] with x hx hx'
    filter_upwards [hx,hx'] with y hy hy'
    rw [hy,hy']
  have hMp:AEStronglyMeasurable Wp (μ.prod volume):=
    (ScottFourier.productSmoothedRepulsion_measurable a 0 c hc).aestronglyMeasurable.smul (Lp.memLp Gp).1
  have hWp:=actual_literal_product_memLp Wp hMp W hW hWrep'
  have hSp:=ScottFourier.actual_singular_repulsive_pair_graph μ Gp Tp seq (Lp.memLp Gp) (Lp.memLp Tp)
    (fun n=>ae_of_all _ (hC n)) hSeq hSeqT hErr hTErr ha c hc hWp
  have hcross:0≤(∫ x:Space 3,⟪W x,T x⟫_ℂ).re:=by
    rw [ScottFourier.actual_tag_slice_real_pair μ Wp Tp W T hWp (Lp.memLp Tp) hW hT hWrep' hTrep]
    exact hSp
  have hSym:(∫ x:Space 3,⟪T x,W x⟫_ℂ).re=(∫ x:Space 3,⟪W x,T x⟫_ℂ).re:=by
    rw [←ScottFourier.l2_inner_physical T W hT hW,←ScottFourier.l2_inner_physical W T hW hT]
    exact inner_re_symm (𝕜:=ℂ) (hT.toLp T) (hW.toLp W)
  exact hSym.symm ▸ hcross

end
end ScottKinetic
#print axioms ScottKinetic.actual_literal_cutoff_repulsion_cross
