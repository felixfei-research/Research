import ScottDirectRawPhysicalCell
import ScottSpectatorGraphL2

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal LinearPMap

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
variable {Ω:Type*} [MeasurableSpace Ω]
variable (μ:Measure Ω) [SFinite μ]
local instance : InnerProductSpace ℝ (Lp V 2 μ) := InnerProductSpace.complexToReal
variable {ι ηn:Type*} [Fintype ι] [Fintype ηn]

/-- Direct local physical cell. The sole tag graph is the uncut strong
L² Laplacian graph. Both cutoff graphs, their tag L¹ membership and
convergence, the mass scale, cutoff force equation and bound follow.
The product-space repulsion graph and physical operator/domain identification
are retained. Bounded positive spectator truncations and the offset pairing
are derived from the actual supplied positive self-adjoint operator graph. -/
structure PhysicalDirectRawSelfAdjointCell (d e:Space→ℝ)(K M E0 E1 B0:ℝ):Prop where
  witness : ∃ (U TU A0 W0:Space→Lp V 2 μ)(seqTag:ℕ→Space→Lp V 2 μ)
      (a b:Space→ℝ)(C Da Db La L:ℝ)(z:ηn→ℝ)(cn:ηn→Space)
      (SA:(Lp V 2 μ)→ₗ.[ℂ] (Lp V 2 μ))
      (Gp Tp:Ω×Space→V)(seq:ℕ→Ω→Space→V)(s:ℝ)(c:Ω→ι→Space)
      (h:TagGraphApprox U TU seqTag),
    let P:=Classical.choose (actual_tag_gradient_exists U TU seqTag h)
    let G:=fun x=>b x • U x
    let T:=tagCutoffNegLap U TU P b
    let A:=fun x=>b x • A0 x
    let W:=fun x=>b x • W0 x
    TagCutoff a Da ∧ TagCutoff b Db ∧ 0≤C ∧ 0≤La ∧ 0≤L ∧ NestedDerivativeCutoffs a b ∧
    (∀ x,|tagLaplacian a x|≤La) ∧ (∀ x,|tagLaplacian b x|≤L) ∧
    (∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0) ∧
    (∀ x∈ball (0:Space) 1,b x=1) ∧
    (∀ j,0≤z j) ∧
    (∀ᵐ x ∂volume,TU x+A0 x+W0 x=tagNuclearPotential z cn x • U x) ∧
    IsSelfAdjoint SA ∧ (∀ u:SA.domain,0≤(⟪(u:Lp V 2 μ),SA u⟫_ℂ).re) ∧
    (∀ᵐ x ∂volume,(U x,A0 x)∈SA.graph) ∧
    (∀ᵐ x ∂volume,0≤(⟪U x,W0 x⟫_ℂ).re) ∧
    ((∑ j,z j)≤C ∨ ∀ x∈ball (0:Space) 4, |tagNuclearPotential z cn x|≤C) ∧
    MemLp A 2 volume ∧ MemLp W 2 volume ∧
    MemLp Gp 2 (μ.prod volume) ∧ MemLp Tp 2 (μ.prod volume) ∧
    (∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y)) ∧
    (∀ n,MemLp (fun u:Ω×Space=>seq n u.1 u.2) 2 (μ.prod volume)) ∧
    (∀ n,MemLp (fun u:Ω×Space=>realNegLap (seq n u.1) u.2) 2 (μ.prod volume)) ∧
    Tendsto (fun n=>∫ u:Ω×Space,‖seq n u.1 u.2-Gp u‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ u:Ω×Space,‖realNegLap (seq n u.1) u.2-Tp u‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    0≤s ∧ (∀ j,Measurable (fun y=>c y j)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,G x y=Gp (y,x)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,T x y=Tp (y,x)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,W x y=productSmoothedRepulsion s 0 c (y,x) • G x y) ∧
    d=ᵐ[volume.restrict (ball (0:Space) 4)] (fun x=>‖U x‖^2) ∧
    ContinuousOn d (ball (0:Space) 1) ∧ IntegrableOn e (ball (0:Space) 4) ∧
    IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 4) ∧
    (∫ x in ball (0:Space) 4,e x)≤E0 ∧
    (∫ x in ball (0:Space) 4,|d x-e x|)≤E1 ∧
    B0≤K ∧ tagUniformForceCoeff C Da Db L*B0≤K

set_option maxHeartbeats 1500000 in
theorem physical_direct_raw_cell_from_selfadjoint (d e:Space→ℝ){K M E0 E1 B0:ℝ}
    (data:PhysicalDirectRawSelfAdjointCell (V:=V) μ (ι:=ι) (ηn:=ηn) d e K M E0 E1 B0):
    PhysicalDirectRawCell (V:=V) μ (ι:=ι) (ηn:=ηn) d e K M E0 E1 B0:=by
  obtain ⟨U,TU,A0,W0,seqTag,a,b,C,Da,Db,La,L,z,cn,SA,Gp,Tp,seq,s,c,h,
    ha,hb,hC,hLa,hL,hn,hLaB,hLb,hLs,hOne,hz,hEq,hSA,hSApos,hGraph,hWpos,hCoulomb,hAL,hWL,
    hGp,hTp,hCprod,hSeq,hSeqT,hErr,hTErr,hs,hc,hGrep,hTrep,hWrep,
    hRep4,hd,he,hRaw,hE0,hE1,hB0,hCoeff⟩:=data.witness
  let G:=fun x=>b x • U x
  let A:=fun x=>b x • A0 x
  have hApos:∀ᵐ x ∂volume,0≤(⟪U x,A0 x⟫_ℂ).re:=by
    filter_upwards [hGraph] with x hx
    obtain ⟨u,hu⟩:=SA.mem_graph_iff.mp hx
    change (u:Lp V 2 μ)=U x ∧ SA u=A0 x at hu
    rw [←hu.1,←hu.2]
    exact hSApos u
  have hGraphCut:∀ᵐ x ∂volume,(G x,A x)∈SA.graph:=by
    filter_upwards [hGraph] with x hx
    exact SA.graph.smul_mem (b x:ℂ) hx
  have hG:MemLp G 2 volume:=bounded_real_weight_memLp b hb.smooth.continuous.aestronglyMeasurable zero_le_one (ae_of_all _ hb.valueBound) U h.hU
  obtain ⟨B,hB,hApproxA⟩:=positive_selfadjoint_tag_graph_truncations SA hSA hSApos G A hG hAL hGraphCut
  exact ⟨U,TU,A0,W0,seqTag,a,b,C,Da,Db,La,L,z,cn,B,Gp,Tp,seq,s,c,h,
    ha,hb,hC,hLa,hL,hn,hLaB,hLb,hLs,hOne,hz,hEq,hApos,hWpos,hCoulomb,hAL,hWL,
    hB,hApproxA,hGp,hTp,hCprod,hSeq,hSeqT,hErr,hTErr,hs,hc,hGrep,hTrep,hWrep,
    hRep4,hd,he,hRaw,hE0,hE1,hB0,hCoeff⟩

end
end ScottFourier
#print axioms ScottFourier.physical_direct_raw_cell_from_selfadjoint
