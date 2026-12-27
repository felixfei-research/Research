import ScottTagGraphCoefficientUniqueness

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    [NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "T" => Lp F 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local instance : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
variable {ι:Type*}[Fintype ι]
set_option maxHeartbeats 1600000

/-- Actual cutoff repulsive cross pairing for a tag Hilbert subspace
embedded isometrically into ambient spectator L². The embedding of
its physical value is the actual curried full physical H² field,
and the literal repulsive field is known. Product graph approximation
and singular multiplication integrability are derived, not assumed. -/
theorem actual_physical_repulsion_cross_bridge (e:Fin (d+3)≃Fin d⊕Fin 3)
    (u:(A).domain)(I:K→ₗᵢ[ℂ] F)(U W:Space 3→K)
    (hW:MemLp W 2 volume)
    (hI:∀ a b:K,⟪I a,I b⟫_ℂ=⟪a,b⟫_ℂ)
    (hU:(fun x=>I (U x))=ᵐ[volume] physicalTaggedCurry (H:=H) e (u:L))
    (b:Space 3→ℝ)(hb:ContDiff ℝ ∞s b){D Lb:ℝ}
    (hB:ScottFourier.TagCutoff b D)(hLb:0≤Lb)(hL:∀ x,|ScottFourier.tagLaplacian b x|≤Lb)
    (Tb:Space 3→K)(seq:ℕ→Space 3→K)
    (h:ScottFourier.TagGraphApprox (fun x=>b x • U x) Tb seq)
    {a:ℝ}(ha:0≤a)(c:Space d→ι→Space 3)(hc:∀ j,Measurable (fun y=>c y j))
    (hWrep:∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),
      (b x • I (W x)) y=ScottFourier.productSmoothedRepulsion a 0 c (y,x) • (b x • I (U x)) y):
    0≤(∫ x:Space 3,⟪Tb x,b x • W x⟫_ℂ).re:=by
  let J:=physicalTaggedCurry (H:=H) e
  let q:=smooth_compact_component_graph_sequence (selectedTagIndices e) u
  let s:=fun n=>compactSpectatorLp e (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  let G:=J (u:L)
  let T':=J (componentOnFull (selectedTagIndices e) u)
  have hg:ScottFourier.TagGraphApprox G T' s:=actual_curried_physical_graph_approx e u q
  obtain ⟨P,hP⟩:=ScottFourier.actual_tag_gradient_exists G T' s hg
  let Gc:=fun x=>b x • G x
  let Tc:=ScottFourier.tagCutoffNegLap G T' P b
  let Wc:=fun x=>b x • I (W x)
  have hcut:=ScottFourier.actual_cutoff_graph_approx G T' s P b hB hLb hL hg hP
  have hprod:=actual_literal_cutoff_product_graph e u q b hb Gc Tc hcut
  have hG:Gc=ᵐ[volume] fun x=>I (b x • U x):=by
    filter_upwards [hU] with x hx
    change b x • G x=I (b x • U x)
    have hs:I (b x • U x)=b x • I (U x):=I.toLinearMap.map_smul_of_tower (b x) (U x)
    rw [hs,hx]
  have hT:Tc=ᵐ[volume] fun x=>I (Tb x):=
    actual_tag_graph_coefficient_unique I.toContinuousLinearMap _ Tb seq h _ Tc _ hcut hG
  have hWc:MemLp Wc 2 volume:=ScottFourier.bounded_real_weight_memLp b hB.smooth.continuous.aestronglyMeasurable
    zero_le_one (ae_of_all _ hB.valueBound) _ (I.toContinuousLinearMap.comp_memLp' hW)
  have hWrep':∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),
      Wc x y=ScottFourier.productSmoothedRepulsion a 0 c (y,x) • Gc x y:=by
    filter_upwards [hWrep,hU] with x hx hUx
    filter_upwards [hx] with y hy
    rw [hy,hUx]
  have hcross:=actual_literal_cutoff_repulsion_cross Gc Tc Wc hcut.hU hcut.hT hWc hprod ha c hc hWrep'
  have hEq:(∫ x:Space 3,⟪Tc x,Wc x⟫_ℂ)=(∫ x:Space 3,⟪Tb x,b x • W x⟫_ℂ):=by
    apply integral_congr_ae
    filter_upwards [hT] with x hx
    change ⟪Tc x,b x • I (W x)⟫_ℂ=_
    have hs:I (b x • W x)=b x • I (W x):=I.toLinearMap.map_smul_of_tower (b x) (W x)
    rw [hx,←hs,hI]
  rwa [hEq] at hcross

end
end ScottKinetic
#print axioms ScottKinetic.actual_physical_repulsion_cross_bridge
