import ScottLiteralProductApproximation

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local instance : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
set_option maxHeartbeats 1500000

theorem physical_coordinate_unitary_ae_compact (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hf:ContDiff ℝ 0 f)(hs:HasCompactSupport f):
    physicalCoordinateUnitary e (compactSmoothL2 f hf hs)=ᵐ[volume.prod volume]
      (fun z:Space d×Space 3=>f (sliceEmbed e z.1 z.2)):=by
  let u:=compactSmoothL2 f hf hs
  have hu:u=ᵐ[volume] f:=MemLp.coeFn_toLp _
  have hU:=physical_coordinate_unitary_ae e u
  have hu':∀ᵐ z ∂(volume:Measure (Space d)).prod (volume:Measure (Space 3)),
      u (sliceEmbed e z.1 z.2)=f (sliceEmbed e z.1 z.2):=
    (physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae_eq_comp hu
  filter_upwards [hU,hu'] with z h1 h2
  exact h1.trans h2

/-- Actual product-space smooth tag graph approximations for a
Bochner cutoff graph. All representatives, product L² convergence,
and pointwise smooth tag slices are derived from the genuine full
physical H² sequence, not supplied as additional slice hypotheses. -/
structure LiteralCutoffProductGraph (G Tb:Space 3→F):Prop where
  witness:∃ (Gp Tp:P)(seq:ℕ→Space d→Space 3→H),
    (∀ n y,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y)) ∧
    (∀ n,MemLp (fun z:Space d×Space 3=>seq n z.1 z.2) 2 (volume.prod volume)) ∧
    (∀ n,MemLp (fun z:Space d×Space 3=>ScottFourier.realNegLap (seq n z.1) z.2) 2 (volume.prod volume)) ∧
    Tendsto (fun n=>∫ z:Space d×Space 3,‖seq n z.1 z.2-Gp z‖^2 ∂volume.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ z:Space d×Space 3,‖ScottFourier.realNegLap (seq n z.1) z.2-Tp z‖^2 ∂volume.prod volume) atTop (𝓝 0) ∧
    (∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),G x y=Gp (y,x)) ∧
    (∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),Tb x y=Tp (y,x))

theorem actual_literal_cutoff_product_graph (e:Fin (d+3)≃Fin d⊕Fin 3)
    (u:(A).domain)(q:SmoothCompactComponentGraphSeq (selectedTagIndices e) u)
    (b:Space 3→ℝ)(hb:ContDiff ℝ ∞s b)
    (G Tb:Space 3→F)
    (h:ScottFourier.TagGraphApprox G Tb
      (fun n x=>b x • compactSpectatorLp e (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n) x)):
    LiteralCutoffProductGraph G Tb:=by
  let J:=physicalCoordinateUnitary (H:=H) e
  let f:=fun n=>physicalTagCutoffField e b (q.seq n)
  let hc:=fun n=>physical_tag_cutoff_smooth e b (q.seq n) hb (q.smooth n)
  let hs:=fun n=>physical_tag_cutoff_compact e b (q.seq n) (q.compact n)
  let Gs:=fun n=>J (compactSmoothL2 (f n) ((contDiff_infty.mp (hc n)) 0) (hs n))
  let Ts:=fun n=>J (compactComponentLp (selectedTagIndices e) (f n) ((contDiff_infty.mp (hc n)) 2) (hs n))
  let seq:=fun n y x=>coordinateSlice e (f n) y x
  obtain ⟨Gp,Tp,hG,hT,hGrep,hTrep⟩:=actual_curried_cutoff_product_limits e u q b hb G Tb h
  have hGs (n:ℕ):Gs n=ᵐ[volume.prod volume] (fun z:Space d×Space 3=>seq n z.1 z.2):=
    physical_coordinate_unitary_ae_compact e (f n) (contDiff_infty.mp (hc n) 0) (hs n)
  have hTs (n:ℕ):Ts n=ᵐ[volume.prod volume] (fun z:Space d×Space 3=>ScottFourier.realNegLap (seq n z.1) z.2):=by
    let p:=componentNegLap (selectedTagIndices e) (f n)
    have hp:=component_negLap_smooth_infty (selectedTagIndices e) (f n) (hc n)
    have hps:=component_negLap_compact (selectedTagIndices e) (f n) (hs n)
    have h0:compactComponentLp (selectedTagIndices e) (f n) ((contDiff_infty.mp (hc n)) 2) (hs n)=
      compactSmoothL2 p ((contDiff_infty.mp hp) 0) hps:=rfl
    have h1:=physical_coordinate_unitary_ae_compact e p ((contDiff_infty.mp hp) 0) hps
    change J (compactComponentLp (selectedTagIndices e) (f n) ((contDiff_infty.mp (hc n)) 2) (hs n))=ᵐ[volume.prod volume] _
    rw [h0]
    exact h1.mono (fun z hz=>hz.trans (coordinate_slice_laplacian e (f n) ((contDiff_infty.mp (hc n)) 2) z.1 z.2).symm)
  have hG' :=literal_l2_approx_of_strong Gp Gs (fun n z=>seq n z.1 z.2) hGs hG
  have hT' :=literal_l2_approx_of_strong Tp Ts (fun n z=>ScottFourier.realNegLap (seq n z.1) z.2) hTs hT
  exact ⟨Gp,Tp,seq,fun n y=>⟨coordinate_slice_smooth e _ ((contDiff_infty.mp (hc n)) 2) y,
    coordinate_slice_support e _ (hs n) y⟩,hG'.1,hT'.1,hG'.2,hT'.2,hGrep,hTrep⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_literal_cutoff_product_graph
