import ScottUncutPhysicalCell

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal FourierTransform

variable {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
local instance : InnerProductSpace ℝ V := InnerProductSpace.complexToReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [SFinite μ]
variable {ι:Type*} [Fintype ι]

variable {ηn:Type*} [Fintype ηn]
/-- Physical cells with a single uncut tag L² graph and the actual inner
cutoff L¹ sequence. The original physical inputs remain otherwise explicit. -/
structure PhysicalUncutCaccioppoliCell (d : Space→ℝ)(K M:ℝ) : Prop where
  witness : ∃ (G T A W:Space→Lp V 2 μ) (seqTag:ℕ→Space→Lp V 2 μ)
      (B:ℕ→(Lp V 2 μ)→L[ℂ] (Lp V 2 μ))
      (Gp Tp:Ω×Space→V) (seq:ℕ→Ω→Space→V) (s:ℝ) (c:Ω→ι→Space),
    Integrable G ∧ MemLp G 2 volume ∧ Integrable T ∧ MemLp T 2 volume ∧
    MemLp A 2 volume ∧ MemLp W 2 volume ∧
    (∀ n,ContDiff ℝ 2 (seqTag n)) ∧ (∀ n,HasCompactSupport (seqTag n)) ∧
    Tendsto (fun n=>∫ x:Space,‖seqTag n x-G x‖) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ x:Space,‖negLap (seqTag n) x-T x‖) atTop (𝓝 0) ∧
    (∀ n z,0≤(⟪z,B n z⟫_ℂ).re) ∧
    Tendsto (fun n=>∫ x:Space,‖B n (G x)-A x‖^2) atTop (𝓝 0) ∧
    MemLp Gp 2 (μ.prod volume) ∧ MemLp Tp 2 (μ.prod volume) ∧
    (∀ n,∀ᵐ y ∂μ,ContDiff ℝ 2 (seq n y) ∧ HasCompactSupport (seq n y)) ∧
    (∀ n,MemLp (fun z:Ω×Space=>seq n z.1 z.2) 2 (μ.prod volume)) ∧
    (∀ n,MemLp (fun z:Ω×Space=>realNegLap (seq n z.1) z.2) 2 (μ.prod volume)) ∧
    Tendsto (fun n=>∫ z:Ω×Space,‖seq n z.1 z.2-Gp z‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ z:Ω×Space,‖realNegLap (seq n z.1) z.2-Tp z‖^2 ∂μ.prod volume) atTop (𝓝 0) ∧
    0≤s ∧ (∀ j,Measurable (fun y=>c y j)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,G x y=Gp (y,x)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,T x y=Tp (y,x)) ∧
    (∀ᵐ x ∂volume,∀ᵐ y ∂μ,W x y=productSmoothedRepulsion s 0 c (y,x) • G x y) ∧
    UncutPhysicalForceWitness (κ:=ηn) G T A W seqTag K M ∧
    ContinuousOn d (ball (0:Space) 1) ∧
    d=ᵐ[volume.restrict (ball (0:Space) 1)] (fun x=>‖G x‖^2)



/-- Assemble physical tag and product-space force with cutoff approximation
and the uniform cutoff force derived from a single uncut physical graph. -/
theorem physical_caccioppoli_cell_from_uncut (d:Space→ℝ){K M:ℝ}
    (data:PhysicalUncutCaccioppoliCell (V:=V) μ (ι:=ι) (ηn:=ηn) d K M) :
    PhysicalCaccioppoliCell (V:=V) μ (ι:=ι) (ηn:=ηn) d K M :=by
  obtain ⟨G,T,A,W,seqTag,B,Gp,Tp,seq,s,c,hGi,hGL,hTi,hTL,hAL,hWL,
    hCtag,hStag,hErrTag,hTErrTag,hB,hApproxA,hGp,hTp,hC,hSeq,hSeqT,hErr,hTErr,
    hs,hc,hGrep,hTrep,hWrep,hUncut,hd,hRep⟩:=data.witness
  have ht:Tendsto (fun n=>∫ x:Space,‖realNegLap (seqTag n) x-T x‖) atTop (𝓝 0):=hTErrTag
  have hLocal:=actual_local_witness_from_uncut_graph G T A W seqTag hTi ht hUncut
  exact ⟨G,T,A,W,seqTag,B,Gp,Tp,seq,s,c,hGi,hGL,hTi,hTL,hAL,hWL,
    hCtag,hStag,hErrTag,hTErrTag,hB,hApproxA,hGp,hTp,hC,hSeq,hSeqT,hErr,hTErr,
    hs,hc,hGrep,hTrep,hWrep,hLocal,hd,hRep⟩

structure GrowingCoreUncutCaccioppoliInputs {ν:Type*}(rho:Space→ℝ)(model:ν→Space→ℝ)
    (nucleus:ν→Space)(Z ε κ δ c K A:ℝ) : Prop where
  innerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    dist p (nucleus m)≤ innerRadius Z→
      let L:=1+Z*dist p (nucleus m)
      let M:=L^(-(3:ℝ)/2)
      let d:=scaledDensity rho p (1/Z)
      let e:=scaledDensity (model m) p (1/Z)
      c*M≤e 0 ∧
      PhysicalUncutCaccioppoliCell (V:=V) μ (ι:=ι) (ηn:=ηn) d K M ∧
      TagDensityCell (H:=J) e K M ∧
      IntegrableOn (fun x=>|d x-e x|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e x|)≤A*innerRawError Z L κ δ
  outerCell:∀ m p,dist p (nucleus m)≤coreRadius Z ε→
    innerRadius Z≤dist p (nucleus m)→
      let ℓ:=dist p (nucleus m)
      let d:=scaledDensity rho p (outerScale Z ℓ)
      let e:=scaledDensity (model m) p (outerScale Z ℓ) 0
      c≤e ∧ e≤spectralCellCoeff K ∧
      PhysicalUncutCaccioppoliCell (V:=V) μ (ι:=ι) (ηn:=ηn) d K 1 ∧
      IntegrableOn (fun x=>|d x-e|) (ball (0:Space) 1) ∧
      (∫ x in ball (0:Space) 1,|d x-e|)≤A*outerError Z ℓ δ

theorem tag_inputs_from_uncut_caccioppoli {ν:Type*}
    (rho:Space→ℝ)(model:ν→Space→ℝ)(nucleus:ν→Space)
    {Z ε κ δ c K A:ℝ}
    (data:GrowingCoreUncutCaccioppoliInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn) rho model nucleus Z ε κ δ c K A) :
    GrowingCoreTagInputs (H:=Lp V 2 μ) (J:=J) rho model nucleus Z ε κ δ c K A :=by
  constructor
  · intro m p hp hi
    obtain ⟨hlo,hρ,hm,hI,hErr⟩:=data.innerCell m p hp hi
    exact ⟨hlo,tag_density_cell_from_hardy_force μ _ (physical_force_cell_from_caccioppoli μ _ (physical_caccioppoli_cell_from_uncut μ _ hρ)),hm,hI,hErr⟩
  · intro m p hp hi
    obtain ⟨hlo,hup,hρ,hI,hErr⟩:=data.outerCell m p hp hi
    exact ⟨hlo,hup,tag_density_cell_from_hardy_force μ _ (physical_force_cell_from_caccioppoli μ _ (physical_caccioppoli_cell_from_uncut μ _ hρ)),hI,hErr⟩

theorem actual_growing_core_strong_scott_relative_uncut_caccioppoli {ν:Type*}
    (rho:Space→ℝ)(model:ν→Space→ℝ)(nucleus:ν→Space)
    {Z ε κ δ c K A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreUncutCaccioppoliInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn) rho model nucleus Z ε κ δ c K A):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→
      |rho p/model m p-1|≤comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε) :=
  actual_growing_core_strong_scott_relative_tag rho model nucleus hZ hε hκ hδ hc hK hA
    (tag_inputs_from_uncut_caccioppoli μ rho model nucleus data)

theorem actual_growing_core_positive_relative_uncut_caccioppoli {ν:Type*}
    (rho:Space→ℝ)(model:ν→Space→ℝ)(nucleus:ν→Space)
    {Z ε κ δ c K A:ℝ}(hZ:1≤Z)(hε:0<ε)(hκ:κ≤(1:ℝ)/100)(hδ:0≤δ)
    (hc:0<c)(hK:0<K)(hA:0<A)
    (data:GrowingCoreUncutCaccioppoliInputs (V:=V) (J:=J) μ (ι:=ι) (ηn:=ηn) rho model nucleus Z ε κ δ c K A)
    (hsmall:comparisonCoeff (2*spectralCellCoeff K/c) (A/c)*Z^(-finalExponent ε)<1):
    ∀ m p,dist p (nucleus m)≤coreRadius Z ε→0<rho p :=
  actual_growing_core_positive_relative_tag rho model nucleus hZ hε hκ hδ hc hK hA
    (tag_inputs_from_uncut_caccioppoli μ rho model nucleus data) hsmall



end
end ScottFourier
#print axioms ScottFourier.physical_caccioppoli_cell_from_uncut
#print axioms ScottFourier.actual_growing_core_strong_scott_relative_uncut_caccioppoli
#print axioms ScottFourier.actual_growing_core_positive_relative_uncut_caccioppoli
