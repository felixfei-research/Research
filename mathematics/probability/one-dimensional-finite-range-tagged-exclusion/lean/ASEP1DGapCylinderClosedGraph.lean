import ASEP1DGenericBoundedL2Limit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineBounded_memLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:(ℤ→Bool)→ℝ) (hf:Measurable f) (C:ℝ) (hC:∀η,|f η|≤C):
    MemLp f 2 (palmMeasure ρ hρ hρ1):=MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hC η)
def lineBoundedToLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:(ℤ→Bool)→ℝ) (hf:Measurable f) (C:ℝ) (hC:∀η,|f η|≤C):LineL2 ρ hρ hρ1:=
  MemLp.toLp f (lineBounded_memLp ρ hρ hρ1 f hf C hC)
def gapClampCylinderVector (F:(ℤ→ℕ)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C) (N:ℕ):LineCylinderSpace:=
  ⟨fun η=>F (gapSequence (orderClamp N η)),hF.comp (gapSequence_measurable.comp (orderClamp_measurable _)),⟨C,fun η=>hC _⟩,(N:ℤ),by positivity,orderClamp_cylinder _ (F∘gapSequence)⟩
def orderGapGeneratorBoundConstant (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (V:Finset ℤ) (C:ℝ):ℝ:=
  (∑z∈S,p z)*(V.card*(2*(2*L+1).toNat):ℕ)*(2*C)
theorem gapCylinder_closedGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F) (hM:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C):
    (lineBoundedToLp ρ hρ hρ1 (F∘gapSequence) (hM.comp gapSequence_measurable) C (fun η=>hC _),
      lineBoundedToLp ρ hρ hρ1 (orderGapGenerator S p L V F) (orderGapGenerator_measurable S p L V F hM)
        (orderGapGeneratorBoundConstant S p L V C) (orderGapGenerator_bound S p hp L V F C hC))∈
      (lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure:=by
  let μ:=palmMeasure ρ hρ hρ1
  let X:=gapClampCylinderVector F hM C hC
  let J:=lineCylinderToLp ρ hρ hρ1
  let U:=lineGeneratorLinear false S hS p hp L hL hZ
  let G:=orderGapGenerator S p L V F
  let A:=orderGapGeneratorBoundConstant S p L V C
  let B:ℝ:=(∑z∈S,p z)*((2*V.card+3)*(2*L+1).toNat:ℕ)*(2*C)
  have he:∀n,(U (X n)).1=orderEnvGenerator S p (n:ℤ) L (X n).1:=by
    intro n
    exact lineGeneratorRaw_equalRadius false S p L _ (n:ℤ) (physicalCylinderRadius_spec (X n)).1 (by positivity) hZ _ (physicalCylinderRadius_spec (X n)).2 (orderClamp_cylinder _ (F∘gapSequence))
  have h1:∀ᵐη∂μ,∀ᶠn:ℕ in atTop,(X n).1 η=F (gapSequence η):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    exact gapCylinderClamp_eventual V F hF η ⟨hr,hl⟩
  have h2:∀ᵐη∂μ,∀ᶠn:ℕ in atTop,(U (X n)).1 η=G η:=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    simpa only [he] using gapClampGenerator_eventual S p L hL hZ V F hF η ⟨hr,hl⟩
  have hB:∀n η,|(U (X n)).1 η|≤B:=by
    intro n η;rw [he]
    exact orderGapClampGenerator_bound S p hp (n:ℤ) L (by positivity) hZ V F hF C hC η
  have hv:Tendsto (fun n=>J (X n)) atTop (𝓝 (lineBoundedToLp ρ hρ hρ1 (F∘gapSequence) (hM.comp gapSequence_measurable) C (fun η=>hC _))):=
    boundedRealLp_eventuallyLimit μ (fun n=>(X n).1) (F∘gapSequence) (fun n=>(X n).2.1) (hM.comp gapSequence_measurable) C C (fun n η=>hC _) (fun η=>hC _) h1
  have hu:Tendsto (fun n=>J (U (X n))) atTop (𝓝 (lineBoundedToLp ρ hρ hρ1 G (orderGapGenerator_measurable S p L V F hM) A (orderGapGenerator_bound S p hp L V F C hC))):=
    boundedRealLp_eventuallyLimit μ (fun n=>(U (X n)).1) G (fun n=>(U (X n)).2.1) (orderGapGenerator_measurable S p L V F hM) B A hB (orderGapGenerator_bound S p hp L V F C hC) h2
  apply mem_closure_iff_seq_limit.mpr
  exact ⟨fun n=>(J (X n),J (U (X n))),fun n=>⟨X n,rfl⟩,hv.prodMk_nhds hu⟩
#print axioms lineBounded_memLp
#print axioms gapClampCylinderVector
#print axioms gapCylinder_closedGraph
end
end ASEP1D
