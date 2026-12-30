import ASEP1DLabFieldMeshAdapted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labFieldRelativeAdapted (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (t:NNReal)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  limsup (fun n:ℕ=>labFieldRelativeMesh S q b i a t n) atTop
def labFieldCutoffAdapted (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (t:NNReal) (K:ℕ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),labFieldRelativeAdapted S q b i t a
def labFieldAdapted (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  limsup (fun K:ℕ=>labFieldCutoffAdapted S q t K a) atTop
theorem labFieldAdapted_measurable (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (labFieldAdapted S q t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  unfold labFieldAdapted
  apply Measurable.stronglyMeasurable
  exact Measurable.limsup fun K=>Finset.measurable_sum _ fun i hi=>Finset.measurable_sum _ fun b hb=>Measurable.limsup fun n=>labFieldRelativeMesh_adapted S q b i t n
theorem labFieldAdapted_exactAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,labFieldAdapted S q t a=labFieldJumpTotal S D q a 0 t:=by
  have H:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀b:ℤ,∀i:{z:Site//z∈embeddedSupport S},∀t:NNReal,
      ∀ᶠn:ℕ in atTop,labFieldRelativeMesh S q b i a t n=relativeArrowWeightedCount S b i a 0 t (labFieldWeight S q b i.val.1 a):=by
    rw [ae_all_iff];intro b;rw [ae_all_iff];intro i
    exact labFieldRelativeMesh_eventualAE S hS ρ hρ hρ1 p hp q b i
  filter_upwards [H,labFieldWeightedCountCutoff_eventuallyAE S hS ρ hρ hρ1 p hp D q hq] with a h hcut
  intro t
  have hrel:∀b i,labFieldRelativeAdapted S q b i t a=relativeArrowWeightedCount S b i a 0 t (labFieldWeight S q b i.val.1 a):=by
    intro b i
    unfold labFieldRelativeAdapted
    apply Tendsto.limsup_eq
    exact tendsto_const_nhds.congr' ((h b i t).mono fun n hn=>hn.symm)
  have hc:∀K,labFieldCutoffAdapted S q t K a=labFieldWeightedCountCutoff S q a 0 t K:=by
    intro K
    unfold labFieldCutoffAdapted labFieldWeightedCountCutoff
    simp_rw [hrel]
  unfold labFieldAdapted
  apply Tendsto.limsup_eq
  exact tendsto_const_nhds.congr' ((hcut 0 t).mono fun K hK=>((hc K).trans hK).symm)
#print axioms labFieldAdapted_measurable
#print axioms labFieldAdapted_exactAE
end
end ASEP1D
