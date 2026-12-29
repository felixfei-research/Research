import ASEPActualPalmRightRegularization
import ASEPActualPalmRationalLeftLimits
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRightCoordinateLeftLocallyConstant (a:ActualPalmRealTimePath) (x:Site) (t:ℝ)
    (hfinite:∀N:ℕ,(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤):
    ∃u:ℝ,u<t∧∃b:Bool,∀v:ℝ,u<v→v<t→actualPalmRightValue a v x=b:=by
  obtain ⟨u,hut,b,hb⟩:=actualPalmRationalLeftEventuallyConst a x t hfinite
  exact ⟨u,hut,b,fun v huv hvt=>actualPalmRightValueExact a v t x b hvt (fun q hvq hqt=>hb q (huv.trans hvq) hqt)⟩

theorem actualPalmRightPathRightContinuous (a:ActualPalmRealTimePath)
    (hfinite:∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤)
    (t:ℝ):
    Tendsto (fun v=>fun x:Site=>actualPalmRightValue a v x) (𝓝[≥] t) (𝓝 (fun x=>actualPalmRightValue a t x)):=by
  apply tendsto_pi_nhds.mpr
  intro x
  obtain ⟨u,htu,h⟩:=actualPalmRightCoordinateRightLocallyConstant a x t (fun N=>hfinite N x)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htu)] with v hv hv'
  exact (h v hv hv').symm

theorem actualPalmRightPathHasLeftLimit (a:ActualPalmRealTimePath)
    (hfinite:∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤)
    (t:ℝ):
    ∃L:ActualPalmConfig,Tendsto (fun v=>fun x:Site=>actualPalmRightValue a v x) (𝓝[<] t) (𝓝 L):=by
  have H:∀x:Site,∃u:ℝ,u<t∧∃b:Bool,∀v:ℝ,u<v→v<t→actualPalmRightValue a v x=b:=
    fun x=>actualPalmRightCoordinateLeftLocallyConstant a x t (fun N=>hfinite N x)
  choose u hu using H
  choose b hb using fun x=>(hu x).2
  refine ⟨b,tendsto_pi_nhds.mpr ?_⟩
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hu x).1)] with v hv hv'
  exact (hb x v hv' hv).symm

theorem actualPalmRightPathAERegular (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∀ᵐa ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,
      Tendsto (fun v=>fun x:Site=>actualPalmRightValue a v x) (𝓝[≥] t) (𝓝 (fun x=>actualPalmRightValue a t x))∧
      ∃L:ActualPalmConfig,Tendsto (fun v=>fun x:Site=>actualPalmRightValue a v x) (𝓝[<] t) (𝓝 L):=by
  filter_upwards [actualPalmRatVariationFiniteAE ρ hρ hρ1 p hp hpos] with a ha
  exact fun t=>⟨actualPalmRightPathRightContinuous a ha t,actualPalmRightPathHasLeftLimit a ha t⟩

#print axioms actualPalmRightCoordinateLeftLocallyConstant
#print axioms actualPalmRightPathRightContinuous
#print axioms actualPalmRightPathHasLeftLimit
#print axioms actualPalmRightPathAERegular
end
end ASEPTwoPin
