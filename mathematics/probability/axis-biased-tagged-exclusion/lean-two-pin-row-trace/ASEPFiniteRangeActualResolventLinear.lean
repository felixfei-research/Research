import ASEPFiniteRangeActualDualSourceCore
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeActualResolventLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam):
    GlobalCloudL2→ₗ[ℂ] (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=
  (LinearEquiv.ofBijective ((actualPalmGraphResolventMap lam).toLinearMap.comp
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure.subtype) ⟨
      (actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam _
        (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos)).injective,
      fun f=>by
        obtain ⟨z,hz,he⟩:=asepFiniteRangeActualResolventOnto ρ hρ hρ1 D hD p hp hpos lam hlam f
        exact ⟨⟨z,hz⟩,he⟩⟩).symm.toLinearMap

theorem asepFiniteRangeActualResolventLinearExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam) (f:GlobalCloudL2):
    let z:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f
    (lam:ℂ) • z.1.1-z.1.2=f:=by
  let T:((asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)→ₗ[ℂ]GlobalCloudL2:=
    (actualPalmGraphResolventMap lam).toLinearMap.comp (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure.subtype
  have hT:Function.Bijective T:=⟨
      (actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam _
        (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos)).injective,
      fun f=>by
        obtain ⟨z,hz,he⟩:=asepFiniteRangeActualResolventOnto ρ hρ hρ1 D hD p hp hpos lam hlam f
        exact ⟨⟨z,hz⟩,he⟩⟩
  let e:=LinearEquiv.ofBijective T hT
  change e (e.symm f)=f
  exact e.apply_symm_apply f

def asepFiniteRangeGraphEnergyLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure→ₗ[ℂ] asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=
  LinearMap.codRestrict _ (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos)
    (fun a=>asepFiniteRangeTrueEnergyHilbertMem ρ hρ hρ1 D hD p hp hpos a.1 a.2)

def asepFiniteRangeActualScaledDualResolventLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam):
    asepFiniteRangeActualDualSourceCore ρ hρ hρ1 D hD p hp hpos→ₗ[ℂ]
      (GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos):=
  let A:=(asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam).comp
    (asepFiniteRangeActualDualSourceMap ρ hρ hρ1 D hD p hp hpos)
  (((Real.sqrt lam:ℂ) • ((LinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2).comp
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure.subtype)).prod
      (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos)).comp A

theorem asepFiniteRangeActualScaledDualResolventBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeActualDualSourceCore ρ hρ hρ1 D hD p hp hpos):
    ‖asepFiniteRangeActualScaledDualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam b‖≤2*‖b‖:=by
  let f:=asepFiniteRangeActualDualSourceMap ρ hρ hρ1 D hD p hp hpos b
  let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f
  let G:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
  have hh:=asepFiniteRangeActualPositiveMassDualBound ρ hρ hρ1 D hD p hp hpos f b.1.1 b.2.choose_spec lam hlam a
    (asepFiniteRangeActualResolventLinearExact ρ hρ hρ1 D hD p hp hpos lam hlam f)
  have he:‖G a‖^2=2*actualPalmGraphEnergy a.1:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos a.1 a.2
  have hE:0≤actualPalmGraphEnergy a.1:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos a.1 a.2)
  change max ‖(Real.sqrt lam:ℂ) • a.1.1‖ ‖G a‖≤2*‖b‖
  apply max_le
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [actualPalmMassScaledNormSq lam hlam.le]
    change _≤(2*‖b.1.1‖)^2
    nlinarith [sq_nonneg ‖b.1.1‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change _≤(2*‖b.1.1‖)^2
    nlinarith [mul_nonneg hlam.le (sq_nonneg ‖a.1.1‖)]

#print axioms asepFiniteRangeActualResolventLinear
#print axioms asepFiniteRangeActualResolventLinearExact
#print axioms asepFiniteRangeActualScaledDualResolventBound
end
end ASEPTwoPin
