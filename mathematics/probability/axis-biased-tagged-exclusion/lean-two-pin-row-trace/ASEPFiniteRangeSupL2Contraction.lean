import ASEPFiniteRangeFinitePoissonJensen
import ASEPActualPalmSupL2Contraction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeSupL2Contraction (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    ‖actualPalmSupClosureL2Map ρ hρ hρ1 (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F)‖≤
      ‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖:=by
  let T:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht
  let G:=T (actualPalmSupNormSquare F)-actualPalmSupNormSquare (T F)
  have hpG:∀η,0≤((G:ActualPalmBoundedObservable) η).re:=by
    intro η
    change 0≤(((T (actualPalmSupNormSquare F):ActualPalmBoundedObservable) η)-
      ((‖(T F:ActualPalmBoundedObservable) η‖^2:ℝ):ℂ)).re
    rw [Complex.sub_re,Complex.ofReal_re]
    exact sub_nonneg.mpr (asepFiniteRangeInfiniteSupPoissonJensen ρ hρ hρ1 D p hp t ht F η)
  have h:=actualPalmSupMeanPositive ρ hρ hρ1 G hpG
  unfold G at h
  rw [map_sub,Complex.sub_re,asepFiniteRangeSupMeanInvariant ρ hρ hρ1 D hD p hp t ht (actualPalmSupNormSquare F),
    actualPalmSupMeanNormSquare,actualPalmSupMeanNormSquare] at h
  change ‖actualPalmSupClosureL2Map ρ hρ hρ1 (T F)‖≤_
  nlinarith [norm_nonneg (actualPalmSupClosureL2Map ρ hρ hρ1 (T F)),norm_nonneg (actualPalmSupClosureL2Map ρ hρ hρ1 F)]

#print axioms asepFiniteRangeSupL2Contraction
end
end ASEPTwoPin
