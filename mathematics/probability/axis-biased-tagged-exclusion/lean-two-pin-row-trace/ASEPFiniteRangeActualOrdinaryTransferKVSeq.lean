import ASEPFiniteRangeStrongMovingSource
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem asepFiniteRangeActualOrdinaryTransferKVSeq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p q r t:Site→ℝ)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hr:∀i,0≤r i) (ht:∀i,0≤t i)
    (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈D,q i) (hrpos:0<∑i∈D,r i) (htpos:0<∑i∈D,t i)
    (hD':∀z∈D.image (fun z=>-z),z≠0)
    (hqpos':0<∑i∈D.image (fun z=>-z),q (-i)) (hrpos':0<∑i∈D.image (fun z=>-z),r (-i))
    (S:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos→L[ℂ]
       asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hS:∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD t ht htpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)
    (B:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
       asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hB:∀u v:asepFiniteRangeCommonCylinderCore,
      inner ℂ (B (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos u)).1
        (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos v)=
      inner ℂ ((asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos-
        asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos) u) v.1)
    (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (htpos':0<∑i∈D.image (fun z=>-z),t (-i))
    (hRate:p=fun z=>t z+(q z-r z)) (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (f g:GlobalCloudL2)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hb:∀u:asepFiniteRangeCommonCylinderCore,inner ℂ (f-g) u.1=
       inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos u))
    (w:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos)
    (hc:Tendsto (fun n=>let c:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD t ht htpos (lam n) (hlam n) g;
      (((Real.sqrt (lam n):ℂ) • c.1.1),asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos c)) atTop (𝓝 (0,w)))
    (A₀:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
        (GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos))
    (hmass:∀b,(A₀ b).1=0)
    (hlim:∀b,Tendsto (fun n=>asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n) b) atTop (𝓝 (A₀ b))):
    ∃u:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos,
      Tendsto (fun n=>let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos (lam n) (hlam n) f;
        (((Real.sqrt (lam n):ℂ) • a.1.1),asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos a)) atTop (𝓝 (0,u)):=by
  let c(n:ℕ):=(asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD t ht htpos (lam n) (hlam n)) g
  let G:=asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos
  let A(n:ℕ):=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n)
  have hGc:Tendsto (fun n=>G (c n)) atTop (𝓝 w):=continuous_snd.tendsto (0,w) |>.comp hc
  have HG:Tendsto (fun n=>S (G (c n))) atTop (𝓝 (S w)):=(S.continuous.tendsto _).comp hGc
  have HM:Tendsto (fun n=>((Real.sqrt (lam n):ℂ) • (c n).1.1:GlobalCloudL2)) atTop (𝓝 0):=continuous_fst.tendsto (0,w) |>.comp hc
  have Hb:Tendsto (fun n=>b+B (S (G (c n)))) atTop (𝓝 (b+B (S w))):=tendsto_const_nhds.add ((B.continuous.tendsto _).comp HG)
  have HA:=asepStrongMovingSource A A₀ 2 (by norm_num) (fun n=>asepFiniteRangeActualFullEnergyDualResolventBound ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n)) hlim _ _ Hb
  have H: Tendsto (fun n=>(((Real.sqrt (lam n):ℂ) • (c n).1.1),S (G (c n))) + A n (b+B (S (G (c n))))) atTop
      (𝓝 ((0,S w)+A₀ (b+B (S w)))):=(HM.prodMk_nhds HG).add HA
  have he:((0,S w)+A₀ (b+B (S w)))=(0,S w+(A₀ (b+B (S w))).2):=by
    apply Prod.ext
    · change 0+(A₀ (b+B (S w))).1=0
      rw [hmass,add_zero]
    · rfl
  rw [he] at H
  refine ⟨_,H.congr ?_⟩
  intro n
  exact (asepFiniteRangeActualOrdinaryDualSplit ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' S hS B hB hpos' htpos' hRate (lam n) (hlam n) f g b hb).symm

#print axioms asepFiniteRangeActualOrdinaryTransferKVSeq
end
end ASEPTwoPin
