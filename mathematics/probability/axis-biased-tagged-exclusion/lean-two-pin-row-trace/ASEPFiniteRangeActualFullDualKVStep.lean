import ASEPFiniteRangeActualFullDualResolventIdentity
import ASEPFiniteRangeNearestBaseFullDualKV
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualFullDualKVStep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p q r t:Site→ℝ)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hr:∀i,0≤r i) (ht:∀i,0≤t i)
    (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈D,q i) (hrpos:0<∑i∈D,r i) (htpos:0<∑i∈D,t i)
    (hD':∀z∈D.image (fun z=>-z),z≠0)
    (hqpos':0<∑i∈D.image (fun z=>-z),q (-i)) (hrpos':0<∑i∈D.image (fun z=>-z),r (-i))
    (S:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos≃L[ℂ]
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
    (δ:ℝ) (hRate:t=fun z=>p z+δ*(q z-r z)) (hδ:‖(δ:ℂ)‖*2*‖B‖<1)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (A₀:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
      (GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos))
    (hA₀:‖A₀‖≤2) (hmass:∀b,(A₀ b).1=0)
    (hlim:∀b,Tendsto (fun n=>asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n) b) atTop (𝓝 (A₀ b)))
    (c:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos):
    ∃v:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos,
      Tendsto (fun n=>asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD t ht htpos hD' htpos' (lam n) (hlam n) c) atTop (𝓝 (0,v)):=by
  let E:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos
  let F:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos
  haveI:CompleteSpace E:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI:CompleteSpace F:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let b:E:=S.symm.toContinuousLinearMap.adjoint c
  have hsource:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ c.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g)=
      inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
    intro g
    change inner ℂ c (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD t ht htpos g)=
      inner ℂ (S.symm.toContinuousLinearMap.adjoint c) (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos g)
    rw [ContinuousLinearMap.adjoint_inner_left]
    have he:S.symm (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos g)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD t ht htpos g:=by rw [←hS,S.symm_apply_apply]
    exact congrArg (inner ℂ c) he.symm
  let P(n:ℕ):=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n)
  let T(n:ℕ):=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD t ht htpos hD' htpos' (lam n) (hlam n)
  let x(n:ℕ):GlobalCloudL2×E:=((T n c).1,S (T n c).2)
  let K(n:ℕ):=(δ:ℂ) • (P n).comp (B.comp (ContinuousLinearMap.snd ℂ GlobalCloudL2 E))
  let K₀:=(δ:ℂ) • A₀.comp (B.comp (ContinuousLinearMap.snd ℂ GlobalCloudL2 E))
  have hK:∀ᶠn in atTop,‖K n‖≤‖(δ:ℂ)‖*2*‖B‖:=Eventually.of_forall fun n=>
    asepScaledPerturbationNormBound (P n) B (δ:ℂ) 2 (by norm_num)
      (asepFiniteRangeActualFullEnergyDualResolventBound ρ hρ hρ1 D hD p hp hpos hD' hpos' (lam n) (hlam n))
  have hK₀:‖K₀‖<1:=(asepScaledPerturbationNormBound A₀ B (δ:ℂ) 2 (by norm_num) hA₀).trans_lt hδ
  have hmodel:∀ᶠn in atTop,x n=P n b+K n (x n):=Eventually.of_forall fun n=>
    asepFiniteRangeActualFullDualResolventIdentity ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos
      hD' hqpos' hrpos' S.toContinuousLinearMap hS B hB hpos' htpos' δ hRate (lam n) (hlam n) b c hsource
  have hKlim:∀z,Tendsto (fun n=>K n z) atTop (𝓝 (K₀ z)):=fun z=>(hlim (B z.2)).const_smul (δ:ℂ)
  obtain ⟨z,hz,hzlim⟩:=asepNeumannStrongFixedPointFamily atTop K K₀ (fun n=>P n b) x (A₀ b) _ hδ hK₀ hK hmodel (hlim b) hKlim
  have hz0:z.1=0:=by
    have H:=congrArg Prod.fst hz
    change z.1=(A₀ b).1+(δ:ℂ) • (A₀ (B z.2)).1 at H
    simpa [hmass] using H
  let J:GlobalCloudL2×E→GlobalCloudL2×F:=fun z=>(z.1,S.symm z.2)
  have hJ:Continuous J:=continuous_fst.prodMk (S.symm.continuous.comp continuous_snd)
  refine ⟨S.symm z.2,?_⟩
  have H: Tendsto (fun n=>J (x n)) atTop (𝓝 (J z)):=(hJ.tendsto z).comp hzlim
  have he:J z=(0,S.symm z.2):=Prod.ext hz0 rfl
  rw [he] at H
  apply H.congr'
  exact Eventually.of_forall fun n=>by
    change ((T n c).1,S.symm (S (T n c).2))=T n c
    rw [S.symm_apply_apply]

#print axioms asepFiniteRangeActualFullDualKVStep
end
end ASEPTwoPin
