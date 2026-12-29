import ASEPFiniteRangeRealGraphDualProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeSymmetricSupportImage (D:Finset Site) (hSym:∀z,-z∈D↔z∈D):
    D.image (fun z=>-z)=D:=by
  ext z
  constructor
  · intro hz; obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz; exact (hSym x).2 hx
  · intro hz; exact Finset.mem_image.mpr ⟨-z,(hSym z).2 hz,neg_neg z⟩

theorem asepFiniteRangeSymmetricRateReflect (p:Site→ℝ):
    (fun z=>asepFiniteRangeSymmetricRate p (-z))=asepFiniteRangeSymmetricRate p:=by
  funext z
  unfold asepFiniteRangeSymmetricRate
  rw [neg_neg]
  ring

theorem asepFiniteRangeSelfAdjointCoreDualExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (s:Site→ℝ) (hs:∀i,0≤s i) (hspos:0<∑i∈D,s i) (hR:∀z,s (-z)=s z)
    (u v:asepFiniteRangeCommonCylinderCore):
    inner ℂ (-(2:ℂ) • asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD s hs hspos u) v.1=
      inner ℂ (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD s hs hspos u)
        (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD s hs hspos v):=by
  let E:=D.image (fun z=>-z)
  have he:E=D:=asepFiniteRangeSymmetricSupportImage D hSym
  have heR:(fun z=>s (-z))=s:=funext hR
  let hE:∀z∈E,z≠0:=fun z hz=>by rw [he] at hz;exact hD z hz
  let hposE:0<∑i∈E,s (-i):=by rw [he];simp_rw [hR];exact hspos
  have H:=asepFiniteRangeCommonCylinderDualSourceExact ρ hρ hρ1 D hD s hs hspos hE hposE u v
  have hEq:asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 E hE (fun z=>s (-z)) (fun z=>hs _) hposE=
      asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD s hs hspos:=by
    simp [he,heR]
  change inner ℂ (-(asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD s hs hspos u+
      asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 E hE (fun z=>s (-z)) (fun z=>hs _) hposE u)) v.1=_ at H
  rw [hEq] at H
  simpa only [two_smul,neg_smul] using H

theorem asepFiniteRangeSymmetricDualImageDense (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (hf:actualPalmRealLp f=f) (C:ℝ)
    (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a) (ε:ℝ) (hε:0<ε):
    ∃V:Finset Site,∃g:Finset Site→ℂ,∃hg:∀B,¬B⊆V→g B=0,
      (∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)∧
      ∀a:GlobalCloudL2×GlobalCloudL2,a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure→
        ‖inner ℂ a.1 (f+asepFiniteRangeCylinderGeneratorLp ρ D (asepFiniteRangeSymmetricRate p) V g hg)‖^2≤ε^2*actualPalmGraphEnergy a:=by
  let s:=asepFiniteRangeSymmetricRate p
  have hs:∀i,0≤s i:=asepFiniteRangeSymmetricRateNonneg p hp
  have hspos:0<∑i∈D,s i:=by unfold s;rw [asepFiniteRangeSymmetricRateSum D hSym];exact hpos
  let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD s hs hspos
  let T:=asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD s hs hspos
  let L:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD s hs hspos
  have hBound(g:asepFiniteRangeCommonCylinderCore):‖inner ℂ f g.1‖≤|C| *‖G g‖:=by
    let a:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD s hs hspos g
    have hh:=hC a.1 a.2
    change ‖inner ℂ a.1.1 f‖^2≤_ at hh
    rw [show a.1.1=g.1 from asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 D hD s hs hspos g] at hh
    have hG:=asepFiniteRangeCommonCylinderGradientEnergy ρ hρ hρ1 D hD s hs hspos g
    change ‖G g‖^2=2*actualPalmGraphEnergy a.1 at hG
    have hE:0≤actualPalmGraphEnergy a.1:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD s hs hspos _ a.2)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,sq_abs,hG,norm_inner_symm]
    nlinarith [mul_nonneg (sq_nonneg C) hE]
  obtain ⟨b,_,hb⟩:=asepFiniteRangeActualL2SourceRiesz ρ hρ hρ1 D hD s hs hspos f (|C|) (abs_nonneg _) hBound
  have hd:=asepFiniteRangeCommonCylinderEnergyLiftDense ρ hρ hρ1 D hD s hs hspos ((2:ℂ) • b)
  obtain ⟨z,hz,hclose⟩:=Metric.mem_closure_iff.mp hd (ε/2) (by positivity)
  obtain ⟨u,rfl⟩:=hz
  obtain ⟨V,hg⟩:=u.2
  let g:Finset Site→ℂ:=u.1
  have hL:L u=asepFiniteRangeCylinderGeneratorLp ρ D s V g hg:=asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD s hs hspos u V hg
  let w:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD s hs hspos:=b-(1/2:ℂ) • T u
  have hsmall:‖w‖≤ε/4:=by
    have H:‖(2:ℂ) • b-T u‖<ε/2:=by
      change dist ((2:ℂ) • b) (T u)<ε/2 at hclose
      rw [dist_eq_norm] at hclose
      exact hclose
    have heq:(2:ℂ) • w=(2:ℂ) • b-T u:=by unfold w;module
    rw [←heq,norm_smul] at H
    norm_num at H
    change 2*‖w‖<ε/2 at H
    linarith
  have hpair(v:asepFiniteRangeCommonCylinderCore):inner ℂ (f+L u) v.1=inner ℂ w.1 (G v):=by
    have H:=asepFiniteRangeSelfAdjointCoreDualExact ρ hρ hρ1 D hD hSym s hs hspos (fun z=>congrFun (asepFiniteRangeSymmetricRateReflect p) z) u v
    change inner ℂ (-(2:ℂ) • L u) v.1=inner ℂ (T u).1 (G v) at H
    rw [inner_smul_left] at H
    simp only [map_neg,Complex.conj_ofNat] at H
    rw [inner_add_left,hb]
    change inner ℂ b.1 (G v)+inner ℂ (L u) v.1=inner ℂ (b.1-(1/2:ℂ) • (T u).1) (G v)
    rw [inner_sub_left,inner_smul_left]
    rw [←H]
    have hc:((starRingEnd ℂ) (1/2:ℂ))=(1/2:ℂ):=by rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]; exact Complex.conj_ofReal _
    rw [hc]
    ring
  have hdual(a:GlobalCloudL2×GlobalCloudL2)(ha:a∈(asepFiniteRangeCylinderGraph ρ D s).topologicalClosure):
      ‖inner ℂ a.1 (f+L u)‖^2≤(ε/2)^2*actualPalmGraphEnergy a:=by
    let A:(asepFiniteRangeCylinderGraph ρ D s).topologicalClosure:=⟨a,ha⟩
    let J:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD s hs hspos
    have H:=asepFiniteRangeActualEnergyDualGraphExtension ρ hρ hρ1 D hD s hs hspos (f+L u) w.1 hpair A
    change inner ℂ (f+L u) a.1=inner ℂ w.1 (J A) at H
    have hN:‖inner ℂ a.1 (f+L u)‖≤(ε/4)*‖J A‖:=by
      rw [norm_inner_symm,H]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    have hJ:‖J A‖^2=2*actualPalmGraphEnergy a:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD s hs hspos a ha
    have hE:0≤actualPalmGraphEnergy a:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD s hs hspos _ ha)
    have hN2:‖inner ℂ a.1 (f+L u)‖^2≤((ε/4)*‖J A‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hN
    rw [mul_pow,hJ] at hN2
    nlinarith [mul_nonneg (sq_nonneg ε) hE]
  let gg:=actualPalmRealCoeffMap∘g
  let hgg:=actualPalmCylinderRealCoeffSupport V g hg
  refine ⟨V,gg,hgg,?_,?_⟩
  · intro η;unfold gg;rw [actualPalmCylinderRealCoeffEval];rfl
  intro a ha
  have H:=asepFiniteRangeRealGraphDualBound D hD ρ hρ hρ1 s hs hspos (f+L u) (ε/2) hdual a ha
  have hAdd:actualPalmRealLp (f+L u)=actualPalmRealLp f+actualPalmRealLp (L u):=by
    apply lp.ext;funext B
    change actualPalmRealCoeffMap (f B+(L u) B)=actualPalmRealCoeffMap (f B)+actualPalmRealCoeffMap ((L u) B)
    simp [actualPalmRealCoeffMap,Complex.add_re]
  rw [hAdd,hf,hL,asepFiniteRangeRealLpCylinderGenerator D ρ hρ hρ1 s V g hg] at H
  change ‖inner ℂ a.1 (f+asepFiniteRangeCylinderGeneratorLp ρ D s V gg hgg)‖^2≤_ at H
  have hE:0≤actualPalmGraphEnergy a:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD s hs hspos _ ha)
  nlinarith [mul_nonneg (sq_nonneg ε) hE]

#print axioms asepFiniteRangeSelfAdjointCoreDualExact
#print axioms asepFiniteRangeSymmetricDualImageDense
end
end ASEPTwoPin
