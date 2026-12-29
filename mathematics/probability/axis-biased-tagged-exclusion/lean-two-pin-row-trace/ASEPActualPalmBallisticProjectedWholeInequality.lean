import ASEPActualPalmBallisticFiniteZExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualBallisticSqrtEnergyBound (s e z:ℝ) (hs:0≤s) (he:0≤e) (hz:0≤z) (h:e≤s^2*z):
    Real.sqrt e≤s*Real.sqrt z:=by
  have hh:=Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs] at hh
  exact hh

theorem actualPalmBallisticProjectedWholeInequality (lam T q α ρ c γ eps:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:4≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (heps:0<eps)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (m:ℕ) (δ B:ℝ) (hB:0≤B) (f:GlobalCloudL2×GlobalCloudL2)
    (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hGap:f.1∈actualPalmFiniteFourierGapSubmodule m δ)
    (source:GlobalCloudL2) (hEq:∀g∈actualPalmFiniteFourierGapSubmodule m δ,(lam:ℂ)*inner ℂ g f.1-inner ℂ g f.2=inner ℂ g source)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4)):
    let v:=actualPalmTaggedVelocity p
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    let A:=∑'k:ℕ,actualDegreeBallisticA (k+1) (by omega) lam (ballisticDegreeRadius c γ (k+1)) (u (k+1))
    let C:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
    let G:=(Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2
    let K:=9216000*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
    let J:=ENNReal.ofReal (adjointGlobalDegreeConstant α (|ρ| *(∑j:Fin 2,|v j|)))
    let d:ℂ:=Real.sqrt (ρ*(1-ρ))
    let R:=actualBallisticAdjacentRegularConstant ρ α p
    let s:ℝ:=(actualBallisticDriftBound ρ v)^α
    let L:ℝ:=(324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*
          (500/min ((p 0+p 1)/8) ((p 2+p 3)/8))
    Z.toReal≤(B+(1+‖(v 1:ℂ)/2‖*L)*Real.sqrt (actualPalmGraphEnergy f))*s*Real.sqrt Z.toReal+
      (actualBallisticSameDegreeRemainderConstant ρ α p+2*R+‖d/(ρ:ℂ)‖*Real.sqrt J.toReal)*Real.sqrt (E.toReal*Z.toReal)+
      ‖d/(ρ:ℂ)‖*Real.sqrt K.toReal*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal):=by
  intro v u x t w ht H Z E A C G K J d R s L
  let D:=Finset.range m
  let z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
  have hF:actualDegreeAtMost m f.1:=((actualPalmFiniteFourierGapSubmoduleMem m δ f.1).mp hGap).1
  have hfG:=actualPalmDegreeGraphClosedSubset ρ p m hf
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hfG (fun _=>8)).2
  have hZF:Z=∑k∈D,z k:=actualPalmBallisticFiniteDegreeZSum m lam T q α ρ hlam hT hα.le v f.1 hF
  have hZR:Z.toReal=∑k∈D,(z k).toReal:=by
    rw [hZF,ENNReal.toReal_sum]
    intro k hk
    exact ne_top_of_le_ne_top hZ (by change z k≤∑'j:ℕ,z j;exact ENNReal.le_tsum k)
  obtain ⟨g,hg,he,hGG,hGE,hId⟩:=actualPalmFourierGapBallisticProjectedIdentity D m δ (fun k hk=>by have :=Finset.mem_range.mp hk;omega)
    lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy hTC v f hf hGap source hEq
  have hgG:=actualPalmDegreeGraphClosedSubset ρ p m hg
  have h0:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos g hgG
  have hf0:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos f hfG
  have hm:ENNReal.ofReal (actualPalmGraphEnergy g)≤ENNReal.ofReal (s^2)*Z:=by
    change ENNReal.ofReal lam*ENNReal.ofReal (‖g.1‖^2)+ENNReal.ofReal (actualPalmGraphEnergy g)≤ENNReal.ofReal (s^2)*(∑k∈D,z k) at hGE
    rw [←hZF] at hGE
    exact (le_add_left (le_refl _)).trans hGE
  have hmr:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) hm
  rw [ENNReal.toReal_ofReal h0,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at hmr
  have hs:0≤s:=by unfold s;apply Real.rpow_nonneg;exact le_trans zero_le_one (le_max_left _ _)
  have hroot:=actualBallisticSqrtEnergyBound s (actualPalmGraphEnergy g) Z.toReal hs h0 ENNReal.toReal_nonneg hmr
  have hSource:‖inner ℂ g.1 source‖≤B*s*Real.sqrt Z.toReal:=
    (hDual g hgG).trans ((mul_le_mul_of_nonneg_left hroot hB).trans_eq (by ring))
  have hSym0:=actualPalmGraphSymmetricPairSqBound ρ hρ hρ1 p hp hpos g f hgG hfG
  have hSym1:‖actualPalmGraphSymmetricPair g f‖≤Real.sqrt (actualPalmGraphEnergy f)*Real.sqrt (actualPalmGraphEnergy g):=by
    have hR:0≤Real.sqrt (actualPalmGraphEnergy f)*Real.sqrt (actualPalmGraphEnergy g):=by positivity
    have hSq:(Real.sqrt (actualPalmGraphEnergy f)*Real.sqrt (actualPalmGraphEnergy g))^2=
        actualPalmGraphEnergy g*actualPalmGraphEnergy f:=by rw [mul_pow,Real.sq_sqrt hf0,Real.sq_sqrt h0];ring
    nlinarith [sq_nonneg (‖actualPalmGraphSymmetricPair g f‖-Real.sqrt (actualPalmGraphEnergy f)*Real.sqrt (actualPalmGraphEnergy g))]
  have hSym:=hSym1.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))
  have hStrip0:=actualStripCycleTrueGraphSector ρ hρ hρ1 p hp hpos hx hy f g hfG hgG
  have hStrip:‖actualStripCyclePair ρ hρ.le hρ1.le g.1 f.1‖≤L*Real.sqrt (actualPalmGraphEnergy f)*(s*Real.sqrt Z.toReal):=by
    have hEf:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hfG
    have hEg:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy g hgG
    rw [actualStripCyclePairConj ρ hρ.le hρ1.le g.1 f.1 hEg.1 hEf.1,norm_neg,norm_star]
    change ‖actualStripCyclePair ρ hρ.le hρ1.le f.1 g.1‖≤L*Real.sqrt (actualPalmGraphEnergy f)*(s*Real.sqrt Z.toReal)
    change ‖actualStripCyclePair ρ hρ.le hρ1.le f.1 g.1‖≤L*Real.sqrt (actualPalmGraphEnergy f)*Real.sqrt (actualPalmGraphEnergy g) at hStrip0
    apply hStrip0.trans
    apply mul_le_mul_of_nonneg_left hroot
    unfold L;positivity
  have hR:=actualPalmBallisticWholeNonStripRemainderBound lam T q α ρ c γ eps hlam hT hα hα1 hq hc hγ hγ1 heps hρ hρ1 p hp hpos hx hy m g f hg hf hF he
  change (∑k∈D,(z k).toReal)=(inner ℂ g.1 source+actualPalmGraphSymmetricPair g f+actualPalmGraphSkewRemainderPair ρ v g f).re at hId
  rw [←hZR,actualPalmGraphRemainderNonStripExact ρ hρ hρ1 p g f] at hId
  have hRe:Z.toReal≤‖inner ℂ g.1 source‖+‖actualPalmGraphSymmetricPair g f‖+
      (‖actualPalmNonStripGraphPair ρ hρ hρ1 p g f‖+‖(v 1:ℂ)/2‖*‖actualStripCyclePair ρ hρ.le hρ1.le g.1 f.1‖):=by
    rw [hId]
    simp only [Complex.add_re]
    have h1:=Complex.re_le_norm (inner ℂ g.1 source)
    have h2:=Complex.re_le_norm (actualPalmGraphSymmetricPair g f)
    have h3:=Complex.re_le_norm (actualPalmNonStripGraphPair ρ hρ hρ1 p g f)
    have h4:=Complex.re_le_norm (((v 1:ℂ)/2)*actualStripCyclePair ρ hρ.le hρ1.le g.1 f.1)
    rw [norm_mul] at h4
    linarith
  exact (hRe.trans (add_le_add (add_le_add hSource hSym) (add_le_add hR (mul_le_mul_of_nonneg_left hStrip (norm_nonneg _))))).trans_eq (by ring)

#print axioms actualBallisticSqrtEnergyBound
#print axioms actualPalmBallisticProjectedWholeInequality
end
end ASEPTwoPin

