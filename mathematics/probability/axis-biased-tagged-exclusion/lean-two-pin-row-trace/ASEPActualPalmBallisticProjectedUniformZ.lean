import ASEPActualPalmBallisticProjectedAZControl
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmBallisticProjectedUniformZ (T q α ρ c γ B:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:4≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hB:0≤B)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4)):
    ∃ Cstar:ℝ,0≤Cstar∧∀(lam:ℝ)(hlam:0<lam)(m:ℕ)(δ:ℝ)(f:GlobalCloudL2×GlobalCloudL2)
      (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure)(hGap:f.1∈actualPalmFiniteFourierGapSubmodule m δ)
      (source:GlobalCloudL2),
      (∀g∈actualPalmFiniteFourierGapSubmodule m δ,(lam:ℂ)*inner ℂ g f.1-inner ℂ g f.2=inner ℂ g source)→
      (∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
        ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))→
      let v:=actualPalmTaggedVelocity p
      let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
      let x:=fun n:ℕ=>(n:ℝ)+1
      let t:=fun n=>T*x n
      let w:=fun n=>(x n)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
      let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
      Z≤ENNReal.ofReal Cstar:=by
  let v:=actualPalmTaggedVelocity p
  let C:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
  let G:=(Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2
  let K:=9216000*ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
  let J:=ENNReal.ofReal (adjointGlobalDegreeConstant α (|ρ| *(∑j:Fin 2,|v j|)))
  let d:ℂ:=Real.sqrt (ρ*(1-ρ))
  let R:=actualBallisticAdjacentRegularConstant ρ α p
  let s:ℝ:=(actualBallisticDriftBound ρ v)^α
  let M:=500/min ((p 0+p 1)/8) ((p 2+p 3)/8)
  let L:ℝ:=(324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*M
  let N:=actualBallisticSameDegreeRemainderConstant ρ α p+2*R+‖d/(ρ:ℂ)‖*Real.sqrt J.toReal
  let k:=‖d/(ρ:ℂ)‖*Real.sqrt K.toReal
  let eps:=1/(4*(k+1)^2)
  let P:=(B+(1+‖(v 1:ℂ)/2‖*L)*B)*s+N*Real.sqrt (M*B^2)
  let Q:=C.toReal^2/(4*eps)*((1+M/4)*B^2)+G*(M*B^2)
  have hM:0≤M:=by unfold M;positivity
  have hL:0≤L:=by unfold L;positivity
  have hk:0≤k:=by unfold k;positivity
  have hN:0≤N:=by unfold N R actualBallisticSameDegreeRemainderConstant actualBallisticAdjacentRegularConstant;positivity
  have hs:0≤s:=by unfold s;apply Real.rpow_nonneg;exact le_trans zero_le_one (le_max_left _ _)
  have heps:0<eps∧4*k^2*eps≤1:=actualBallisticAbsorptionEps k hk
  have hP:0≤P:=by unfold P;positivity
  have hQ:0≤Q:=by unfold Q G;have :=heps.1;positivity
  refine ⟨4*(P^2+k^2*Q),by positivity,?_⟩
  intro lam hlam m δ f hf hGap source hEq hDual v' u x t w ht Z
  have hfG:=actualPalmDegreeGraphClosedSubset ρ p m hf
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hfG (fun _=>8)).2
  let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
  let A:=∑'k:ℕ,actualDegreeBallisticA (k+1) (by omega) lam (ballisticDegreeRadius c γ (k+1)) (u (k+1))
  have hAZ:=actualPalmBallisticProjectedAZControl lam T q α ρ B hlam hT hα (by linarith) hB hρ hρ1 p hp hpos hx hy m δ f hf hGap source hEq hDual (ballisticDegreeRadius c γ)
  have hE:E.toReal≤M*B^2:=hAZ.2.2.1
  have hA:A.toReal≤(1+M/4)*B^2:=hAZ.2.2.2.2
  have hF:actualPalmGraphEnergy f≤B^2:=by
    have h0:0≤lam*‖f.1‖^2:=by positivity
    linarith [hAZ.1]
  have hFroot:Real.sqrt (actualPalmGraphEnergy f)≤B:=(Real.sqrt_le_sqrt hF).trans_eq (Real.sqrt_sq hB)
  have h:=actualPalmBallisticProjectedWholeInequality lam T q α ρ c γ eps hlam hT hα hα1 hq hc hγ hγ1 heps.1 hρ hρ1 p hp hpos hx hy m δ B hB f hf hGap source hEq hDual hTC
  change Z.toReal≤(B+(1+‖(v 1:ℂ)/2‖*L)*Real.sqrt (actualPalmGraphEnergy f))*s*Real.sqrt Z.toReal+
    N*Real.sqrt (E.toReal*Z.toReal)+k*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal) at h
  have h1:(B+(1+‖(v 1:ℂ)/2‖*L)*Real.sqrt (actualPalmGraphEnergy f))*s*Real.sqrt Z.toReal≤
      (B+(1+‖(v 1:ℂ)/2‖*L)*B)*s*Real.sqrt Z.toReal:=by
    gcongr
  have h2:N*Real.sqrt (E.toReal*Z.toReal)≤N*Real.sqrt (M*B^2)*Real.sqrt Z.toReal:=by
    rw [mul_assoc,←Real.sqrt_mul (by positivity:0≤M*B^2)]
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hE ENNReal.toReal_nonneg)) hN
  have h3:k*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal)≤k*Real.sqrt ((eps*Z.toReal+Q)*Z.toReal):=by
    apply mul_le_mul_of_nonneg_left _ hk
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    unfold Q
    have hC:0≤C.toReal^2/(4*eps):=by have :=heps.1;positivity
    have hG:0≤G:=by unfold G;positivity
    linarith [mul_le_mul_of_nonneg_left hA hC,mul_le_mul_of_nonneg_left hE hG]
  have hFinal:Z.toReal≤P*Real.sqrt Z.toReal+k*Real.sqrt ((eps*Z.toReal+Q)*Z.toReal):=
    (h.trans (add_le_add (add_le_add h1 h2) h3)).trans_eq (by unfold P;ring)
  have hAbs:=actualBallisticRealAbsorption Z.toReal P k eps Q ENNReal.toReal_nonneg hP hk heps.1.le hQ heps.2 hFinal
  rw [←ENNReal.ofReal_toReal hZ]
  exact ENNReal.ofReal_le_ofReal hAbs

#print axioms actualPalmBallisticProjectedUniformZ
end
end ASEPTwoPin
