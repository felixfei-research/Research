import ASEPActualPalmBallisticTestContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualBallisticDegreeZFinite (n:ℕ) (hn:0<n) (lam t w α ρ δ:ℝ) (hlam:0<lam) (ht:1≤t)
    (hα:0≤α) (v:Fin 2→ℝ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    actualDegreeBallisticZ n hn lam t w α ρ δ hlam ht v u≠⊤:=by
  exact ne_top_of_le_ne_top (by finiteness) ((actualBallisticDegreeZLeFull n hn lam t w α ρ δ hlam ht hα v u).trans
    (actualBallisticFullZPositiveMassBound n hn lam t w α ρ hlam ht hα v u hu))

theorem actualBallisticDegreeZRestrictedTendsto (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t)
    (hα:0≤α) (v:Fin 2→ℝ) (F:ℕ→GlobalCloudL2) (f:GlobalCloudL2) (hF:Tendsto F atTop (𝓝 f)):
    Tendsto (fun m=>actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v (actualCloudDegreeLpRestriction (F m) n)) atTop
      (𝓝 (actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v (actualCloudDegreeLpRestriction f n))):=by
  let R:=fun u:GlobalCloudL2=>actualCloudDegreeLpRestriction u n
  have hR:Continuous R:=by
    exact continuous_subtype_val.comp (actualCloudDegreeLpRestrictionCLM n n le_rfl).continuous
  have hZ:Continuous (fun u:GlobalCloudL2=>(actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v (R u)).toReal):=
    (actualBallisticTestDegreeZRealContinuous n hn lam t w α ρ hlam ht hα v).comp hR
  have hh:=ENNReal.tendsto_ofReal ((hZ.tendsto f).comp hF)
  have he(u:GlobalCloudL2):ENNReal.ofReal (actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v (R u)).toReal=
      actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v (R u):=
    ENNReal.ofReal_toReal (actualBallisticDegreeZFinite n hn lam t w α ρ 8 hlam ht hα v _ (actualCloudDegreeLpHomogeneous u n))
  simpa only [Function.comp_apply,he] using hh

theorem actualPalmBallisticFullResolventUniformZ (T q α ρ c γ B:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:4≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hB:0≤B)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4)):
    ∃ Cstar:ℝ,0≤Cstar∧∀(lam:ℝ)(hlam:0<lam)(source:GlobalCloudL2),
      (∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
        ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))→
      let f:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam source
      let v:=actualPalmTaggedVelocity p
      let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
      let x:=fun n:ℕ=>(n:ℝ)+1
      let t:=fun n=>T*x n
      let w:=fun n=>(x n)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
      let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
      Z≤ENNReal.ofReal Cstar:=by
  obtain ⟨C,hC,h⟩:=actualPalmBallisticDegreeOnlyUniformZ T q α ρ c γ B hT hα hα1 hq hc hγ hγ1 hB hρ hρ1 p hp hpos hx hy hTC
  refine ⟨C,hC,?_⟩
  intro lam hlam source hDual f v u x t w ht Z
  let F:=fun m:ℕ=>(actualPalmDegreeGalerkinPair ρ hρ hρ1 p hp hpos m lam hlam source)
  have hF:Tendsto (fun m=>(F m).1) atTop (𝓝 f.1):=actualPalmDegreeGalerkinStrongLimit ρ hρ hρ1 p hp hpos lam hlam source
  let z:=fun k (g:GlobalCloudL2)=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (actualCloudDegreeLpRestriction g (k+1))
  have hZ(m:ℕ):(∑'k:ℕ,z k (F m).1)≤ENNReal.ofReal C:=by
    obtain ⟨hm,hM,hEq⟩:=actualPalmDegreeGalerkinPairSpec ρ hρ hρ1 p hp hpos m lam hlam source
    exact h lam hlam m (F m) hm hM source hEq hDual
  change (∑'k:ℕ,z k f.1)≤_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have hlim:∀k∈S,Tendsto (fun m=>z k (F m).1) atTop (𝓝 (z k f.1)):=by
    intro k hk
    exact actualBallisticDegreeZRestrictedTendsto (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v _ _ hF
  apply le_of_tendsto (tendsto_finset_sum S hlim)
  exact Filter.Eventually.of_forall (fun m=>(ENNReal.sum_le_tsum S).trans (hZ m))

#print axioms actualBallisticDegreeZFinite
#print axioms actualBallisticDegreeZRestrictedTendsto
#print axioms actualPalmBallisticFullResolventUniformZ
end
end ASEPTwoPin
