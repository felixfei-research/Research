import ASEPActualPalmTrueEnergyHilbertCompletion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualLpClosedSubmoduleWeakLimit {ι:Type*} (K:Submodule ℂ (lp (fun _:ι=>ℂ) 2))
    (hK:IsClosed (K:Set (lp (fun _:ι=>ℂ) 2))) (F:ℕ→lp (fun _:ι=>ℂ) 2) (u:lp (fun _:ι=>ℂ) 2)
    (hF:∀n,F n∈K) (hu:∀v:lp (fun _:ι=>ℂ) 2,Tendsto (fun n=>inner ℂ v (F n)) atTop (𝓝 (inner ℂ v u))):u∈K:=by
  haveI:CompleteSpace K:=hK.completeSpace_coe
  rw [←K.orthogonal_orthogonal]
  apply (Submodule.mem_orthogonal Kᗮ u).mpr
  intro v hv
  have he:∀n:ℕ,inner ℂ v (F n)=0:=by
    intro n
    rw [←inner_conj_symm]
    rw [( (Submodule.mem_orthogonal K v).mp hv) _ (hF n),map_zero]
  exact tendsto_nhds_unique (hu v) (tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(he n).symm)))

theorem actualPalmFullResolventTrueEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam B:ℝ) (hlam:0<lam) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g)):
    let f:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam hlam source
    lam*‖f.1‖^2+actualPalmGraphEnergy f≤B^2:=by
  intro f
  have hf:=(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam source).1
  have h:=congrArg (fun u:GlobalCloudL2=>inner ℂ f.1 u) (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam hlam source).2
  change inner ℂ f.1 ((lam:ℂ) • f.1-f.2)=inner ℂ f.1 source at h
  rw [inner_sub_right,inner_smul_right] at h
  exact actualPalmProjectedDualEnergyControl lam B hlam hB f source (actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos f hf) h (hDual f hf)

theorem actualPalmFullResolventTrueEnergyWeakSubsequence (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g)):
    let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
    let hf:=fun n=>(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
    let G:=fun n=>actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f n) (hf n)
    ∃ u:ActualPalmArrowL2, u∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos∧
      ∃ φ:ℕ→ℕ,StrictMono φ∧‖u‖≤Real.sqrt 2*B∧
        ∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (G (φ n))) atTop (𝓝 (inner ℂ v u)):=by
  intro f hf G
  have hG:∀n,‖G n‖≤Real.sqrt 2*B:=by
    intro n
    have hh:=actualPalmFullResolventTrueEnergyBound ρ hρ hρ1 p hp hpos (lam n) B (hlam n) hB source hDual
    have he:0≤lam n*‖(f n).1‖^2:=by have :=hlam n;positivity
    have hE:actualPalmGraphEnergy (f n)≤B^2:=by change lam n*‖(f n).1‖^2+actualPalmGraphEnergy (f n)≤B^2 at hh;linarith
    have hN:‖G n‖^2=2*actualPalmGraphEnergy (f n):=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos (f n) (hf n)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hN,mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    linarith
  obtain ⟨u,φ,hφ,hu,hlim⟩:=actualLpBoundedWeakSubsequence G (Real.sqrt 2*B) (by positivity) hG
  refine ⟨u,?_,φ,hφ,hu,hlim⟩
  exact actualLpClosedSubmoduleWeakLimit _ (Submodule.isClosed_topologicalClosure _) (fun n=>G (φ n)) u
    (fun n=>actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos (f (φ n)) (hf (φ n))) hlim

#print axioms actualLpClosedSubmoduleWeakLimit
#print axioms actualPalmFullResolventTrueEnergyBound
#print axioms actualPalmFullResolventTrueEnergyWeakSubsequence
end
end ASEPTwoPin
