import ASEPActualPalmBallisticAdjacentRemainderBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualFiniteHomogeneousTestFullPositiveRestriction (m k:ℕ) (H:ℕ→GlobalCloudL2)
    (hH:∀k B,B.card≠k+1→H k B=0) (hk:k<m):
    actualCloudDegreeLpRestriction (actualFiniteHomogeneousTestSum (Finset.range m) H) (k+1)=H k:=by
  rw [actualFiniteHomogeneousTestSumDegree _ H hH]
  rw [if_pos (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩)]
  simp

theorem actualPalmBallisticWholeNonStripRemainderBound (lam T q α ρ c γ eps:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:4≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (heps:0<eps)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (m:ℕ) (g f:GlobalCloudL2×GlobalCloudL2) (hg:g∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hF:actualDegreeAtMost m f.1):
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
    g.1=actualFiniteHomogeneousTestSum (Finset.range m) H→
    ‖actualPalmNonStripGraphPair ρ hρ hρ1 p g f‖≤
      (actualBallisticSameDegreeRemainderConstant ρ α p+2*R+‖d/(ρ:ℂ)‖*Real.sqrt J.toReal)*Real.sqrt (E.toReal*Z.toReal)+
      ‖d/(ρ:ℂ)‖*Real.sqrt K.toReal*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal):=by
  intro v u x t w ht H Z E A C G K J d R he
  have hH(k:ℕ):∀B,B.card≠k+1→H k B=0:=actualBallisticTestHomogeneous _ _ _ _ _ _ _ _ _ _ _ _
  have hG:actualDegreeAtMost m g.1:=by
    rw [he];exact actualFiniteHomogeneousTestSumDegreeAtMost _ _ hH m (fun k hk=>by have :=Finset.mem_range.mp hk;omega)
  have hGk:∀k<m,actualCloudDegreeLpRestriction g.1 (k+1)=H k:=by
    intro k hk;rw [he];exact actualFiniteHomogeneousTestFullPositiveRestriction m k H hH hk
  have h:=actualPalmWholeNonStripGraphRemainderExact ρ hρ hρ1 p hp hpos m (0,0) g f hg hf hG hF
  dsimp only at h
  have h1:(∑i∈Finset.range m,actualPalmSameDegreeNonStripRemainder ρ p (i+1) (u (i+1))
      (actualCloudDegreeLpRestriction g.1 (i+1)))=
      ∑i∈Finset.range m,actualPalmSameDegreeNonStripRemainder ρ p (i+1) (u (i+1)) (H i):=by
    apply Finset.sum_congr rfl;intro i hi;rw [hGk i (Finset.mem_range.mp hi)]
  have h2:(∑i∈Finset.range (m-1),(actualPalmAdjacentNonStripForm ρ p (0,0) (i+1) (u (i+1)) (actualCloudDegreeLpRestriction g.1 (i+2))-
      star (actualPalmAdjacentNonStripForm ρ p (0,0) (i+1) (actualCloudDegreeLpRestriction g.1 (i+1)) (u (i+2)))))=
      ∑i∈Finset.range (m-1),(actualPalmAdjacentNonStripForm ρ p (0,0) (i+1) (u (i+1)) (H (i+1))-
      star (actualPalmAdjacentNonStripForm ρ p (0,0) (i+1) (H i) (u (i+2)))):=by
    apply Finset.sum_congr rfl;intro i hi
    have hi':i+1<m:=by have :=Finset.mem_range.mp hi;omega
    rw [hGk (i+1) hi',hGk i (by omega)]
  change actualPalmNonStripGraphPair ρ hρ hρ1 p g f=_ at h
  rw [h,h1,h2]
  have hD:=actualPalmBallisticSameDegreeRemainderBound (Finset.range m) lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy f
    (actualPalmDegreeGraphClosedSubset ρ p m hf)
  have hA:=actualPalmBallisticAdjacentBothRemainderBound (Finset.range (m-1)) lam T q α ρ c γ eps hlam hT hα hα1 (by linarith) hc hγ hγ1 heps hρ hρ1 p hp hpos hx hy f
    (actualPalmDegreeGraphClosedSubset ρ p m hf)
  have hab:(‖∑i∈Finset.range (m-1),(actualPalmAdjacentNonStripForm ρ p (0,0) (i+1) (u (i+1)) (H (i+1))-
      star (actualPalmAdjacentNonStripForm ρ p (0,0) (i+1) (H i) (u (i+2))))‖)≤
      (2*R+‖d/(ρ:ℂ)‖*Real.sqrt J.toReal)*Real.sqrt (E.toReal*Z.toReal)+
      ‖d/(ρ:ℂ)‖*Real.sqrt K.toReal*Real.sqrt ((eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal+G*E.toReal)*Z.toReal):=by
    apply (norm_sum_le _ _).trans
    apply (actualBallisticNormSumSub _ _ _).trans
    simp only [norm_star]
    exact hA
  exact ((norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans hD) hab)).trans_eq (by ring)

#print axioms actualFiniteHomogeneousTestFullPositiveRestriction
#print axioms actualPalmBallisticWholeNonStripRemainderBound
end
end ASEPTwoPin
