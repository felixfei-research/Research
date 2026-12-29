import ASEPActualPalmBallisticRealComponentBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000

theorem actualBallisticNormSumLinearFive (D:Finset ℕ) (P Q R S U:ℕ→ℂ) (a b c d e:ℂ)
    (X A B C F G:ℝ) (hP:∑k∈D,‖P k‖≤A*X) (hQ:∑k∈D,‖Q k‖≤B*X)
    (hR:∑k∈D,‖R k‖≤C*X) (hS:∑k∈D,‖S k‖≤F*X) (hU:∑k∈D,‖U k‖≤G*X):
    (∑k∈D,‖a*P k+b*Q k+c*R k+d*S k+e*U k‖)≤
      (‖a‖*A+‖b‖*B+‖c‖*C+‖d‖*F+‖e‖*G)*X:=by
  have h:(∑k∈D,‖a*P k+b*Q k+c*R k+d*S k+e*U k‖)≤
      ∑k∈D,(‖a‖*‖P k‖+‖b‖*‖Q k‖+‖c‖*‖R k‖+‖d‖*‖S k‖+‖e‖*‖U k‖):=by
    apply Finset.sum_le_sum
    intro k hk
    have h1:=norm_add_le (a*P k) (b*Q k)
    have h2:=norm_add_le (a*P k+b*Q k) (c*R k)
    have h3:=norm_add_le (a*P k+b*Q k+c*R k) (d*S k)
    have h4:=norm_add_le (a*P k+b*Q k+c*R k+d*S k) (e*U k)
    simp only [norm_mul] at h1 h2 h3 h4
    linarith
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at h
  apply h.trans
  calc
    _≤‖a‖*(A*X)+‖b‖*(B*X)+‖c‖*(C*X)+‖d‖*(F*X)+‖e‖*(G*X):=
      add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))) (mul_le_mul_of_nonneg_left hR (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hS (norm_nonneg _))) (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
    _=_:=by ring

def actualBallisticSameDegreeRemainderConstant (ρ α:ℝ) (p:Fin 4→ℝ):ℝ:=
  let v:=actualPalmTaggedVelocity p
  let K:=ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
  let A:=Real.sqrt ((4*ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2))*K).toReal
  let B:=Real.sqrt ((ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(32*(4792320000:ℝ≥0∞)^2+8*1544))*K).toReal
  let C:=Real.sqrt (((24+9*(4608:ℝ≥0∞)^2))*K).toReal
  ‖((v 0:ℝ):ℂ)/2‖*A+‖((v 0:ℝ):ℂ)/2‖*B+‖((v 1:ℝ):ℂ)/2‖*A+‖((v 1:ℝ):ℂ)/2‖*B+
    ‖((v 1:ℝ):ℂ)/2*(1-(ρ:ℂ))‖*C

theorem actualPalmBallisticSameDegreeRemainderBound (D:Finset ℕ) (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:4≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let v:=actualPalmTaggedVelocity p
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    let E:=∑'n:ℕ,complexExchangeEnergy n (u n)
    (∑k∈D,‖actualPalmSameDegreeNonStripRemainder ρ p (k+1) (u (k+1)) (H k)‖)≤
      actualBallisticSameDegreeRemainderConstant ρ α p*Real.sqrt (E.toReal*Z.toReal):=by
  intro v u x t w ht H Z E
  let K:=ENNReal.ofReal (4*((actualBallisticDriftBound ρ v)^α)^2)
  let A:ℝ≥0∞:=(4*ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2))*K
  let B:ℝ≥0∞:=(ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(32*(4792320000:ℝ≥0∞)^2+8*1544))*K
  let C:ℝ≥0∞:=(24+9*(4608:ℝ≥0∞)^2)*K
  have hE:E≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f hf).1
  have hZ:Z≠⊤:=(actualPalmClosedGraphPositiveMassAZFinite lam T q α ρ hlam hT (by linarith) hα.le hρ hρ1 p hp hpos hx hy v f hf (fun _=>8)).2
  have hA:A≠⊤:=by unfold A K;finiteness
  have hB:B≠⊤:=by unfold B K;finiteness
  have hC:C≠⊤:=by unfold C K;finiteness
  have h1:=actualBallisticFiniteNormReal D _ A E Z hA hE hZ
    (actualPalmBallisticFlatPreserveGlobalBound D lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy v
      (horizontalShiftEquiv 1) (1,0) (Or.inr ⟨rfl,rfl⟩) f hf)
  have h2:=actualBallisticFiniteNormReal D _ B E Z hB hE hZ
    (actualPalmBallisticPinnedMeanGlobalBound D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v .horizontalForward (Or.inl rfl) f hf).1
  have h3:=actualBallisticFiniteNormReal D _ A E Z hA hE hZ
    (actualPalmBallisticFlatPreserveGlobalBound D lam T q α ρ hlam hT hα (by linarith) hρ hρ1 p hp hpos hx hy v
      tyEquiv (0,1) (Or.inl ⟨rfl,rfl⟩) f hf)
  have h4:=actualBallisticFiniteNormReal D _ B E Z hB hE hZ
    (actualPalmBallisticPinnedMeanGlobalBound D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v .verticalForward (Or.inr rfl) f hf).1
  have h5:=actualBallisticFiniteNormReal D _ C E Z hC hE hZ
    (actualPalmBallisticPinnedMeanGlobalBound D lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hx hy v .verticalForward (Or.inr rfl) f hf).2
  have he:=actualBallisticNormSumLinearFive D _ _ _ _ _ ((v 0:ℂ)/2) ((v 0:ℂ)/2) ((v 1:ℂ)/2) ((v 1:ℂ)/2)
    ((v 1:ℂ)/2*(1-(ρ:ℂ))) _ _ _ _ _ _ h1 h2 h3 h4 h5
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro k hk
  unfold actualPalmSameDegreeNonStripRemainder
  apply le_of_eq
  congr 1
  change (v 0:ℂ)/2*(_+_)+(v 1:ℂ)/2*(_+_+_) = _
  ring

#print axioms actualBallisticNormSumLinearFive
#print axioms actualPalmBallisticSameDegreeRemainderBound
end
end ASEPTwoPin
