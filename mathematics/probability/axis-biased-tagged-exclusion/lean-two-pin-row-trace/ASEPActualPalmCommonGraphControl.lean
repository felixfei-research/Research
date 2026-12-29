import ASEPActualPalmCommonGraphControlFinite
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1600000

def actualPalmCommonGraphE (f:GlobalCloudL2):ℝ≥0∞:=∑'n,complexExchangeEnergy n (actualCloudDegreeLpRestriction f n)
def actualPalmCommonGraphM (ρ γ c C:ℝ) (v:Fin 2→ℝ) (f:GlobalCloudL2):ℝ≥0∞:=
  ∑'k:ℕ,actualCommonLowParentWeight (k+1)*actualCommonLowRadiusMass (k+1) (by omega)
    (√(C*actualVacancyCutoffDelta γ c (k+2))) ρ v (actualCloudDegreeLpRestriction f (k+1)) (actualReferenceVecL2 _)

def actualPalmCommonGraphD (ρ:ℝ) (v:Fin 2→ℝ) (N:ℕ) (f:GlobalCloudL2):ℝ≥0∞:=
  ∑k∈Finset.range N,actualDegreeDriftLogMass (k+1) ρ v (actualCloudDegreeLpRestriction f (k+1))

def actualPalmCommonGraphX (ρ γ c C:ℝ) (v:Fin 2→ℝ) (N:ℕ) (f:GlobalCloudL2):ℝ≥0∞:=
  actualPalmCommonGraphE f+actualPalmCommonGraphM ρ γ c C v f+actualPalmCommonGraphD ρ v N f

theorem actualPalmCommonGraphXFinite (T q α ρ c γ C:ℝ)
    (hT:1≤T) (hq:0≤q) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (a:(actualPalmCylinderGraph ρ p).topologicalClosure) (N:ℕ):
    actualPalmCommonGraphX ρ γ c C v N a.1.1≠⊤:=by
  have h:=actualPalmCommonGraphControlFinite T q α ρ c γ C hT hq hα hα1 hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy v a
  unfold actualPalmCommonGraphX actualPalmCommonGraphE actualPalmCommonGraphM actualPalmCommonGraphD
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h.1,h.2.1⟩,ENNReal.sum_ne_top.mpr (fun k _=>h.2.2 k)⟩

theorem actualPalmCommonGraphXQuantitative (T q α ρ c γ C:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (v:Fin 2→ℝ) (N:ℕ):
    ∃ A H:ℝ≥0∞,A≠⊤∧H≠⊤∧∀ (f:GlobalCloudL2) (hE:actualPalmCommonGraphE f≠⊤)
      (Z:ℝ≥0∞) (hZ:Z≠⊤)
      (hZb:∀ (n:ℕ)(hn:0<n)(μ:ℝ)(hμ:0<μ),
        let x:ℝ:=(n:ℝ)+1
        let t:=T*x
        let w:=x^(-q)
        let ht:1≤t:=by apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
        actualDegreeBallisticZ n hn μ t w α ρ 8 hμ ht v (actualCloudDegreeLpRestriction f n)≤Z),
      actualPalmCommonGraphX ρ γ c C v N f≤A*((1/4)*actualPalmCommonGraphE f)^(1/2:ℝ)*Z^(1/2:ℝ)+H*actualPalmCommonGraphE f:=by
  let L:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) (c/2) γ (q+2) (driftSpeed ρ v) T n)
  let L':=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
  let H':=ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)
  let J:=((N+2:ℕ):ℝ≥0∞)^3
  let K:=ENNReal.ofReal (9216000*(√C)^((1-α)/2))
  have hL:L≠⊤:=ballisticLowCoeff_tsum _ _ _ _ _ _ (by linarith) (by positivity) hγ (driftSpeed_nonneg _ _) (by linarith)
  have hL':L'≠⊤:=ballisticLowCoeff_tsum _ _ _ _ _ _ (by linarith) hc hγ (by positivity) (by linarith)
  have hK:K≠⊤:=by unfold K;finiteness
  have hJ:J≠⊤:=by unfold J;finiteness
  have hH':H'≠⊤:=by unfold H';finiteness
  refine ⟨K*L+J*L',1+J*H',by finiteness,by finiteness,?_⟩
  intro f hE Z hZ hZb
  let E:=actualPalmCommonGraphE f
  let u:=fun n=>actualCloudDegreeLpRestriction f n
  let r:=fun n=>√(C*actualVacancyCutoffDelta γ c (n+1))
  have hM:actualPalmCommonGraphM ρ γ c C v f≤K*L*((1/4)*E)^(1/2:ℝ)*Z^(1/2:ℝ):=
    actualCommonLowGraphZeroMassBound T q α ρ (c/2) γ (√C) hT hα hα1 (by positivity) hγ (Real.sqrt_pos.mpr hC) v u
      (fun n=>actualCloudDegreeLpHomogeneous _ _) r (fun n=>Real.sqrt_nonneg _) (fun n=>actualCommonPinSqrtRadiusBound γ c C hγ hc hC n)
      E hE (fun n=>ENNReal.le_tsum n) Z hZ hZb
  have hh:=actualBallisticDriftLogGlobalZeroMassBound T q α ρ c γ hT hα hα1 hc hγ hγ1 v u (fun n=>actualCloudDegreeLpHomogeneous _ _) hE Z hZ hZb
  have hD:actualPalmCommonGraphD ρ v N f≤J*(L'*((1/4)*E)^(1/2:ℝ)*Z^(1/2:ℝ)+H'*E):=by
    unfold actualPalmCommonGraphD
    have hJb (k:ℕ) (hk:k∈Finset.range N):1≤J*ENNReal.ofReal ((((k+1:ℕ):ℝ)+1)⁻¹^3):=by
      have hN:=Finset.mem_range.mp hk
      have hcast:(((k+1:ℕ):ℝ)+1)≤((N+2:ℕ):ℝ):=by push_cast;exact_mod_cast (show k+2≤N+2 by omega)
      unfold J
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
      rw [←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [←mul_pow]
      have hpos:0<(((k+1:ℕ):ℝ)+1):=by positivity
      have hmul:(1:ℝ)≤((N+2:ℕ):ℝ)*(((k+1:ℕ):ℝ)+1)⁻¹:=(le_mul_inv_iff₀ hpos).2 (by simpa only [one_mul] using hcast)
      exact one_le_pow₀ hmul

    calc
      _≤∑k∈Finset.range N,J*(ENNReal.ofReal ((((k+1:ℕ):ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1))) :=by
        apply Finset.sum_le_sum;intro k hk
        rw [←mul_assoc]
        simpa only [one_mul] using mul_le_mul_right' (hJb k hk) (actualDegreeDriftLogMass (k+1) ρ v (u (k+1)))
      _≤J*(∑'k:ℕ,ENNReal.ofReal ((((k+1:ℕ):ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1))):=by rw [←Finset.mul_sum];gcongr;exact ENNReal.sum_le_tsum _
      _≤_:=mul_le_mul_left' hh _
  unfold actualPalmCommonGraphX
  apply (add_le_add (add_le_add le_rfl hM) hD).trans_eq
  ring

#print axioms actualPalmCommonGraphXFinite
#print axioms actualPalmCommonGraphXQuantitative
end
end ASEPTwoPin
