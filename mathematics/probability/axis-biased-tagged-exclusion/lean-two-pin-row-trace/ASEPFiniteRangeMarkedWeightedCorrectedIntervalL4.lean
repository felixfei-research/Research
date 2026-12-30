import ASEPGenericL4MartingaleStep
import ASEPFiniteRangeMarkedCorrectedIncrementBracket
import ASEPFiniteRangeMarkedMartingaleGridEnergy
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeMarkedWeightedCorrectedUnitL4 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site//z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (s t:NNReal) (hst:s≤t) (hunit:t-s≤1):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
    MemLp (fun z=>M t z-M s z) 4 μ∧(∫z,(M t z-M s z)^4 ∂μ)≤asepFiniteRangeMarkedCorrectedUnitMomentConst D ρ p k V g:=by
  dsimp only
  have H:=asepFiniteRangeMarkedCorrectedUnitMoments D ρ hρ hρ1 p hp hpos k V g hg s t hst hunit 4 le_rfl
  have hM:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingaleProperty D ρ hρ hρ1 p hp hpos k V g hg
  refine ⟨?_,?_⟩
  · apply (integrable_norm_rpow_iff ((hM.2.1 t).sub (hM.2.1 s)).aestronglyMeasurable (p:=4) (by norm_num) (by simp)).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofNat,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Pi.sub_apply] using H.1
  · simpa only [show ∀x:ℝ,|x|^4=x^4 by intro x;rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] using H.2
theorem asepFiniteRangeMarkedWeightedCorrectedIntervalL4 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site//z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
    ∃C:ℝ,0≤C∧∀r t:NNReal,MemLp (fun z=>M (r+t) z-M r z) 4 μ∧
      (∫z,(M (r+t) z-M r z)^4 ∂μ)≤C*((t:ℝ)+2)^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
  let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
  let K:=‖asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g‖
  let C0:=asepFiniteRangeMarkedCorrectedUnitMomentConst D ρ p k V g
  let A:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
  let C:=8*K*A+3*C0
  have hK:0≤K:=norm_nonneg _
  have hA:0≤A:=sq_nonneg _
  have hC0:0≤C0:=by unfold C0 asepFiniteRangeMarkedCorrectedUnitMomentConst;positivity
  have hC:0≤C:=by unfold C;positivity
  have hM:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingaleProperty D ρ hρ hρ1 p hp hpos k V g hg
  have hL(t:NNReal):MemLp (M t) 2 μ:=asepFiniteRangeMarkedWeightedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos k V g t
  have hE(t:NNReal):(∫z,(M t z)^2 ∂μ)=(t:ℝ)*A:=asepFiniteRangeMarkedWeightedCorrectedCylinderSquareMean D hD ρ hρ hρ1 p hp hpos k V g hg hR t
  refine ⟨C,hC,?_⟩
  intro r t
  let N:=⌈(t:ℝ)⌉₊+1
  let d:=t/(N:NNReal)
  have hN:0<N:=by unfold N;omega
  have hd:d≤1:=by
    unfold d
    apply (div_le_one (by exact_mod_cast hN)).2
    have H:(t:ℝ)≤(N:ℝ):=(Nat.le_ceil _).trans (by unfold N;push_cast;linarith)
    exact_mod_cast H
  let s:=fun n:ℕ=>r+(n:NNReal)*d
  let F:=fun n z=>M (s n) z-M r z
  have hs0:s 0=r:=by simp [s]
  have hs(n:ℕ):s (n+1)=s n+d:=by unfold s;push_cast;ring
  have hsLE(n:ℕ):s n≤s (n+1):=by rw [hs];exact le_add_of_nonneg_right (zero_le _)
  have hStep(n:ℕ):s (n+1)-s n≤1:=by rw [hs,add_tsub_cancel_left];exact hd
  have hE2(n:ℕ):(∫z,(F n z)^2 ∂μ)=((n:ℝ)*(d:ℝ))*A:=by
    unfold F
    rw [asepFiniteRangeMarkedMartingaleIncrementSquare D μ M hM hL r (s n) (by unfold s;exact le_add_of_nonneg_right (zero_le _)),hE,hE]
    unfold s
    push_cast
    ring
  have hAd(n:ℕ):@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D (s n)) (F n):=(hM.1 _).sub ((hM.1 r).mono (asepFiniteRangeMarkedNaturalPastMono D (by unfold s;exact le_add_of_nonneg_right (zero_le _))))
  have H(n:ℕ):MemLp (F n) 4 μ∧(∫z,(F n z)^4 ∂μ)≤C*(n:ℝ)^2:=by
    induction n with
    | zero=>simp [F,hs0]
    | succ n ih=>
      let X:=fun z=>M (s (n+1)) z-M (s n) z
      let U:=fun z=>B (s (n+1)) z-B (s n) z
      have hX:=asepFiniteRangeMarkedWeightedCorrectedUnitL4 D ρ hρ hρ1 p hp hpos k V g hg (s n) (s (n+1)) (hsLE n) (hStep n)
      have he:F (n+1)=fun z=>F n z+X z:=by funext z;unfold F X;ring
      have hU:∀ᵐz∂μ,0≤U z∧U z≤K:=by
        filter_upwards [asepFiniteRangeMarkedCorrectedIncrementBracketBound D ρ hρ hρ1 p hp hpos k V g hg hR] with z hz
        have H:=hz (s n) (s (n+1)) (hsLE n)
        have hh:((s (n+1)-s n:NNReal):ℝ)≤1:=by exact_mod_cast hStep n
        exact ⟨H.1,H.2.trans (show ((s (n+1)-s n:NNReal):ℝ)*K≤K by nlinarith)⟩
      have hUm:AEStronglyMeasurable U μ:=((asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k V g hg hR (s (n+1))).1.sub (asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k V g hg hR (s n)).1).aestronglyMeasurable
      have hZ(S:Set _)(hS:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D (s n)) S):(∫z in S,X z ∂μ)=0:=by
        unfold X
        rw [integral_sub (hM.2.1 _).integrableOn (hM.2.1 _).integrableOn,hM.2.2 _ _ (hsLE n) S hS,sub_self]
      have hV(S:Set _)(hS:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D (s n)) S):(∫z in S,(X z)^2-U z ∂μ)=0:=
        asepFiniteRangeMarkedCorrectedIncrementBracketCancellation D hD ρ hρ hρ1 p hp hpos k V g hg hR _ _ (hsLE n) S hS
      have H4:=asepGenericL4MartingaleStep (asepFiniteRangeMarkedNaturalPastLE D (s n)) μ (F n) X U ih.1 hX.1 (hAd n) K C0 hK hC0 hUm hU hZ hV hX.2
      refine ⟨he▸(ih.1.add hX.1),?_⟩
      rw [he]
      apply H4.trans
      rw [hE2]
      have hh:(d:ℝ)≤1:=by exact_mod_cast hd
      have hn0:(0:ℝ)≤n:=Nat.cast_nonneg _
      have hB:8*K*((n:ℝ)*(d:ℝ)*A)≤8*K*A*n:=by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hK hA) hn0) (sub_nonneg.mpr hh)]
      push_cast
      unfold C at *
      nlinarith [ih.2,mul_nonneg hK hA,mul_nonneg hC0 hn0,mul_nonneg (mul_nonneg hK hA) hn0]
  have hsN:s N=r+t:=by unfold s d;rw [mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hN.ne')]
  obtain ⟨hL4,hBound⟩:=H N
  unfold F at hL4 hBound
  rw [hsN] at hL4 hBound
  refine ⟨hL4,hBound.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr
  unfold N
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0≤(t:ℝ) from t.coe_nonneg)]
#print axioms asepFiniteRangeMarkedWeightedCorrectedUnitL4
#print axioms asepFiniteRangeMarkedWeightedCorrectedIntervalL4
end
end ASEPTwoPin
