import ASEPFiniteRangeActualConvexRate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem asepFiniteRangeActualConvexUniformForms (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p q:ASEPFiniteRangePositiveRate D) (K:ℝ) (hK:1≤K)
    (hPQ:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hQP:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f)
    (s:ℝ) (hs:0≤s) (hs1:s≤1) (f:asepFiniteRangeCommonCylinderCore):
    asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1) f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f∧
    asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1) f:=by
  rw [asepFiniteRangeRateCoreEnergyConvex]
  let a:=asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f
  let b:=asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f
  have ha:0≤a:=asepFiniteRangeRateCoreEnergyNonneg ρ hρ hρ1 D hD p f
  have hOne:1≤K^2:=by nlinarith
  have haa:a≤K^2*a:=by simpa using mul_le_mul_of_nonneg_right hOne ha
  have hab:b≤K^2*a:=hPQ f
  have hba:a≤K^2*b:=hQP f
  change (1-s)*a+s*b≤K^2*a∧a≤K^2*((1-s)*a+s*b)
  constructor
  · have H:=add_le_add (mul_le_mul_of_nonneg_left haa (sub_nonneg.mpr hs1)) (mul_le_mul_of_nonneg_left hab hs)
    linarith only [H]
  · have H:=add_le_add (mul_le_mul_of_nonneg_left haa (sub_nonneg.mpr hs1)) (mul_le_mul_of_nonneg_left hba hs)
    nlinarith only [H]

theorem asepFiniteRangeActualConvexPairComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p q:ASEPFiniteRangePositiveRate D) (K:ℝ) (hK:1≤K)
    (hPQ:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hQP:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f)
    (s t:ℝ) (hs:0≤s) (hs1:s≤1) (ht:0≤t) (ht1:t≤1) (f:asepFiniteRangeCommonCylinderCore):
    asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1) f≤
      (K^2)^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q t ht ht1) f:=by
  obtain ⟨h1,_⟩:=asepFiniteRangeActualConvexUniformForms ρ hρ hρ1 D hD p q K hK hPQ hQP s hs hs1 f
  obtain ⟨_,h2⟩:=asepFiniteRangeActualConvexUniformForms ρ hρ hρ1 D hD p q K hK hPQ hQP t ht ht1 f
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg K)).trans_eq (by ring))

theorem asepFiniteRangeRateCoreGradientEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D) (f:asepFiniteRangeCommonCylinderCore):
    ‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p f‖^2=2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f:=
  asepFiniteRangeCommonCylinderGradientEnergy ρ hρ hρ1 D hD p.rate p.nonneg p.positive f

theorem asepFiniteRangeActualConvexUniformSector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p q r t:ASEPFiniteRangePositiveRate D) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hPQ:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hQP:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f)
    (hsector:∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p v‖)
    (s:ℝ) (hs:0≤s) (hs1:s≤1) (u v:asepFiniteRangeCommonCylinderCore):
    ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t) u) v.1‖≤
      (C*K^2)*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1) u‖*
        ‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1) v‖:=by
  let G:=asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p
  let A:=asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD (asepFiniteRangeConvexRate D p q s hs hs1)
  have H(f:asepFiniteRangeCommonCylinderCore):‖G f‖≤K*‖A f‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
    unfold G A
    rw [mul_pow,asepFiniteRangeRateCoreGradientEnergy,asepFiniteRangeRateCoreGradientEnergy]
    have h:=(asepFiniteRangeActualConvexUniformForms ρ hρ hρ1 D hD p q K hK hPQ hQP s hs hs1 f).2
    nlinarith only [h]
  apply (hsector u v).trans
  change C*‖G u‖*‖G v‖≤(C*K^2)*‖A u‖*‖A v‖
  calc
    _≤C*(K*‖A u‖)*(K*‖A v‖):=mul_le_mul (mul_le_mul_of_nonneg_left (H u) hC) (H v) (norm_nonneg _) (by positivity)
    _=_:=by ring

#print axioms asepFiniteRangeActualConvexUniformForms
#print axioms asepFiniteRangeActualConvexPairComparison
#print axioms asepFiniteRangeRateCoreGradientEnergy
#print axioms asepFiniteRangeActualConvexUniformSector
end
end ASEPTwoPin
