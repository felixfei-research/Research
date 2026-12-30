import ASEP1DLabIterGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labPhysicalSupport_mono {R K:ℤ} (h:R≤K) {F:(ℤ→Bool)→ℝ} (hF:labPhysicalSupport R F):labPhysicalSupport K F:=
  fun η ξ he=>hF η ξ (fun x hx=>he x (hx.trans h))
theorem labEnvGenerator_radius_eq (S:Finset ℤ) (p:ℤ→ℝ) (R K L:ℤ) (hR:0≤R) (hRK:R≤K) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):
    labEnvGenerator S p R L F=labEnvGenerator S p K L F:=by
  funext η
  rw [labEnvGenerator_cutoff S p R L (K+L) hR hZ (by omega) F hF]
  rfl
theorem labEnvGenerator_adjoint_radii (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S)
    (p:ℤ→ℝ) (R K L:ℤ) (hR:0≤R) (hK:0≤K) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F G:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hG:labPhysicalSupport K G)
    (hFM:Measurable F) (hGM:Measurable G) (C D:ℝ) (hFC:∀η,|F η|≤C) (hGD:∀η,|G η|≤D):
    (∫η,F η*labEnvGenerator S p K L G η∂palmMeasure ρ hρ hρ1)=
      ∫η,G η*labEnvGenerator S (reversedLineRate p) R L F η∂palmMeasure ρ hρ hρ1:=by
  rw [labEnvGenerator_radius_eq S p K (max R K) L hK (le_max_right _ _) hZ G hG,
    labEnvGenerator_radius_eq S (reversedLineRate p) R (max R K) L hR (le_max_left _ _) hZ F hF]
  exact labEnvGenerator_adjoint ρ hρ hρ1 S hS hSym p _ L (hR.trans (le_max_left _ _)) hL hZ F G
    (labPhysicalSupport_mono (le_max_left _ _) hF) (labPhysicalSupport_mono (le_max_right _ _) hG) hFM hGM C D hFC hGD
theorem labIterGenerator_adjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (n:ℕ):
    ∀m k:ℕ,∀F G:(ℤ→Bool)→ℝ,labPhysicalSupport (ambientRadius L m) F→labPhysicalSupport (ambientRadius L k) G→
    Measurable F→Measurable G→∀C D:ℝ,(∀η,|F η|≤C)→(∀η,|G η|≤D)→
    (∫η,F η*labIterGenerator S p L k n G η∂palmMeasure ρ hρ hρ1)=
      ∫η,G η*labIterGenerator S (reversedLineRate p) L m n F η∂palmMeasure ρ hρ hρ1:=by
  induction n with
  | zero=>intro m k F G hF hG hFM hGM C D hFC hGD;simp [labIterGenerator,mul_comm]
  | succ n ih=>
    intro m k F G hF hG hFM hGM C D hFC hGD
    let H:=labIterGenerator S p L k n G
    let A:=labEnvGenerator S (reversedLineRate p) (ambientRadius L m) L F
    have hL0:0≤L:=by omega
    have hH:labPhysicalSupport (ambientRadius L (k+n)) H:=labIterGenerator_support S p L hL0 hZ k n G hG
    have hHM:Measurable H:=labIterGenerator_measurable S p L k n G hGM
    let D':ℝ:=D*(ambientTaylorRate S p L)^n*((k+n).factorial:ℝ)/(k.factorial:ℝ)
    have hD':∀η,|H η|≤D':=labIterGenerator_bound S p hp L hL k n G D hGD
    change (∫η,F η*labEnvGenerator S p (ambientRadius L (k+n)) L H η∂palmMeasure ρ hρ hρ1)=_
    rw [labEnvGenerator_adjoint_radii ρ hρ hρ1 S hS hSym p _ _ L (ambientRadius_nonneg L hL0 m) (ambientRadius_nonneg L hL0 (k+n)) hL0 hZ F H hF hH hFM hHM C D' hFC hD']
    have hA:labPhysicalSupport (ambientRadius L (m+1)) A:=by
      rw [←ambientRadius_succ]
      exact labEnvGenerator_support S _ _ L hL0 hZ F hF
    have hAM:Measurable A:=labEnvGenerator_measurable S _ _ L F hFM
    let C':ℝ:=ambientTaylorRate S (reversedLineRate p) L*((m+1:ℕ):ℝ)*C
    have hC':∀η,|A η|≤C':=labTaylorGenerator_bound S _ (fun z=>hp (-z)) L hL m F C hFC
    have he:(fun η=>H η*A η)=(fun η=>A η*labIterGenerator S p L k n G η):=funext fun η=>mul_comm _ _
    rw [he,ih (m+1) k A G hA hG hAM hGM C' D hC' hGD,labIterGenerator_succ_first]
#print axioms labPhysicalSupport_mono
#print axioms labEnvGenerator_radius_eq
#print axioms labEnvGenerator_adjoint_radii
#print axioms labIterGenerator_adjoint
end
end ASEP1D
