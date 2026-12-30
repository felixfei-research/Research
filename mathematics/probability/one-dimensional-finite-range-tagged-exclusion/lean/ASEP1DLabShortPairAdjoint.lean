import ASEP1DLabWeightedTaylorExpansion
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem reversedLineTaylorRate (S:Finset ℤ) (hSym:∀z:ℤ,z∈S↔ -z∈S) (p:ℤ→ℝ) (L:ℤ):
    ambientTaylorRate S (reversedLineRate p) L=ambientTaylorRate S p L:=by
  unfold ambientTaylorRate
  rw [reversedLineRate_sum S hSym p]
theorem labMixtureInitialPair (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F G:(ℤ→Bool)→ℝ) (hF:Measurable F) (hG:Measurable G):
    labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>F (a 0)) G 0=∫η,F η*G η∂palmMeasure ρ hρ hρ1:=by
  unfold labMixtureWeightedMean
  rw [←integral_map (show Measurable (fun a:LabTrajectory=>a 0) from measurable_pi_apply 0).aemeasurable (hF.mul hG).aestronglyMeasurable,labMixture_initialLaw S hS ρ hρ hρ1 p hp]
theorem labMixture_shortPairAdjoint (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (t:NNReal) (hshort:ambientTaylorRate S p L*(t:ℝ)≤1/2)
    (m k:ℕ) (F G:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport (ambientRadius L m) F) (hG:labPhysicalSupport (ambientRadius L k) G)
    (hFM:Measurable F) (hGM:Measurable G) (C D:ℝ) (hFC:∀η,|F η|≤C) (hGD:∀η,|G η|≤D):
    (∫a,F (a 0)*G (a t)∂labMixtureLaw S ρ hρ hρ1 p hp)=
      ∫a,G (a 0)*F (a t)∂labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z)):=by
  let U:=labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>F (a 0)) G t
  let V:=labMixtureWeightedMean S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z)) (fun a=>G (a 0)) F t
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hFC default)
  have hD0:0≤D:=(abs_nonneg (G default)).trans (hGD default)
  have hpos':0<∑z∈S,reversedLineRate p z:=by rw [reversedLineRate_sum S hSym p];exact hpos
  let a:=fun n=>labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>F (a 0)) (labIterGenerator S p L k n G) 0
  let b:=fun n=>labMixtureWeightedMean S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z)) (fun a=>G (a 0)) (labIterGenerator S (reversedLineRate p) L m n F) 0
  have he:a=b:=by
    funext n
    unfold a b
    rw [labMixtureInitialPair S hS ρ hρ hρ1 p hp F _ hFM (labIterGenerator_measurable S p L k n G hGM),
        labMixtureInitialPair S hS ρ hρ hρ1 _ _ G _ hGM (labIterGenerator_measurable S (reversedLineRate p) L m n F hFM)]
    exact labIterGenerator_adjoint ρ hρ hρ1 S hS hSym p hp L hL hZ n m k F G hF hG hFM hGM C D hFC hGD
  have H(n:ℕ):|U-V|≤ C*D*((3:ℝ)^k+(3:ℝ)^m)*(3/4:ℝ)^n:=by
    have H1:=labMixtureTaylorExpansion S hS hSym ρ hρ hρ1 p hp hpos L hL hZ 0 (fun a=>F (a 0)) (hFM.comp (labPast_eval 0 0 le_rfl)) C hC0 (fun a=>hFC _) n k G hG hGM D hGD t (zero_le _)
    have H2:=labMixtureTaylorExpansion S hS hSym ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z)) hpos' L hL hZ 0 (fun a=>G (a 0)) (hGM.comp (labPast_eval 0 0 le_rfl)) D hD0 (fun a=>hGD _) n m F hF hFM C hFC t (zero_le _)
    simp only [NNReal.coe_zero,sub_zero,reversedLineTaylorRate S hSym p L] at H1 H2
    change |U-realTaylorPolynomial a n (t:ℝ)|≤C*D*B^n*ambientTaylorCoeff k n*(t:ℝ)^n at H1
    change |V-realTaylorPolynomial b n (t:ℝ)|≤D*C*B^n*ambientTaylorCoeff m n*(t:ℝ)^n at H2
    rw [←he] at H2
    have hbound(j:ℕ):C*D*B^n*ambientTaylorCoeff j n*(t:ℝ)^n≤C*D*(3:ℝ)^j*(3/4:ℝ)^n:=by
      calc
        _=C*D*(ambientTaylorCoeff j n*(B*(t:ℝ))^n):=by rw [mul_pow];ring
        _≤C*D*(ambientTaylorCoeff j n*(1/2:ℝ)^n):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB.le t.2) hshort n) (ambientTaylorCoeff_nonneg j n)) (by positivity)
        _≤C*D*((3:ℝ)^j*(3/4:ℝ)^n):=mul_le_mul_of_nonneg_left (ambientTaylorCoeff_geometric_bound j n) (by positivity)
        _=_:=by ring
    have H2':|V-realTaylorPolynomial a n (t:ℝ)|≤C*D*(3:ℝ)^m*(3/4:ℝ)^n:=H2.trans (by rw [mul_comm D C];exact hbound m)
    have H1':=H1.trans (hbound k)
    have hUV:|U-V|≤|U-realTaylorPolynomial a n (t:ℝ)|+|V-realTaylorPolynomial a n (t:ℝ)|:=by
      rw [show U-V=(U-realTaylorPolynomial a n (t:ℝ))-(V-realTaylorPolynomial a n (t:ℝ)) by ring]
      exact abs_sub _ _
    apply hUV.trans
    linarith
  have hlim:Tendsto (fun n:ℕ=>C*D*((3:ℝ)^k+(3:ℝ)^m)*(3/4:ℝ)^n) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=C*D*((3:ℝ)^k+(3:ℝ)^m))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(3/4:ℝ)) (by norm_num: (3/4:ℝ)<1))
  have hUV:|U-V|≤0:=by
    by_contra! h
    obtain ⟨n,hn⟩:=((tendsto_order.mp hlim).2 _ h).exists
    exact (not_lt_of_ge (H n)) hn
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hUV (abs_nonneg _)))
#print axioms reversedLineTaylorRate
#print axioms labMixtureInitialPair
#print axioms labMixture_shortPairAdjoint
end
end ASEP1D
