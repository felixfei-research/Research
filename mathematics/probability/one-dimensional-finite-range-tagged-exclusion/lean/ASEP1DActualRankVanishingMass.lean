import ASEP1DLineVolterraMass
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem lineResolvent_massLimit {ι:Type*} (l:Filter ι)
    (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (b:LineL2 ρ hρ hρ1) (χ:NNReal→LinePathL2 S ρ hρ hρ1 p hp)
    (hχ:Tendsto (fun T:NNReal=>‖χ T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0))
    (hB:∀T:NNReal,∀g:LineL2 ρ hρ hρ1,|linePairTimeIntegral true S hS ρ hρ hρ1 p hp hpos g T b|≤‖g‖*‖χ T‖)
    (lam:ι→ℝ) (u:ι→LineL2 ρ hρ hρ1) (hlam:∀i,0<lam i) (hlam0:Tendsto lam l (𝓝 0))
    (hu:∀i,(u i,lam i•u i-b)∈(lineGeneratorGraph true S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    Tendsto (fun i=>Real.sqrt (lam i)*‖u i‖) l (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro a ha;exact Eventually.of_forall (fun i=>ha.trans_le (by positivity))
  · intro a ha
    let ε:=a/24
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨N,hN⟩:=eventually_atTop.1 ((tendsto_order.1 hχ).2 ε hε)
    let N':=max N 1
    have hBN(t:NNReal)(ht:N'≤t)(g:LineL2 ρ hρ hρ1):|linePairTimeIntegral true S hS ρ hρ hρ1 p hp hpos g t b|≤‖g‖*(ε*Real.sqrt (t:ℝ)):=by
      have ht1:0<t:=lt_of_lt_of_le (by norm_num) ((le_max_right N 1).trans ht)
      have H:=hN t ((le_max_left N 1).trans ht)
      have htR:0<(t:ℝ):=by exact_mod_cast ht1
      exact (hB t g).trans (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (Real.sqrt_pos.2 htR)).mp H).le (norm_nonneg _))
    have hsm:Tendsto (fun i=>Real.sqrt (lam i)*((N':ℝ)*‖b‖)) l (𝓝 0):=by
      simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp hlam0).mul (tendsto_const_nhds (x:=((N':ℝ)*‖b‖))))
    have small:∀ᶠi in l,Real.sqrt (lam i)*((N':ℝ)*‖b‖)<a/24:=(tendsto_order.1 hsm).2 (a/24) (by positivity)
    filter_upwards [small] with i hi
    have E:=lineResolvent_massEstimate true S hS ρ hρ hρ1 p hp hpos L hL hZ b (u i) (lam i) (hlam i) (hu i) N' ε hε.le hBN
    have H:=mul_le_mul_of_nonneg_left E (Real.sqrt_nonneg (lam i))
    have hli:=hlam i
    have hProd:Real.sqrt (lam i)*Real.sqrt ((2*lam i)⁻¹)≤1:=by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
      rw [mul_pow,Real.sq_sqrt (hlam i).le,Real.sq_sqrt (by positivity)]
      have h1:lam i*(2*lam i)⁻¹=1/2:=by field_simp [ne_of_gt (hlam i)]
      rw [h1];norm_num
    have hE:Real.sqrt (lam i)*ε*Real.sqrt ((2*lam i)⁻¹)≤ε:=by
      rw [mul_comm (Real.sqrt (lam i)) ε,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hProd hε.le).trans (by rw [mul_one])
    change Real.sqrt (lam i)*‖u i‖<a
    calc
      _≤6*(Real.sqrt (lam i)*((N':ℝ)*‖b‖)+Real.sqrt (lam i)*ε*Real.sqrt ((2*lam i)⁻¹)):=by convert H using 1 <;> ring
      _<a:=by
        have H':6*(Real.sqrt (lam i)*((N':ℝ)*‖b‖)+Real.sqrt (lam i)*ε*Real.sqrt ((2*lam i)⁻¹))<6*(a/24+ε):=mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hi hE) (by norm_num)
        exact H'.trans (by unfold ε;linarith)
theorem actualRankResolvent_vanishingMass {ι:Type*} (l:Filter ι) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0)
    (lam:ι→ℝ) (u:ι→LineL2 ρ hρ hρ1) (hlam:∀i,0<lam i) (hlam0:Tendsto lam l (𝓝 0))
    (hu:∀i,(u i,lam i•u i-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
        (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure):
    Tendsto (fun i=>Real.sqrt (lam i)*‖u i‖) l (𝓝 0):=by
  obtain ⟨χ,hχ,hB⟩:=actualRankWeakEndpoint_initialDualBound ρ hρ hρ1 S p hp δ hδ hS hP hS0 hsym L hL hZ hpos hm
  exact lineResolvent_massLimit l S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ _ χ hχ hB lam u hlam hlam0 hu
#print axioms lineResolvent_massLimit
#print axioms actualRankResolvent_vanishingMass
end
end ASEP1D
