import ASEP1DGenericOverlapHilbertVariance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labCylinder_inner_integral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F G:LineCylinderSpace):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)=
      ∫η,F.1 η*G.1 η ∂palmMeasure ρ hρ hρ1:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F),MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 G)] with η hF hG
  change (lineCylinderToLp ρ hρ hρ1 F) η=F.1 η at hF
  change (lineCylinderToLp ρ hρ hρ1 G) η=G.1 η at hG
  rw [hF,hG]
  exact mul_comm _ _
theorem labBlockAverage_disjoint_inner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V W:Finset ℤ) (hVW:Disjoint V W):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 (labBlockAverageCylinder ρ hρ hρ1 V))
      (lineCylinderToLp ρ hρ hρ1 (labBlockAverageCylinder ρ hρ hρ1 W))=0:=by
  let F:=labBlockAverageCylinder ρ hρ hρ1 V
  let G:=labBlockAverageCylinder ρ hρ hρ1 W
  have H:=lineCylinder_disjointIndep ρ hρ hρ1 V W hVW F.1 G.1 F.2.1 G.2.1 (labBlockAverageCylinder_support ρ hρ hρ1 V) (labBlockAverageCylinder_support ρ hρ hρ1 W)
  change inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)=0
  rw [labCylinder_inner_integral,indepFun_integral_mul_real _ _ _ F.2.1 G.2.1 H]
  unfold F
  rw [labBlockAverageCylinder_mean ρ hρ hρ1 V,zero_mul]
theorem labBlockAverage_normUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (n:ℕ) (hn:2≤n) (hV:n≤V.card):
    ‖lineCylinderToLp ρ hρ hρ1 (labBlockAverageCylinder ρ hρ hρ1 V)‖^2≤
      2*(ρ*(1-ρ))^2/((n:ℝ)*((n:ℝ)-1)):=by
  rw [labBlockAverageCylinder_normSq ρ hρ hρ1 V (hn.trans hV)]
  have hN:(2:ℝ)≤n:=by exact_mod_cast hn
  have hNV:(n:ℝ)≤V.card:=by exact_mod_cast hV
  have hden:0<(n:ℝ)*((n:ℝ)-1):=mul_pos (by linarith) (by linarith)
  have H:(n:ℝ)*((n:ℝ)-1)≤(V.card:ℝ)*((V.card:ℝ)-1):=mul_le_mul hNV (by linarith) (by linarith) (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hden H

def labWeightedBlockAverage (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (W:ℤ→Finset ℤ) (w:ℤ→ℝ):LineCylinderSpace:=
  ∑x∈V,w x • labBlockAverageCylinder ρ hρ hρ1 (W x)
theorem labWeightedBlockAverage_variance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset ℤ) (W:ℤ→Finset ℤ) (w:ℤ→ℝ) (n M:ℕ) (hn:2≤n)
    (hW:∀x∈V,n≤(W x).card) (hM:∀x∈V,(V.filter (fun y=>¬Disjoint (W x) (W y))).card≤M):
    ‖lineCylinderToLp ρ hρ hρ1 (labWeightedBlockAverage ρ hρ hρ1 V W w)‖^2≤
      (2*(ρ*(1-ρ))^2/((n:ℝ)*((n:ℝ)-1)))*(M:ℝ)*∑x∈V,w x^2:=by
  let X:=fun x=>lineCylinderToLp ρ hρ hρ1 (labBlockAverageCylinder ρ hρ hρ1 (W x))
  let r:=fun x y=>¬Disjoint (W x) (W y)
  let K:=2*(ρ*(1-ρ))^2/((n:ℝ)*((n:ℝ)-1))
  have hN:(2:ℝ)≤n:=by exact_mod_cast hn
  have hK:0≤K:=by unfold K;exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  have hs:∀x y,r x y↔r y x:=by intro x y;unfold r;rw [disjoint_comm]
  have hx:∀x∈V,‖X x‖^2≤K:=fun x hx=>labBlockAverage_normUpper ρ hρ hρ1 (W x) n hn (hW x hx)
  have h0:∀x∈V,∀y∈V,¬r x y→inner ℝ (X x) (X y)=0:=by
    intro x hx y hy H
    exact labBlockAverage_disjoint_inner ρ hρ hρ1 (W x) (W y) (not_not.mp H)
  unfold labWeightedBlockAverage
  simp only [map_sum,map_smul]
  apply finsetOverlapHilbert_variance V r hs M _ X K hK hx h0 w
  intro x hx
  have E:(@Finset.filter ℤ (r x) (fun a=>Classical.propDecidable (r x a)) V)=V.filter (fun y=>¬Disjoint (W x) (W y)):=by ext y;simp [r]
  rw [E]
  exact hM x hx
#print axioms labCylinder_inner_integral
#print axioms labBlockAverage_disjoint_inner
#print axioms labBlockAverage_normUpper
#print axioms labWeightedBlockAverage_variance
end
end ASEP1D
