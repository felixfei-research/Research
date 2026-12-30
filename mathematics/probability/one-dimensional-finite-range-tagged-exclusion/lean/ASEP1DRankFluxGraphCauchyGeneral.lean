import ASEP1DRankFluxGraphCauchy
import ASEP1DRankFluxHilbertGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankFlux_graphCauchy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F:ℕ→LineCylinderSpace)
    (hf:CauchySeq (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)))
    (hg:CauchySeq (fun n=>lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ (F n)))):
    CauchySeq (fun n=>actualRankFluxToLp ρ hρ hρ1 S p (F n)):=by
  let B:=rankFluxConstantB_general S p δ L
  have hB:0≤B:=rankFluxConstantB_nonneg_general S p δ L
  let V:=lineCylinderToLp ρ hρ hρ1
  let G:=lineGeneratorLinear true S hS0 p hp L hL hZ
  let J:=actualRankFluxToLp ρ hρ hρ1 S p
  rw [Metric.cauchySeq_iff] at hf hg ⊢
  intro ε hε
  let r:=ε*δ/(δ+4*B+1)
  have hden:0<δ+4*B+1:=by linarith
  have hr:0<r:=div_pos (mul_pos hε hδ) hden
  have hrε:r≤ε:=by unfold r;rw [div_le_iff₀ hden];nlinarith [mul_nonneg hε.le hB]
  have hrE:4*B*r≤ε*δ:=by unfold r;rw [←mul_div_assoc,div_le_iff₀ hden];nlinarith [mul_nonneg hε.le (mul_nonneg hδ.le hδ.le),mul_nonneg hε.le hδ.le]
  obtain ⟨N,hN⟩:=hf r hr
  obtain ⟨T,hT⟩:=hg r hr
  refine ⟨max N T,fun m hm n hn=>?_⟩
  have A:=hN m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have C:=hT m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  change dist (V (F m)) (V (F n))<r at A
  change dist (V (G (F m))) (V (G (F n)))<r at C
  rw [dist_eq_norm] at A C
  have H:=actualRankFluxToLp_difference_graphEnergy_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos (F m) (F n)
  change δ*‖J (F m)-J (F n)‖^2≤2*B*(-2*inner ℝ (V (F m-F n)) (V (G (F m-F n)))) at H
  rw [map_sub V,map_sub G,map_sub V] at H
  have Hi:-(inner ℝ (V (F m)-V (F n)) (V (G (F m))-V (G (F n))))≤
      ‖V (F m)-V (F n)‖*‖V (G (F m))-V (G (F n))‖:=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have P:‖V (F m)-V (F n)‖*‖V (G (F m))-V (G (F n))‖ < r*r:=
    mul_lt_mul_of_nonneg_of_pos A C.le (norm_nonneg _) hr
  change dist (J (F m)) (J (F n))<ε
  rw [dist_eq_norm]
  by_contra! Hbad
  have hQ:δ*ε^2≤δ*‖J (F m)-J (F n)‖^2:=mul_le_mul_of_nonneg_left ((sq_le_sq₀ hε.le (norm_nonneg _)).2 Hbad) hδ.le
  have hR:δ*ε^2≤4*B*(‖V (F m)-V (F n)‖*‖V (G (F m))-V (G (F n))‖):=by
    nlinarith only [hQ,H,mul_le_mul_of_nonneg_left Hi (show 0≤4*B by positivity)]
  by_cases hb:B=0
  · rw [hb] at hR; nlinarith [mul_pos hδ (sq_pos_of_pos hε)]
  · have hb':0<4*B:=by positivity
    have hh:4*B*(r*r)≤δ*ε^2:=by nlinarith only [mul_le_mul_of_nonneg_right hrE hr.le,mul_le_mul_of_nonneg_left hrε (mul_nonneg hε.le hδ.le)]
    exact (not_lt_of_ge hR) ((mul_lt_mul_of_pos_left P hb').trans_le hh)
#print axioms actualRankFlux_graphCauchy_general
end
end ASEP1D
