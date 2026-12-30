import ASEP1DLineJumpHilbertEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem lineJumpVector_graphCauchy (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:ℕ→LineCylinderSpace)
    (hf:CauchySeq (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)))
    (hg:CauchySeq (fun n=>lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n)))):
    CauchySeq (fun n=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n)):=by
  let V:=lineCylinderToLp ρ hρ hρ1
  let G:=lineGeneratorLinear m S hS p hp L hL hZ
  let J:=lineJumpVector m ρ hρ hρ1 S hS p L hZ
  rw [Metric.cauchySeq_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=hf (ε/2) (by positivity)
  obtain ⟨T,hT⟩:=hg (ε/2) (by positivity)
  refine ⟨max N T,fun i hi j hj=>?_⟩
  have A:=hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
  have C:=hT i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  change dist (V (F i)) (V (F j))<ε/2 at A
  change dist (V (G (F i))) (V (G (F j)))<ε/2 at C
  rw [dist_eq_norm] at A C
  have H:=lineJumpVector_normSq m ρ hρ hρ1 S hS p hp hpos L hL hZ (F i-F j)
  rw [lineJumpVector_sub,map_sub V,map_sub G,map_sub V] at H
  have Hi:-(inner ℝ (V (F i)-V (F j)) (V (G (F i))-V (G (F j))))≤
      ‖V (F i)-V (F j)‖*‖V (G (F i))-V (G (F j))‖:=(neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have P:‖V (F i)-V (F j)‖*‖V (G (F i))-V (G (F j))‖ < ε/2*(ε/2):=
    mul_lt_mul_of_nonneg_of_pos A C.le (norm_nonneg _) (by positivity)
  change dist (J (F i)) (J (F j))<ε
  rw [dist_eq_norm]
  by_contra! Hbad
  have hSq:ε^2≤‖J (F i)-J (F j)‖^2:=(sq_le_sq₀ hε.le (norm_nonneg _)).mpr Hbad
  change ‖J (F i)-J (F j)‖^2=_ at H
  nlinarith only [hSq,H,Hi,P,sq_pos_of_pos hε]
theorem lineJumpGraph_exists (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1) (ha:a∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    ∃j:LineJumpL2 ρ hρ hρ1 S,∃F:ℕ→LineCylinderSpace,
      Tendsto (fun n=>(lineCylinderToLp ρ hρ hρ1 (F n),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n)))) atTop (𝓝 a)∧
      Tendsto (fun n=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j)∧ ‖j‖^2= -2*inner ℝ a.1 a.2:=by
  obtain ⟨F,hF⟩:=lineGraphCylinderApproximation m S hS ρ hρ hρ1 p hp L hL hZ a ha
  have hf:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)) atTop (𝓝 a.1):=continuous_fst.continuousAt.tendsto.comp hF
  have hg:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n))) atTop (𝓝 a.2):=continuous_snd.continuousAt.tendsto.comp hF
  have H:=lineJumpVector_graphCauchy m ρ hρ hρ1 S hS p hp hpos L hL hZ F hf.cauchySeq hg.cauchySeq
  obtain ⟨j,hj⟩:=cauchySeq_tendsto_of_complete H
  refine ⟨j,F,hF,hj,?_⟩
  apply tendsto_nhds_unique (hj.norm.pow 2)
  have E:= (tendsto_const_nhds (x:=(-2:ℝ))).mul (hf.inner hg)
  have H':∀n,‖lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n)‖^2=
    -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 (F n)) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ (F n))):=fun n=>lineJumpVector_normSq m ρ hρ hρ1 S hS p hp hpos L hL hZ (F n)
  simpa only [H'] using E
#print axioms lineJumpVector_graphCauchy
#print axioms lineJumpGraph_exists
end
end ASEP1D
