import ASEP1DActualRankWeakResolventSequence
import ASEP1DRankResolventGradientLpEnergyUniformGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankWeakResolvent_sequence_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃lam:ℕ→ℝ, (∀n,0<lam n∧lam n≤1)∧Tendsto lam atTop (𝓝 0)∧
    ∃u J:ℕ→LineL2 ρ hρ hρ1,∃v w:ℕ→LineJumpL2 ρ hρ hρ1 S,
    ∃d:Lp ℝ 1 (palmMeasure ρ hρ hρ1),∃J₀:LineL2 ρ hρ hρ1,∃v₀ w₀:LineJumpL2 ρ hρ hρ1 S,
      Tendsto (fun n=>lam n•u n) atTop (𝓝 0)∧
      (∀n,(u n,lam n•u n-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
        (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
        (u n,lam n•u n-(J n-orderRerootHilbert ρ hρ hρ1 (-1) (J n)))∈
        (lineGeneratorGraph false S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
        ∃F G:ℕ→LineCylinderSpace,
        Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (F k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L (by omega) hZ (F k)))) atTop
          (𝓝 (u n,lam n•u n-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)))∧
        Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (G k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear false S hS0 p hp L (by omega) hZ (G k)))) atTop
          (𝓝 (u n,lam n•u n-(J n-orderRerootHilbert ρ hρ hρ1 (-1) (J n))))∧
        Tendsto (fun k=>lineJumpVector true ρ hρ hρ1 S hS0 p L hZ (F k)) atTop (𝓝 (v n))∧
        Tendsto (fun k=>lineJumpVector false ρ hρ hρ1 S hS0 p L hZ (G k)) atTop (𝓝 (w n)))∧
      (∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
        Tendsto (fun n=>∫η,f η*(orderRerootHilbert ρ hρ hρ1 1 (u n)-u n) η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1)))∧
      (∀a,Tendsto (fun n=>inner ℝ a (J n)) atTop (𝓝 (inner ℝ a J₀)))∧
      (∀a,Tendsto (fun n=>inner ℝ a (v n)) atTop (𝓝 (inner ℝ a v₀)))∧
      (∀a,Tendsto (fun n=>inner ℝ a (w n)) atTop (𝓝 (inner ℝ a w₀))):=by
  obtain ⟨A,D,hA,hD,hE⟩:=actualRankResolvent_gradientLpEnergyUniform_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos hm
  choose u J hu hJ hMass hEnergy hForm hJb hPwr using fun n=>hE (rankResolventScale n) (rankResolventScale_pos n) (rankResolventScale_le n)
  choose v F hF hv hV using fun n=>lineJumpGraph_exists true ρ hρ hρ1 S hS0 p hp hpos L (by omega) hZ _ (hu n)
  choose w G hG hw hW using fun n=>lineJumpGraph_exists false ρ hρ hρ1 S hS0 p hp hpos L (by omega) hZ _ (hJ n)
  let K:=readyGlobalPowerBound ρ A D (3/2:ℝ)
  let B:=2*rankDualEnergyConstant_general S p δ L/δ
  let E:=(2*δ+2*restoreEnergyConstant_general S p δ L)*B/δ
  let C:=‖actualRankFluxToLp ρ hρ hρ1 S p 0‖+Real.sqrt (8*rankFluxConstantB_general S p δ L*rankDualEnergyConstant_general S p δ L/δ^2)
  have hB:0≤B:=by unfold B;exact div_nonneg (mul_nonneg (by norm_num) (rankDualEnergyConstant_nonneg_general S p δ _)) hδ.le
  have hE0:0≤E:=by
    have hr:0≤restoreEnergyConstant_general S p δ L:=by
      unfold restoreEnergyConstant_general
      exact mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun z hz=>mul_nonneg (hp z) (sq_nonneg _)) (sq_nonneg _)) (by positivity)) (generalRankCost_nonneg S p δ _)
    unfold E;positivity
  have hC:0≤C:=by unfold C;positivity
  have hPwr':∀n,(∫η,|(orderRerootHilbert ρ hρ hρ1 1 (u n)-u n) η|^(3/2:ℝ)∂palmMeasure ρ hρ hρ1)≤K.toReal:=fun n=>
    Lp_two_rpow_integral_bound _ _ _ (by norm_num) (by norm_num) K (hPwr n _ (by norm_num) (by norm_num)).2 (hPwr n _ (by norm_num) (by norm_num)).1
  have hVb:∀n,‖v n‖≤Real.sqrt (2*B):=by
    intro n
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [hV n]
    linarith only [hEnergy n]
  have hWb:∀n,‖w n‖≤Real.sqrt (2*E):=by
    intro n
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [hW n]
    linarith only [hForm n]
  obtain ⟨d,J₀,v₀,w₀,φ,hφ,hd,hJ₀,hv₀,hw₀⟩:=jointWeakL1ThreeHilbertSubsequence (palmMeasure ρ hρ hρ1) (fun n=>orderRerootHilbert ρ hρ hρ1 1 (u n)-u n) J v w K.toReal C (Real.sqrt (2*B)) (Real.sqrt (2*E)) ENNReal.toReal_nonneg hC (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hPwr' hJb hVb hWb
  have hm0:Tendsto (fun n=>rankResolventScale n•u n) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hN(n:ℕ):‖rankResolventScale n•u n‖≤Real.sqrt (rankResolventScale n*B):=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (rankResolventScale_pos _)]
      apply (Real.le_sqrt (mul_nonneg (rankResolventScale_pos n).le (norm_nonneg _)) (mul_nonneg (rankResolventScale_pos n).le hB)).mpr
      have H:=mul_le_mul_of_nonneg_left (hMass n) (rankResolventScale_pos n).le
      change rankResolventScale n*(rankResolventScale n*‖u n‖^2)≤rankResolventScale n*B at H
      nlinarith only [H]
    have E: Tendsto (fun n=>Real.sqrt (rankResolventScale n*B)) atTop (𝓝 0):=by
      have H:=Real.continuous_sqrt.continuousAt.tendsto.comp (rankResolventScale_tendsto.mul_const B)
      simpa [Function.comp_def] using H
    exact squeeze_zero (fun _=>norm_nonneg _) hN E
  refine ⟨rankResolventScale ∘ φ,fun n=>⟨rankResolventScale_pos _,rankResolventScale_le _⟩,rankResolventScale_tendsto.comp hφ.tendsto_atTop,u ∘ φ,J ∘ φ,v ∘ φ,w ∘ φ,d,J₀,v₀,w₀,hm0.comp hφ.tendsto_atTop,?_,hd,hJ₀,hv₀,hw₀⟩
  intro n
  exact ⟨hu _,hJ _,F (φ n),G (φ n),hF _,hG _,hv _,hw _⟩
#print axioms actualRankWeakResolvent_sequence_general
end
end ASEP1D
