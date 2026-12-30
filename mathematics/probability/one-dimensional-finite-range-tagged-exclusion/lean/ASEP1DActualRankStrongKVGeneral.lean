import ASEP1DActualRankStrongKV
import ASEP1DActualRankStrongGradientGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankStrongKV_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃U:Set.Ioi (0:ℝ)→LineL2 ρ hρ hρ1,∃J:Set.Ioi (0:ℝ)→LineJumpL2 ρ hρ hρ1 S,∃j₀:LineJumpL2 ρ hρ hρ1 S,
      j₀∈(LinearMap.range (lineJumpLinear true ρ hρ hρ1 S hS0 p L hZ)).topologicalClosure∧
      (∀s:Set.Ioi (0:ℝ),(U s,(s:ℝ)•U s-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
        (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
        ∃F:ℕ→LineCylinderSpace,
          Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (F k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L (by omega) hZ (F k)))) atTop
           (𝓝 (U s,(s:ℝ)•U s-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)))∧
          Tendsto (fun k=>lineJumpVector true ρ hρ hρ1 S hS0 p L hZ (F k)) atTop (𝓝 (J s)))∧
      Tendsto (fun s:Set.Ioi (0:ℝ)=>Real.sqrt (s:ℝ)*‖U s‖) (Filter.comap Subtype.val (𝓝 (0:ℝ))) (𝓝 0)∧
      Tendsto J (Filter.comap Subtype.val (𝓝 (0:ℝ))) (𝓝 j₀):=by
  let b:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)
  choose U W hU hW hEn hWb using fun s:Set.Ioi (0:ℝ)=>actualRankAmbientResolvent_exists_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos s.1 s.2
  choose J F hF hJ hE using fun s:Set.Ioi (0:ℝ)=>lineJumpGraph_exists true ρ hρ hρ1 S hS0 p hp hpos L (by omega) hZ (U s,s.1•U s-b) (hU s)
  obtain ⟨j₀,hj₀,hStrong⟩:=actualRankResolvent_strongGradientLimit_general ρ hρ hρ1 S p hp δ hδ hControl hS0 hsym L hL hZ hpos hm
  have hLam:Tendsto (Subtype.val:Set.Ioi (0:ℝ)→ℝ) (Filter.comap Subtype.val (𝓝 (0:ℝ))) (𝓝 0):=tendsto_comap
  have h:=hStrong (Filter.comap Subtype.val (𝓝 (0:ℝ))) Subtype.val U J F (fun s=>s.2) hLam hF hJ
  exact ⟨U,J,j₀,hj₀,fun s=>⟨hU s,F s,hF s,hJ s⟩,h.1,h.2⟩
#print axioms actualRankStrongKV_general
end
end ASEP1D
