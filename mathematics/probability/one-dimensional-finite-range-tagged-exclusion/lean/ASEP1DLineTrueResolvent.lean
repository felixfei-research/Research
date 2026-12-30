import ASEP1DLineClosedGeneratorGraph
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def lineCylinderResolventRange (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (lam:ℝ):Submodule ℝ (LineL2 ρ hρ hρ1):=
  Submodule.map (realGraphResolventMap (LineL2 ρ hρ hρ1) lam).toLinearMap (lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1)
theorem lineCylinderResolventRange_leCore (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (lam:ℝ):
    lineCylinderResolventRange m S hS p hp L hL hZ ρ hρ hρ1 lam≤lineCylinderL2Core ρ hρ hρ1:=by
  intro f hf
  obtain ⟨a,ha,rfl⟩:=Submodule.mem_map.mp hf
  obtain ⟨F,rfl⟩:=ha
  exact (lineCylinderL2Core ρ hρ hρ1).sub_mem ((lineCylinderL2Core ρ hρ hρ1).smul_mem lam ⟨F,rfl⟩) ⟨lineGeneratorLinear m S hS p hp L hL hZ F,rfl⟩
theorem lineCylinderResolventRange_denseCore (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (lam:ℝ) (hlam:0<lam):
    (lineCylinderResolventRange m S hS p hp L (by omega) hZ ρ hρ hρ1 lam).topologicalClosure=(lineCylinderL2Core ρ hρ hρ1).topologicalClosure:=by
  let R:=lineCylinderResolventRange m S hS p hp L (by omega) hZ ρ hρ hρ1 lam
  let K:=(lineCylinderL2Core ρ hρ hρ1).topologicalClosure
  let H:=R.topologicalClosure
  have hHK:H≤K:=Submodule.topologicalClosure_minimal _ ((lineCylinderResolventRange_leCore m S hS p hp L (by omega) hZ ρ hρ hρ1 lam).trans (Submodule.le_topologicalClosure _)) (Submodule.isClosed_topologicalClosure _)
  apply le_antisymm hHK
  intro f hf
  haveI:IsClosed (H:Set (LineL2 ρ hρ hρ1)):=Submodule.isClosed_topologicalClosure _
  haveI:CompleteSpace H:=IsClosed.completeSpace_coe
  let y:=H.orthogonalProjection f
  let h:=f-y.1
  have hh:h∈K:=K.sub_mem hf (hHK y.2)
  have ho:h∈Hᗮ:=Submodule.sub_orthogonalProjection_mem_orthogonal (K:=H) f
  have hR:h∈Rᗮ:=(Submodule.orthogonal_le (Submodule.le_topologicalClosure R)) ho
  have hRec(F:LineCylinderSpace):inner ℝ h (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L (by omega) hZ F))=lam*inner ℝ h (lineCylinderToLp ρ hρ hρ1 F):=by
    let a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1:=(lineCylinderToLp ρ hρ hρ1 F,lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L (by omega) hZ F))
    have ha:a∈lineGeneratorGraph m S hS p hp L (by omega) hZ ρ hρ hρ1:=⟨F,rfl⟩
    have hRa:realGraphResolventMap _ lam a∈R:=Submodule.mem_map.mpr ⟨a,ha,rfl⟩
    have H0:inner ℝ h (realGraphResolventMap _ lam a)=0:=by rw [real_inner_comm];exact hR _ hRa
    change inner ℝ h (lam•a.1-a.2)=0 at H0
    rw [inner_sub_right,real_inner_smul_right,sub_eq_zero] at H0
    exact H0.symm
  have H0:=lineResolvent_orthogonalZero m S hS ρ hρ hρ1 p hp hpos L hL hZ lam hlam h hh hRec
  have he:f=y.1:=sub_eq_zero.mp H0
  rw [he]
  exact y.2
theorem realGraphClosedRange {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G:Submodule ℝ (E×E)) (hG:IsClosed (G:Set (E×E))) (hd:∀a∈G,inner ℝ a.1 a.2≤0) (lam:ℝ) (hlam:0<lam):
    IsClosed (Set.range (fun a:G=>realGraphResolventMap E lam a.1)):=by
  haveI:CompleteSpace G:=IsClosed.completeSpace_coe
  have hT:=realGraphResolvent_antilipschitz lam hlam G hd
  have hcont:UniformContinuous (fun a:G=>realGraphResolventMap E lam a.1):=(realGraphResolventMap E lam).uniformContinuous.comp uniformContinuous_subtype_val
  exact hT.isClosed_range hcont
theorem lineTrueResolvent_exists (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (lam:ℝ) (hlam:0<lam)
    (f:LineL2 ρ hρ hρ1) (hf:f∈(lineCylinderL2Core ρ hρ hρ1).topologicalClosure):
    ∃a∈(lineGeneratorGraph m S hS p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure,lam•a.1-a.2=f:=by
  let G:=(lineGeneratorGraph m S hS p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure
  let T:=fun a:G=>realGraphResolventMap (LineL2 ρ hρ hρ1) lam a.1
  have hd:∀a∈G,inner ℝ a.1 a.2≤0:=fun a ha=>lineClosedGraph_dissipative m S hS ρ hρ hρ1 p hp hpos L (by omega) hZ a ha
  have hclosed:IsClosed (Set.range T):=realGraphClosedRange G (Submodule.isClosed_topologicalClosure _) hd lam hlam
  let R:=lineCylinderResolventRange m S hS p hp L (by omega) hZ ρ hρ hρ1 lam
  have hsub:(R:Set _ )⊆Set.range T:=by
    intro f hf
    obtain ⟨a,ha,rfl⟩:=Submodule.mem_map.mp hf
    exact ⟨⟨a,Submodule.le_topologicalClosure _ ha⟩,rfl⟩
  have hR:f∈R.topologicalClosure:=by
    change f∈(lineCylinderResolventRange m S hS p hp L (by omega) hZ ρ hρ hρ1 lam).topologicalClosure
    rw [lineCylinderResolventRange_denseCore m S hS ρ hρ hρ1 p hp hpos L hL hZ lam hlam]
    exact hf
  obtain ⟨a,ha⟩:=closure_minimal hsub hclosed hR
  exact ⟨a.1,a.2,ha⟩
#print axioms lineCylinderResolventRange_leCore
#print axioms lineCylinderResolventRange_denseCore
#print axioms realGraphClosedRange
#print axioms lineTrueResolvent_exists
end
end ASEP1D
