import ASEPActualPalmGraphResolventCoercive
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmCylinderGraph (ρ:ℝ) (p:Fin 4→ℝ):Submodule ℂ (GlobalCloudL2×GlobalCloudL2):=
  Submodule.span ℂ {z|∃(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
    z=(actualPalmCylinderLp V g hG,actualPalmCylinderGeneratorLp ρ p V g hG)}

theorem actualPalmCylinderGraphResolventImage (ρ:ℝ) (p:Fin 4→ℝ) (lam:ℝ):
    Submodule.map (actualPalmGraphResolventMap lam).toLinearMap (actualPalmCylinderGraph ρ p)=
      actualPalmCylinderResolventRange ρ p lam:=by
  unfold actualPalmCylinderGraph actualPalmCylinderResolventRange
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨z,⟨V,g,hG,rfl⟩,rfl⟩
    exact ⟨V,g,hG,rfl⟩
  · rintro ⟨V,g,hG,rfl⟩
    exact ⟨_,⟨V,g,hG,rfl⟩,rfl⟩

theorem actualPalmClosedDissipativeGraphResolventAntilipschitz (lam:ℝ) (hlam:0<lam)
    (G:Submodule ℂ (GlobalCloudL2×GlobalCloudL2))
    (hd:∀z∈G,(inner ℂ z.1 z.2).re≤0):
    AntilipschitzWith (⟨max (1/lam) 2,le_trans (by norm_num:0≤(2:ℝ)) (le_max_right _ _)⟩:NNReal)
      (fun z:G=>actualPalmGraphResolventMap lam z.1):=by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  change dist x.1 y.1≤_ * dist _ _
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact actualPalmDissipativeGraphNormCoercivity lam hlam (x.1-y.1) (hd _ (G.sub_mem x.2 y.2))

theorem actualPalmGraphCoreFromDenseResolvent (ρ:ℝ) (p:Fin 4→ℝ) (lam:ℝ) (hlam:0<lam)
    (G:Submodule ℂ (GlobalCloudL2×GlobalCloudL2)) (hG:IsClosed (G:Set (GlobalCloudL2×GlobalCloudL2)))
    (hsub:actualPalmCylinderGraph ρ p≤G) (hd:∀z∈G,(inner ℂ z.1 z.2).re≤0)
    (hrange:(actualPalmCylinderResolventRange ρ p lam).topologicalClosure=⊤):
    (actualPalmCylinderGraph ρ p).topologicalClosure=G:=by
  let H:=(actualPalmCylinderGraph ρ p).topologicalClosure
  have hHG:H≤G:=Submodule.topologicalClosure_minimal _ hsub hG
  have hH:∀z∈H,(inner ℂ z.1 z.2).re≤0:=fun z hz=>hd z (hHG hz)
  haveI:IsClosed (H:Set (GlobalCloudL2×GlobalCloudL2)):=Submodule.isClosed_topologicalClosure _
  haveI:CompleteSpace H:=IsClosed.completeSpace_coe
  let T:=fun z:H=>actualPalmGraphResolventMap lam z.1
  have hT:AntilipschitzWith (⟨max (1/lam) 2,le_trans (by norm_num:0≤(2:ℝ)) (le_max_right _ _)⟩:NNReal) T:=
    actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam H hH
  have htcont:UniformContinuous T:=(actualPalmGraphResolventMap lam).uniformContinuous.comp uniformContinuous_subtype_val
  have hclosed:IsClosed (Set.range T):=hT.isClosed_range htcont
  have hcontain:(actualPalmCylinderResolventRange ρ p lam:Set GlobalCloudL2)⊆Set.range T:=by
    intro z hz
    rw [←actualPalmCylinderGraphResolventImage] at hz
    obtain ⟨a,ha,he⟩:=Submodule.mem_map.mp hz
    exact ⟨⟨a,Submodule.le_topologicalClosure _ ha⟩,he⟩
  have hon:∀z:GlobalCloudL2,z∈Set.range T:=by
    intro z
    apply closure_minimal hcontain hclosed
    change z∈((actualPalmCylinderResolventRange ρ p lam).topologicalClosure:Set GlobalCloudL2)
    rw [hrange]
    simp
  apply le_antisymm hHG
  intro z hz
  obtain ⟨w,hw⟩:=hon (actualPalmGraphResolventMap lam z)
  have hi:=actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam G hd |>.injective
  have hEq:(⟨w.1,hHG w.2⟩:G)=⟨z,hz⟩:=hi hw
  have he:w.1=z:=congrArg Subtype.val hEq
  rw [←he]
  exact w.2

#print axioms actualPalmCylinderGraphResolventImage
#print axioms actualPalmClosedDissipativeGraphResolventAntilipschitz
#print axioms actualPalmGraphCoreFromDenseResolvent
end
end ASEPTwoPin
