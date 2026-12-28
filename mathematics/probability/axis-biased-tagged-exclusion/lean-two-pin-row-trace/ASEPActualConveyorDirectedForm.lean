import ASEPActualConveyorTriangularBound
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

abbrev CloudIndex := Σ _ : Finset Site, ℤ

def directedList (S:Finset (Finset Site)) : Finset CloudIndex := by
  classical
  exact (S.sigma (fun C=>conveyorIndices C)).filter (fun e=>conveyorSite (e.2+1)∉e.1)

def formJ (f g:Finset Site→ℂ) (S:Finset (Finset Site)) : ℂ :=
  ∑ e∈directedList S,star (g e.1)*(f (swapSet (conveyorSite e.2) (conveyorSite (e.2+1)) e.1)-f e.1)

def completeInitialClouds (S:Finset (Finset Site)) : Finset (Finset Site) :=
  S∪(directedList S).image (fun e=>cloudUndo e.2 e.1)

theorem completeInitial_card (n:ℕ) (S:Finset (Finset Site)) (hS:∀ B∈S,B.card=n) :
    ∀ B∈completeInitialClouds S,B.card=n := by
  intro B hB
  rcases Finset.mem_union.mp hB with h|h
  · exact hS B h
  · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨he₁,he₂⟩:=Finset.mem_filter.mp he
    have hc:=hS _ (Finset.mem_sigma.mp he₁).1
    have hcut:=cloudCut_undo e.2 e.1 he₂
    have hcard:=cloudCut_card e.2 (cloudUndo e.2 e.1)
    rw [hcut] at hcard
    exact hcard.symm.trans hc

def completePaths (S:Finset (Finset Site)) : Finset CloudIndex := (completeInitialClouds S).sigma (fun B=>conveyorIndices B)

def pathToDirected (e:CloudIndex) : CloudIndex := ⟨cloudCut e.2 e.1,e.2⟩

theorem pathToDirected_inj : Function.Injective pathToDirected := by
  intro e g h
  rcases e with ⟨B,x⟩;rcases g with ⟨C,y⟩
  have hidx:=congrArg (fun e:CloudIndex=>e.2) h
  have hc:=congrArg (fun e:CloudIndex=>e.1) h
  change x=y at hidx;subst y
  change cloudCut x B=cloudCut x C at hc
  have hh:=congrArg (cloudUndo x) hc
  simp only [cloudUndo_cut] at hh;subst C;rfl

theorem actualJPathSum (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hsupp:∀ C∉S,g C=0) :
    (∑ B∈completeInitialClouds S,∑ x∈conveyorIndices B,star (g (cloudCut x B))*cutDiff f B x)=formJ f g S := by
  classical
  let F:Finset CloudIndex:=(completePaths S).filter (fun e=>cloudCut e.2 e.1∈S)
  have he : ∑ e∈F,star (g (cloudCut e.2 e.1))*cutDiff f e.1 e.2=
      ∑ e∈completePaths S,star (g (cloudCut e.2 e.1))*cutDiff f e.1 e.2 := by
    simp only [F,Finset.sum_filter]
    apply Finset.sum_congr rfl;intro e he
    split_ifs with h
    · rfl
    · rw [hsupp _ h];simp
  have hs : (∑ e∈completePaths S,star (g (cloudCut e.2 e.1))*cutDiff f e.1 e.2)=∑ B∈completeInitialClouds S,∑ x∈conveyorIndices B,star (g (cloudCut x B))*cutDiff f B x :=
    Finset.sum_sigma (completeInitialClouds S) (fun B=>conveyorIndices B) (fun e:CloudIndex=>star (g (cloudCut e.2 e.1))*cutDiff f e.1 e.2)
  rw [←hs,←he]
  unfold formJ
  apply Finset.sum_bij (fun e _=>pathToDirected e)
  · intro e he
    obtain ⟨hp,hS⟩:=Finset.mem_filter.mp he
    obtain ⟨hB,hx⟩:=Finset.mem_sigma.mp hp
    unfold directedList
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sigma.mpr ⟨hS,?_⟩,cloudCut_missing _ _⟩
    exact (conveyorIndices_mem _ _).mpr ((cloudCut_active _ _).mpr ((conveyorIndices_mem _ _).mp hx))
  · intro e he g hg h;exact pathToDirected_inj h
  · intro d hd
    obtain ⟨hC,hy⟩:=Finset.mem_filter.mp hd
    obtain ⟨hS,hx⟩:=Finset.mem_sigma.mp hC
    let B:=cloudUndo d.2 d.1
    let e:CloudIndex:=⟨B,d.2⟩
    have hh:cloudCut d.2 B=d.1:=cloudCut_undo _ _ hy
    have hB:B∈completeInitialClouds S:=Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d,hd,rfl⟩))
    have ha:conveyorSite d.2∈cloudCut d.2 B:=by rw [hh];exact (conveyorIndices_mem _ _).mp hx
    have hidx:d.2∈conveyorIndices B:=(conveyorIndices_mem _ _).mpr ((cloudCut_active _ _).mp ha)
    refine ⟨e,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hB,hidx⟩,by change cloudCut d.2 B∈S; rwa [hh]⟩
    · rcases d with ⟨C,x⟩
      change (⟨cloudCut x (cloudUndo x C),x⟩:CloudIndex)=⟨C,x⟩
      rw [cloudCut_undo x C hy]
  · intro e he
    change star (g (cloudCut e.2 e.1))*cutDiff f e.1 e.2=star (g (cloudCut e.2 e.1))*(f (swapSet (conveyorSite e.2) (conveyorSite (e.2+1)) (cloudCut e.2 e.1))-f (cloudCut e.2 e.1))
    rw [cutDiff,cloudCut_step]

/-- Actual finite-support form comparison against the directed single-exchange chain, with degree-linear sector-sized bound. -/
theorem actualConveyorDirectedFormComparison (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hcard:∀ B∈S,B.card=n) (hsupp:∀ B∉S,g B=0) :
    ENNReal.ofReal (‖(∑ B∈S,star (g B)*(f (successorCloud B)-f B))-formJ f g S‖^2)≤
      (n:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f := by
  have hP : (∑ B∈S,star (g B)*(f (successorCloud B)-f B))=∑ B∈completeInitialClouds S,star (g B)*(f (successorCloud B)-f B):=by
    apply Finset.sum_subset (fun B hB=>Finset.mem_union.mpr (Or.inl hB))
    intro B hB hBS;rw [hsupp B hBS];simp
  rw [hP,←actualJPathSum f g S hsupp]
  exact actualConveyorFormResidualFinite n f g (completeInitialClouds S) (completeInitial_card n S hcard)

#print axioms actualJPathSum
#print axioms actualConveyorDirectedFormComparison
end
end ASEPTwoPin
