import ASEPActualPalmVerticalTranslationFormResidual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

abbrev actualVCloudIndex:=Σ _:Finset Site,Site

def actualVDirectedList (S:Finset (Finset Site)):Finset actualVCloudIndex:=
  (S.sigma id).filter (fun e=>ty e.2∉e.1)

def actualVFormJ (f g:Finset Site→ℂ) (S:Finset (Finset Site)):ℂ:=
  ∑e∈actualVDirectedList S,star (g e.1)*(f (swapSet e.2 (ty e.2) e.1)-f e.1)

def actualVCompleteInitial (S:Finset (Finset Site)):Finset (Finset Site):=
  S∪(actualVDirectedList S).image (fun e=>vCloudUndo e.2 e.1)

theorem actualVCompleteInitialCard (n:ℕ) (S:Finset (Finset Site)) (hS:∀B∈S,B.card=n):
    ∀B∈actualVCompleteInitial S,B.card=n:=by
  intro B hB
  rcases Finset.mem_union.mp hB with h|h
  · exact hS B h
  · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨he₁,he₂⟩:=Finset.mem_filter.mp he
    have hc:=hS _ (Finset.mem_sigma.mp he₁).1
    have hcut:=vCloudCut_undo e.2 e.1 he₂
    have hcard:=vCloudCut_card e.2 (vCloudUndo e.2 e.1)
    rw [hcut] at hcard
    exact hcard.symm.trans hc

def actualVCompletePaths (S:Finset (Finset Site)):Finset actualVCloudIndex:=(actualVCompleteInitial S).sigma id

def actualVPathToDirected (e:actualVCloudIndex):actualVCloudIndex:=⟨vCloudCut e.2 e.1,e.2⟩

theorem actualVPathToDirectedInj:Function.Injective actualVPathToDirected:=by
  intro e g h
  rcases e with ⟨B,x⟩;rcases g with ⟨C,y⟩
  have hidx:=congrArg (fun e:actualVCloudIndex=>e.2) h
  have hc:=congrArg (fun e:actualVCloudIndex=>e.1) h
  change x=y at hidx;subst y
  change vCloudCut x B=vCloudCut x C at hc
  have hh:=congrArg (vCloudUndo x) hc
  simp only [vCloudUndo_cut] at hh;subst C;rfl

theorem actualVJPathSum (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hsupp:∀C∉S,g C=0):
    (∑B∈actualVCompleteInitial S,∑p∈B,star (g (vCloudCut p B))*vDiff f B p)=actualVFormJ f g S:=by
  let F:Finset actualVCloudIndex:=(actualVCompletePaths S).filter (fun e=>vCloudCut e.2 e.1∈S)
  have he:∑e∈F,star (g (vCloudCut e.2 e.1))*vDiff f e.1 e.2=
      ∑e∈actualVCompletePaths S,star (g (vCloudCut e.2 e.1))*vDiff f e.1 e.2:=by
    simp only [F,Finset.sum_filter]
    apply Finset.sum_congr rfl;intro e he
    split_ifs with h
    · rfl
    · rw [hsupp _ h];simp
  have hs:(∑e∈actualVCompletePaths S,star (g (vCloudCut e.2 e.1))*vDiff f e.1 e.2)=
      ∑B∈actualVCompleteInitial S,∑p∈B,star (g (vCloudCut p B))*vDiff f B p:=
    Finset.sum_sigma (actualVCompleteInitial S) id (fun e:actualVCloudIndex=>star (g (vCloudCut e.2 e.1))*vDiff f e.1 e.2)
  rw [←hs,←he]
  unfold actualVFormJ
  apply Finset.sum_bij (fun e _=>actualVPathToDirected e)
  · intro e he
    obtain ⟨hp,hS⟩:=Finset.mem_filter.mp he
    obtain ⟨hB,hx⟩:=Finset.mem_sigma.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sigma.mpr ⟨hS,?_⟩,vCloudCut_missing _ _⟩
    exact (vCloudCut_active _ _).mpr hx
  · intro e he g hg h;exact actualVPathToDirectedInj h
  · intro d hd
    obtain ⟨hC,hy⟩:=Finset.mem_filter.mp hd
    obtain ⟨hS,hx⟩:=Finset.mem_sigma.mp hC
    let B:=vCloudUndo d.2 d.1
    let e:actualVCloudIndex:=⟨B,d.2⟩
    have hh:vCloudCut d.2 B=d.1:=vCloudCut_undo _ _ hy
    have hB:B∈actualVCompleteInitial S:=Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d,hd,rfl⟩))
    have ha:d.2∈vCloudCut d.2 B:=by rw [hh];exact hx
    have hidx:d.2∈B:=(vCloudCut_active _ _).mp ha
    refine ⟨e,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hB,hidx⟩,by change vCloudCut d.2 B∈S;rwa [hh]⟩
    · rcases d with ⟨C,x⟩
      change (⟨vCloudCut x (vCloudUndo x C),x⟩:actualVCloudIndex)=⟨C,x⟩
      rw [vCloudCut_undo x C hy]
  · intro e he
    change star (g (vCloudCut e.2 e.1))*vDiff f e.1 e.2=
      star (g (vCloudCut e.2 e.1))*(f (swapSet e.2 (ty e.2) (vCloudCut e.2 e.1))-f (vCloudCut e.2 e.1))
    rw [vDiff,vCloudCut_step]

theorem actualVDirectedFormComparison (n:ℕ) (f g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hcard:∀B∈S,B.card=n) (hsupp:∀B∉S,g B=0):
    ENNReal.ofReal (‖(∑B∈S,star (g B)*(f (tyCloud B)-f B))-actualVFormJ f g S‖^2)≤
      (n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f:=by
  have hP:(∑B∈S,star (g B)*(f (tyCloud B)-f B))=∑B∈actualVCompleteInitial S,star (g B)*(f (tyCloud B)-f B):=by
    apply Finset.sum_subset (fun B hB=>Finset.mem_union.mpr (Or.inl hB))
    intro B hB hBS;rw [hsupp B hBS];simp
  rw [hP,←actualVJPathSum f g S hsupp]
  exact actualVFormResidualFinite n f g (actualVCompleteInitial S) (actualVCompleteInitialCard n S hcard)

#print axioms actualVJPathSum
#print axioms actualVDirectedFormComparison
end
end ASEPTwoPin
