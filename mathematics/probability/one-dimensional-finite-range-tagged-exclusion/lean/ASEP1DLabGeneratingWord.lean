import ASEP1DLabBlockAverageCylinder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labPositiveSteps (S:Finset ℤ) (p:ℤ→ℝ):Set ℤ:={z|z∈S∧0<p z}
def labSignedPositive (S:Finset ℤ) (p:ℤ→ℝ) (z:ℤ):Prop:=
  z∈labPositiveSteps S p∨ -z∈labPositiveSteps S p
theorem labSignedPositive_neg (S:Finset ℤ) (p:ℤ→ℝ) (z:ℤ):
    labSignedPositive S p (-z)↔labSignedPositive S p z:=by simp [labSignedPositive,or_comm]
theorem labGeneratingWord (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤):
    ∃l:List ℤ,l.sum=1∧∀z∈l,labSignedPositive S p z:=by
  have h:(1:ℤ)∈AddSubgroup.closure (labPositiveSteps S p):=by rw [hgen];trivial
  exact AddSubgroup.closure_induction
    (p:=fun x _=>∃l:List ℤ,l.sum=x∧∀z∈l,labSignedPositive S p z)
    (fun x hx=>⟨[x],by simp,by intro z hz;simp at hz;subst z;exact Or.inl hx⟩)
    ⟨[],by simp,by simp⟩
    (fun x y hx hy ⟨u,hu,hU⟩ ⟨v,hv,hV⟩=>⟨u++v,by rw [List.sum_append,hu,hv],by intro z hz;rcases List.mem_append.mp hz with h|h;exact hU z h;exact hV z h⟩)
    (fun x hx ⟨u,hu,hU⟩=>⟨u.map (fun z=> -z),by rw [←List.sum_neg,hu],by intro z hz;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hz;exact (labSignedPositive_neg S p y).mpr (hU y hy)⟩) h

theorem labGeneratingWord_uniformRate (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤):
    ∃l:List ℤ,∃δ:ℝ,0<δ∧l.sum=1∧∀z∈l,(z∈S∧δ≤p z)∨(-z∈S∧δ≤p (-z)):=by
  obtain ⟨l,hl,hL⟩:=labGeneratingWord S p hgen
  have H(u:List ℤ)(hu:∀z∈u,labSignedPositive S p z):
      ∃δ:ℝ,0<δ∧∀z∈u,(z∈S∧δ≤p z)∨(-z∈S∧δ≤p (-z)):=by
    induction u with
    | nil=>exact ⟨1,by norm_num,by simp⟩
    | cons z u ih=>
      obtain ⟨δ,hδ,hU⟩:=ih (fun w hw=>hu w (List.mem_cons_of_mem _ hw))
      have hz:=hu z List.mem_cons_self
      rcases hz with ⟨hz,hp⟩|⟨hz,hp⟩
      · refine ⟨min δ (p z),lt_min hδ hp,?_⟩
        intro w hw;rcases List.mem_cons.mp hw with rfl|hw
        · exact Or.inl ⟨hz,min_le_right _ _⟩
        · rcases hU w hw with ⟨hm,hp⟩|⟨hm,hp⟩
          · exact Or.inl ⟨hm,(min_le_left _ _).trans hp⟩
          · exact Or.inr ⟨hm,(min_le_left _ _).trans hp⟩
      · refine ⟨min δ (p (-z)),lt_min hδ hp,?_⟩
        intro w hw;rcases List.mem_cons.mp hw with rfl|hw
        · exact Or.inr ⟨hz,min_le_right _ _⟩
        · rcases hU w hw with ⟨hm,hp⟩|⟨hm,hp⟩
          · exact Or.inl ⟨hm,(min_le_left _ _).trans hp⟩
          · exact Or.inr ⟨hm,(min_le_left _ _).trans hp⟩
  obtain ⟨δ,hδ,Hδ⟩:=H l hL
  exact ⟨l,δ,hδ,hl,Hδ⟩
#print axioms labSignedPositive_neg
#print axioms labGeneratingWord
#print axioms labGeneratingWord_uniformRate
end
end ASEP1D
