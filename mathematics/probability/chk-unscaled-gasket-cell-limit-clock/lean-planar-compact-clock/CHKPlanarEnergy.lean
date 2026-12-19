import CHKPlanarEdges
import CHKPlanarTriangle
open Set
open scoped ENNReal
namespace CHKClock

theorem wedgeLex_asymm {u v : WedgeVertex} (h : lexIncreasing u v) : ¬lexIncreasing v u := by
  unfold lexIncreasing at *
  omega

def wedgeAdjacent (p : WedgeVertex × WedgeVertex) : Prop :=
  displacementSq (pairAsNode p.1) (pairAsNode p.2)=1

theorem wedgeAdjacent_swap (p : WedgeVertex × WedgeVertex) :
    wedgeAdjacent p.swap ↔ wedgeAdjacent p := by
  change displacementSq (pairAsNode p.2) (pairAsNode p.1)=1 ↔ _
  rw [displacement_symm]
  rfl

theorem wedgeAdjacent_ne (p : WedgeVertex × WedgeVertex) (h : wedgeAdjacent p) : p.1≠p.2 := by
  rcases p with ⟨u,v⟩
  intro he
  change u=v at he
  subst v
  simp [wedgeAdjacent,displacementSq] at h

noncomputable def orientedEdgeEquiv :
    ({p // EdgeForward p} × Bool) ≃ {p // wedgeAdjacent p} := by
  classical
  let F (b : {p // EdgeForward p} × Bool) : {p // wedgeAdjacent p} :=
    ⟨if b.2 then b.1.val else b.1.val.swap,by
      cases b.2 <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        first | exact b.1.property.1 | exact (wedgeAdjacent_swap _).2 b.1.property.1⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ he
    have hv := congrArg Subtype.val he
    cases i <;> cases j <;> simp only [F,Bool.false_eq_true,if_false,if_true] at hv
    · have h := congrArg Prod.swap hv
      simp only [Prod.swap_swap] at h
      cases Subtype.ext h
      rfl
    · exfalso
      apply wedgeLex_asymm a.property.2
      change lexIncreasing a.val.swap.1 a.val.swap.2
      rw [hv]
      exact b.property.2
    · exfalso
      apply wedgeLex_asymm b.property.2
      change lexIncreasing b.val.swap.1 b.val.swap.2
      rw [← hv]
      exact a.property.2
    · cases Subtype.ext hv
      rfl
  · intro p
    rcases lexTrichotomy p.val.1 p.val.2 with h | h | h
    · exact ⟨⟨⟨p.val,p.property,h⟩,true⟩,rfl⟩
    · exact False.elim (wedgeAdjacent_ne _ p.property h)
    · exact ⟨⟨⟨p.val.swap,(wedgeAdjacent_swap _).2 p.property,h⟩,false⟩,
        Subtype.ext (Prod.swap_swap _)⟩

noncomputable def planarEdgeSquare (u : ConeNode 2→ℝ) (p : WedgeVertex×WedgeVertex) : ℝ≥0∞ :=
  ENNReal.ofReal ((u (pairAsNode p.1)-u (pairAsNode p.2))^2)

theorem planarEdgeSquare_swap (u : ConeNode 2→ℝ) (p : WedgeVertex×WedgeVertex) :
    planarEdgeSquare u p.swap = planarEdgeSquare u p := by
  unfold planarEdgeSquare
  congr 1
  change (u (pairAsNode p.2)-u (pairAsNode p.1))^2 =
    (u (pairAsNode p.1)-u (pairAsNode p.2))^2
  ring

theorem planar_cone_energy (u : ConeNode 2→ℝ) :
    coneEnergy u = ∑' i : Fin 3 × WedgeVertex, planarEdgeSquare u (edgeVertices i) := by
  classical
  unfold coneEnergy
  rw [← ENNReal.tsum_prod]
  rw [← ((wedgeNodeEquiv).prodCongr (wedgeNodeEquiv)).tsum_eq]
  have hs : (fun p : WedgeVertex×WedgeVertex => edgeContribution u (pairAsNode p.1) (pairAsNode p.2)) =
      {p | wedgeAdjacent p}.indicator (fun p => ENNReal.ofReal
         (((u (pairAsNode p.1)-u (pairAsNode p.2))^2)/2)) := by
    funext p
    simp [edgeContribution,wedgeAdjacent,indicator_apply]
  change (∑' p : WedgeVertex×WedgeVertex, edgeContribution u (pairAsNode p.1) (pairAsNode p.2)) = _
  rw [hs,← tsum_subtype]
  change (∑' p : {p // wedgeAdjacent p}, ENNReal.ofReal
      (((u (pairAsNode p.val.1)-u (pairAsNode p.val.2))^2)/2)) = _
  rw [← orientedEdgeEquiv.tsum_eq,ENNReal.tsum_prod']
  have hd (p : {p // EdgeForward p}) :
      (∑' b : Bool, ENNReal.ofReal (((u (pairAsNode (orientedEdgeEquiv (p,b)).val.1) -
        u (pairAsNode (orientedEdgeEquiv (p,b)).val.2))^2)/2)) = planarEdgeSquare u p.val := by
    rw [tsum_fintype,Fintype.sum_bool]
    change ENNReal.ofReal (((u (pairAsNode p.val.1)-u (pairAsNode p.val.2))^2)/2)+
      ENNReal.ofReal (((u (pairAsNode p.val.2)-u (pairAsNode p.val.1))^2)/2)=planarEdgeSquare u p.val
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),planarEdgeSquare]
    congr 1
    ring
  simp_rw [hd]
  exact (forwardEdgeEquiv.tsum_eq (fun p => planarEdgeSquare u p.val)).symm
end CHKClock
