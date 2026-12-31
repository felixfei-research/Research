import OseenActualMollifierGradient
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
theorem compact_weak_H10 (v:V→V) (J:V→M) (K:Set V) (hK:IsCompact K) (hKB:K⊆Ball)
    (hv:∀ i,L2mem (fun x=>v x i)) (hJ:∀ i j,L2mem (fun x=>J x i j))
    (hvs:∀ i,support (fun x=>v x i)⊆K)
    (hw:∀ i j,weakPartial (fun x=>v x i) (fun x=>J x i j) j):
    ordinaryH10 v J := by
  have hB:IsOpen Ball := by
    have he:Ball={x|r2 x<1}:=rfl
    rw [he];exact isOpen_lt r2_contDiff.continuous continuous_const
  obtain ⟨δ,hδ,hδK⟩:=hK.exists_cthickening_subset_open hB hKB
  let a(n:ℕ)(x:V):V:=fun i=>mollify δ hδ n (fun x=>v x i) x
  have hs(n:ℕ)(i:Fin 3):tsupport (fun x=>a n x i)⊆cthickening δ K:=
    mollify_tsupport δ hδ n _ hK (hvs i)
  have hcomp(n:ℕ):ordinaryBallCore (a n) := by
    refine ⟨fun i=>mollify_smooth δ hδ n _ (l2_loc _ (hv i)),fun i=>hK.cthickening.of_isClosed_subset (isClosed_tsupport _) (hs n i),?_⟩
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact hδK (hs n i hi)
  refine ⟨a,hcomp,fun i=>mollify_L2 δ hδ _ (hv i),?_⟩
  intro i j
  apply (mollify_L2 δ hδ _ (hJ i j)).congr
  · intro n
    apply Eventually.of_forall
    intro x
    exact (mollify_derivative δ hδ n _ _ (hv i) (hJ i j) j (hw i j) x).symm
  · exact EventuallyEq.rfl
#print axioms compact_weak_H10
end OseenStability
