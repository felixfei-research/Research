import EndoActualDirichletMass
import EndoRectMassCompact
import EndoPhysicalTilePullback
import EndoActualTileTrace

noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical

abbrev Point := ℝ × ℝ
abbrev H10 (Ω : Set Point) := endoGlobalHilbertGraph (endoDirichletGraph Ω)

instance (Ω : Set Point) : CompleteSpace (H10 Ω) :=
  (endo_global_hilbert_closed (endo_dirichlet_graph_closed Ω)).completeSpace_coe

/-- The physical weak Dirichlet graph is the actual closure of the
compactly supported smooth graph in global Lebesgue mass and gradient. -/
def mass (Ω : Set Point) : H10 Ω→L[ℝ] PlaneMass := endoGlobalMass (endoDirichletGraph Ω)
def grad (Ω : Set Point) : H10 Ω→L[ℝ] PlaneGrad := endoGlobalGradient (endoDirichletGraph Ω)

theorem graph_norm (Ω : Set Point) (u : H10 Ω) :
    ‖u‖^2=‖mass Ω u‖^2+‖grad Ω u‖^2 := endo_global_hilbert_norm _ u

def rectLift (x y a b : ℝ) : GradGraph→L[ℝ] EndoRectGraph a b :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((endoAffineGraphPullback (show (0:ℝ)<1 by norm_num) x y a b).prod
      (0 : GradGraph→L[ℝ] EndoBoundaryL2 a b))

theorem rectLift_mass (x y a b : ℝ) (u : GradGraph) :
    endoRectMassMap a b (rectLift x y a b u) =
    endoAffinePullback (show (0:ℝ)<1 by norm_num) x y a b u.1 := rfl

theorem rectLift_core {Ω : Set Point} {x y a b : ℝ} (ha:0<a) (hb:0<b)
    (hΩ:Ω⊆openRect x y a b) (u : GradGraph) (hu:u∈physicalDirCore Ω) :
    rectLift x y a b u∈endoRectCore a b := by
  obtain ⟨f,hf,hK,hs,h0,h1⟩:=hu
  let F:=f ∘ endoAffinePlacement x y 1
  have hf1:ContDiff ℝ 1 f:=hf.of_le (by simp)
  have hF:ContDiff ℝ 1 F:=hf1.comp (endo_affine_contDiff x y 1)
  refine ⟨F,hF,?_⟩
  have hP:=endo_affine_graph_pullback_core (show (0:ℝ)<1 by norm_num) x y a b u f hf1 h0 h1
  have hT : endoRectTraceMap a b (endoSmoothRectJet a b F hF)=0 := by
    change (endo_boundary_cont_memLp hF.continuous).toLp F=0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [(endo_boundary_cont_memLp hF.continuous).coeFn_toLp,endo_boundary_ae a b ha hb] with z hz hB
    rw [hz]
    by_contra hn
    have hh:=hΩ (hs (subset_tsupport f hn))
    have he : z∈Ioo 0 a ×ˢ Ioo 0 b := by
      change endoAffinePlacement x y 1 z∈openRect x y a b at hh
      simp only [endoAffinePlacement,openRect,mem_prod,mem_Ioo] at hh ⊢
      exact ⟨⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩,⟨by linarith [hh.2.1],by linarith [hh.2.2]⟩⟩
    exact hB.2 he
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · exact hP
  · exact hT.symm

theorem rectLift_closed {Ω : Set Point} {x y a b : ℝ} (ha:0<a) (hb:0<b)
    (hΩ:Ω⊆openRect x y a b) (u : GradGraph) (hu:u∈endoDirichletGraph Ω) :
    rectLift x y a b u∈endoRectH1 a b := by
  let L:=rectLift x y a b
  let B:Submodule ℝ GradGraph := (endoRectH1 a b).comap L.toLinearMap
  have hB:IsClosed (B:Set GradGraph) := (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hcore:physicalDirCore Ω⊆B := by
    intro v hv; exact Submodule.le_topologicalClosure _ (rectLift_core ha hb hΩ v hv)
  exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hcore) hB) hu

#print axioms rectLift_core
#print axioms rectLift_closed
end SemidiskPhysical
