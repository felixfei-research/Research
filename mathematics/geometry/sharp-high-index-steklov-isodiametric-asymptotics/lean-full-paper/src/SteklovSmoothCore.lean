import SteklovActualGraph
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace SharpSteklov
set_option maxHeartbeats 2000000

theorem steklov_smooth_jet_zero (K : DiameterAlignedBody) :
    steklovSmoothJet K (0 : Plane→ℝ) (contDiff_const) = 0 := by
  have h (i : Fin 2) : steklovPartial i (0:Plane→ℝ)=0 := by
    funext z
    simp [steklovPartial]
  simp [steklovSmoothJet,h]

theorem steklov_smooth_jet_add (K : DiameterAlignedBody) (f g : Plane→ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    steklovSmoothJet K (f+g) (hf.add hg) =
      steklovSmoothJet K f hf + steklovSmoothJet K g hg := by
  have H (v : Plane) :
      (fun z => fderiv ℝ (f+g) z v) =
      (fun z => fderiv ℝ f z v) + (fun z => fderiv ℝ g z v) := by
    funext z
    rw [fderiv_add (hf.differentiable (by norm_num)).differentiableAt
       (hg.differentiable (by norm_num)).differentiableAt]
    rfl
  simp only [steklovSmoothJet,steklovPartial, ← WithLp.toLp_add, Prod.mk_add_mk, ← MemLp.toLp_add]
  congr 6
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (EuclideanSpace.single (0:Fin 2) (1:ℝ))) z
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (EuclideanSpace.single (1:Fin 2) (1:ℝ))) z

theorem steklov_smooth_jet_smul (K : DiameterAlignedBody) (c : ℝ) (f : Plane→ℝ)
    (hf : ContDiff ℝ 1 f) :
    steklovSmoothJet K (c • f) (hf.const_smul c) =
      c • steklovSmoothJet K f hf := by
  have H (v : Plane) :
      (fun z => fderiv ℝ (c • f) z v) = c • (fun z => fderiv ℝ f z v) := by
    funext z
    rw [fderiv_const_smul (hf.differentiable (by norm_num)).differentiableAt]
    rfl
  simp only [steklovSmoothJet,steklovPartial, ← WithLp.toLp_smul, Prod.smul_mk, ← MemLp.toLp_const_smul]
  congr 6
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (EuclideanSpace.single (0:Fin 2) (1:ℝ))) z
  · apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact ae_of_all _ fun z => congrFun (H (EuclideanSpace.single (1:Fin 2) (1:ℝ))) z

def steklovSmoothCore (K : DiameterAlignedBody) : Submodule ℝ (SteklovGraph K) where
  carrier := {u | ∃ f : Plane→ℝ, ∃ hf : ContDiff ℝ 1 f, u = steklovSmoothJet K f hf}
  zero_mem' := ⟨0,contDiff_const,(steklov_smooth_jet_zero K).symm⟩
  add_mem' := by
    rintro u v ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,(steklov_smooth_jet_add K f g hf hg).symm⟩
  smul_mem' := by
    rintro c u ⟨f,hf,rfl⟩
    exact ⟨c • f,hf.const_smul c,(steklov_smooth_jet_smul K c f hf).symm⟩

def steklovH1 (K : DiameterAlignedBody) : Submodule ℝ (SteklovGraph K) := (steklovSmoothCore K).topologicalClosure

instance (K : DiameterAlignedBody) : CompleteSpace (steklovH1 K) :=
  (Submodule.isClosed_topologicalClosure (steklovSmoothCore K)).completeSpace_coe


#print axioms steklov_smooth_jet_add
#print axioms steklov_smooth_jet_smul
end SharpSteklov
