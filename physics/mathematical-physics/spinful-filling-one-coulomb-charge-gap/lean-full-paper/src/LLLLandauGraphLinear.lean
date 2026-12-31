import LLLLandauGraph
namespace LLLCharge
noncomputable section
open MeasureTheory Set Complex
open scoped Topology

theorem landau_twisted_add {L : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : landauTwisted L f) (hg : landauTwisted L g) : landauTwisted L (f+g) := by
  constructor
  · intro x y
    simp only [Pi.add_apply,hf.1,hg.1,mul_add]
  · intro x y
    simp only [Pi.add_apply,hf.2,hg.2]

theorem landau_twisted_smul {L : ℝ} {f : ℝ × ℝ → ℂ} (hf : landauTwisted L f)
    (c : ℂ) : landauTwisted L (c • f) := by
  constructor
  · intro x y
    simp only [Pi.smul_apply,smul_eq_mul,hf.1]
    ring
  · intro x y
    simp only [Pi.smul_apply,hf.2]

theorem landau_Dx_add {f g : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    landauDx (f+g)=landauDx f+landauDx g := by
  funext p
  simp only [landauDx,Pi.add_apply]
  rw [fderiv_add (hf p) (hg p),ContinuousLinearMap.add_apply]

theorem landau_Dy_add {f g : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    landauDy (f+g)=landauDy f+landauDy g := by
  funext p
  simp only [landauDy,Pi.add_apply]
  rw [fderiv_add (hf p) (hg p),ContinuousLinearMap.add_apply]

theorem landau_Dx_smul {f : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (c : ℂ) :
    landauDx (c • f)=c • landauDx f := by
  funext p
  have H := (landau_partial_x (hf p)).const_mul c
  have hd : Differentiable ℝ (c • f) := (differentiable_const c).mul hf
  have B := landau_partial_x (hd p)
  obtain ⟨x,y⟩ := p
  exact B.unique H

theorem landau_Dy_smul {f : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (c : ℂ) :
    landauDy (c • f)=c • landauDy f := by
  funext p
  have H := (landau_partial_y (hf p)).const_mul c
  have hd : Differentiable ℝ (c • f) := (differentiable_const c).mul hf
  have B := landau_partial_y (hd p)
  obtain ⟨x,y⟩ := p
  exact B.unique H

theorem landau_magY_add {f g : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    landauMagY (f+g)=landauMagY f+landauMagY g := by
  funext p
  simp [landauMagY,magneticY,landau_Dy_add hf hg]
  ring

theorem landau_magY_smul {f : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (c : ℂ) :
    landauMagY (c • f)=c • landauMagY f := by
  funext p
  simp [landauMagY,magneticY,landau_Dy_smul hf c]
  ring

theorem landau_graph_add {f g : ℝ × ℝ → ℂ} {L : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    landauGraph L (f+g)=landauGraph L f+landauGraph L g := by
  unfold landauGraph
  rw [landau_Dx_add (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    landau_magY_add (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
  rw [landau_ToLp_add (landau_square_memLp hf.continuous L) (landau_square_memLp hg.continuous L),
    landau_ToLp_add (landau_square_memLp (landau_partial_x_contDiff hf).continuous L)
      (landau_square_memLp (landau_partial_x_contDiff hg).continuous L),
    landau_ToLp_add (landau_square_memLp (landau_magY_cont hf) L) (landau_square_memLp (landau_magY_cont hg) L)]
  rfl

theorem landau_graph_smul {f : ℝ × ℝ → ℂ} {L : ℝ} (hf : ContDiff ℝ 2 f) (c : ℂ) :
    landauGraph L (c • f)=c • landauGraph L f := by
  unfold landauGraph
  rw [landau_Dx_smul (hf.differentiable (by norm_num)),landau_magY_smul (hf.differentiable (by norm_num))]
  rw [landau_ToLp_smul (landau_square_memLp hf.continuous L),
    landau_ToLp_smul (landau_square_memLp (landau_partial_x_contDiff hf).continuous L),
    landau_ToLp_smul (landau_square_memLp (landau_magY_cont hf) L)]
  rfl

def landauCoreSubmodule (L : ℝ) : Submodule ℂ (LandauAmbient L) where
  carrier := landauCore L
  zero_mem' := by
    refine ⟨0,contDiff_const,⟨?_,?_⟩,?_⟩
    · simp
    · simp
    · have H := landau_graph_smul (L:=L) (f:=0) contDiff_const 0
      simpa using H
  add_mem' := by
    rintro _ _ ⟨f,hf,htf,rfl⟩ ⟨g,hg,htg,rfl⟩
    exact ⟨f+g,hf.add hg,landau_twisted_add htf htg,landau_graph_add hf hg⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,ht,rfl⟩
    exact ⟨c•f,contDiff_const.mul hf,landau_twisted_smul ht c,landau_graph_smul hf c⟩

def landauH1Submodule (L : ℝ) : Submodule ℂ (LandauAmbient L) :=
  (landauCoreSubmodule L).topologicalClosure

theorem landauH1Submodule_carrier (L : ℝ) :
    (landauH1Submodule L : Set (LandauAmbient L)) = landauH1 L := rfl

#print axioms landau_graph_add
#print axioms landau_graph_smul
#print axioms landauH1Submodule_carrier
end
end LLLCharge
