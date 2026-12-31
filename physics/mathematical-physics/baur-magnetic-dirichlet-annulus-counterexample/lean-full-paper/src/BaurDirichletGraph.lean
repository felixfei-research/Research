import BaurActualWeakZeroExtension
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1200000

abbrev BaurPlaneL2 := Lp ℂ 2 (volume:Measure ℂ)
abbrev BaurPlaneAmbient := BaurPlaneL2 × (BaurPlaneL2 × BaurPlaneL2)

def baurPlaneToLp (f:ℂ→ℂ) : BaurPlaneL2 := by
  classical
  exact if h : MemLp f 2 volume then h.toLp f else 0

theorem baur_plane_ToLp_ae {f:ℂ→ℂ} (hf:MemLp f 2 volume) :
    baurPlaneToLp f =ᵐ[(volume:Measure ℂ)] f := by
  rw [baurPlaneToLp,dif_pos hf]
  exact hf.coeFn_toLp

theorem baur_plane_Lp_square (f:BaurPlaneL2) : ‖f‖^2=∫ z,‖f z‖^2 := by
  have E : (⟪f,f⟫_ℂ) = (‖f‖^2:ℝ) := by
    push_cast
    exact inner_self_eq_norm_sq_to_K f
  rw [MeasureTheory.L2.inner_def] at E
  simp only [inner_self_eq_norm_sq_to_K] at E
  have E' : (∫ z:ℂ,((‖f z‖^2:ℝ):ℂ)) = ((‖f‖^2:ℝ):ℂ) := by
    push_cast
    simpa only [Complex.ofReal_pow] using E
  rw [integral_complex_ofReal] at E'
  exact Complex.ofReal_injective E'.symm

theorem baur_plane_ToLp_square {f:ℂ→ℂ} (hf:MemLp f 2 volume) :
    ‖baurPlaneToLp f‖^2=∫ z,‖f z‖^2 := by
  rw [baur_plane_Lp_square]
  exact integral_congr_ae ((baur_plane_ToLp_ae hf).mono fun z h=>by simp only [h])

theorem baur_plane_ToLp_add {f g:ℂ→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) :
    baurPlaneToLp (f+g)=baurPlaneToLp f+baurPlaneToLp g := by
  unfold baurPlaneToLp
  rw [dif_pos (hf.add hg),dif_pos hf,dif_pos hg,MemLp.toLp_add]

theorem baur_plane_ToLp_smul {f:ℂ→ℂ} (hf:MemLp f 2 volume) (c:ℂ) :
    baurPlaneToLp (c•f)=c•baurPlaneToLp f := by
  unfold baurPlaneToLp
  rw [dif_pos (hf.const_smul c),dif_pos hf,MemLp.toLp_const_smul]

def baurPlaneD (f:ℂ→ℂ) (v:ℂ) (z:ℂ) := fderiv ℝ f z v

theorem baur_plane_D_cont {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (v:ℂ) : Continuous (baurPlaneD f v) := by
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem baur_plane_D_memLp {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (v:ℂ) :
    MemLp (baurPlaneD f v) 2 volume :=
  (baur_plane_D_cont hf v).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)

def baurPlaneGraph (f:ℂ→ℂ) : BaurPlaneAmbient :=
  (baurPlaneToLp f,baurPlaneToLp (baurPlaneD f 1),baurPlaneToLp (baurPlaneD f Complex.I))

def BaurSmoothDirichlet (Ω:Set ℂ) (f:ℂ→ℂ) : Prop :=
  ContDiff ℝ (↑(⊤:ℕ∞)) f ∧ HasCompactSupport f ∧ tsupport f⊆Ω

def baurPlaneCore (Ω:Set ℂ) : Set BaurPlaneAmbient :=
  {z | ∃ f:ℂ→ℂ,BaurSmoothDirichlet Ω f ∧ baurPlaneGraph f=z}

/-- The actual Dirichlet Sobolev completion: closure of compactly supported smooth
physical functions in the global zero-extension state/Cartesian gradient graph. -/
def baurPlaneH10 (Ω:Set ℂ) : Set BaurPlaneAmbient := closure (baurPlaneCore Ω)

theorem baur_plane_D_add {f g:ℂ→ℂ} (hf:Differentiable ℝ f) (hg:Differentiable ℝ g) (v:ℂ):
    baurPlaneD (f+g) v=baurPlaneD f v+baurPlaneD g v := by
  funext z
  simp only [baurPlaneD,Pi.add_apply]
  rw [fderiv_add (hf z) (hg z),ContinuousLinearMap.add_apply]

theorem baur_plane_D_smul {f:ℂ→ℂ} (hf:Differentiable ℝ f) (c v:ℂ):
    baurPlaneD (c•f) v=c•baurPlaneD f v := by
  funext z
  have H := (hf z).hasFDerivAt.const_smul c
  simp only [baurPlaneD,Pi.smul_apply]
  rw [H.fderiv]
  rfl

theorem baur_plane_graph_add {f g:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (hfc:HasCompactSupport f) (hgc:HasCompactSupport g):
    baurPlaneGraph (f+g)=baurPlaneGraph f+baurPlaneGraph g := by
  unfold baurPlaneGraph
  rw [baur_plane_D_add (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    baur_plane_D_add (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    baur_plane_ToLp_add (hf.continuous.memLp_of_hasCompactSupport hfc) (hg.continuous.memLp_of_hasCompactSupport hgc),
    baur_plane_ToLp_add (baur_plane_D_memLp hf hfc 1) (baur_plane_D_memLp hg hgc 1),
    baur_plane_ToLp_add (baur_plane_D_memLp hf hfc Complex.I) (baur_plane_D_memLp hg hgc Complex.I)]
  rfl

theorem baur_plane_graph_smul {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (c:ℂ):
    baurPlaneGraph (c•f)=c•baurPlaneGraph f := by
  unfold baurPlaneGraph
  rw [baur_plane_D_smul (hf.differentiable (by norm_num)),baur_plane_D_smul (hf.differentiable (by norm_num)),
    baur_plane_ToLp_smul (hf.continuous.memLp_of_hasCompactSupport hc),
    baur_plane_ToLp_smul (baur_plane_D_memLp hf hc 1),baur_plane_ToLp_smul (baur_plane_D_memLp hf hc Complex.I)]
  rfl

def baurPlaneCoreSubmodule (Ω:Set ℂ) : Submodule ℂ BaurPlaneAmbient where
  carrier := baurPlaneCore Ω
  zero_mem' := by
    refine ⟨0,⟨contDiff_const,HasCompactSupport.zero,?_⟩,?_⟩
    · change closure (Function.support (0:ℂ→ℂ)) ⊆ Ω
      rw [Function.support_zero,closure_empty]
      exact empty_subset _
    have H := baur_plane_graph_smul (f:=0) contDiff_const HasCompactSupport.zero 0
    simpa using H
  add_mem' := by
    rintro _ _ ⟨f,⟨hf,hfc,hfs⟩,rfl⟩ ⟨g,⟨hg,hgc,hgs⟩,rfl⟩
    refine ⟨f+g,⟨hf.add hg,hfc.add hgc,?_⟩,baur_plane_graph_add (hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))) (hg.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))) hfc hgc⟩
    exact (tsupport_add (f:=f) (g:=g)).trans (union_subset hfs hgs)
  smul_mem' := by
    rintro c _ ⟨f,⟨hf,hfc,hfs⟩,rfl⟩
    refine ⟨c•f,⟨contDiff_const.mul hf,hfc.smul_left,?_⟩,baur_plane_graph_smul (hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))) hfc c⟩
    exact (closure_mono (Function.support_const_smul_subset c f)).trans hfs

def baurPlaneH10Submodule (Ω:Set ℂ) : Submodule ℂ BaurPlaneAmbient :=
  (baurPlaneCoreSubmodule Ω).topologicalClosure

#print axioms baur_plane_ToLp_ae
#print axioms baur_plane_Lp_square
#print axioms baur_plane_graph_add
#print axioms baur_plane_graph_smul
#print axioms baurPlaneH10Submodule
end BaurAnnulus
