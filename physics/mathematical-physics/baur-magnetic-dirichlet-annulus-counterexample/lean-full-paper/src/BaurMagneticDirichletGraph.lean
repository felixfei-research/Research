import BaurDirichletWeakGraph
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1200000

def baurMagD (B:ℝ) (f:ℂ→ℂ) (v:ℂ) (z:ℂ) := actualMagneticDirectional B f z v

def baurMagPotential (B:ℝ) (v:ℂ) (z:ℂ) : ℝ := B/2*(z.re*v.im-z.im*v.re)

theorem baur_mag_potential_smooth (B:ℝ) (v:ℂ) : ContDiff ℝ (↑(⊤:ℕ∞)) (baurMagPotential B v) := by
  unfold baurMagPotential
  exact contDiff_const.mul ((Complex.reCLM.contDiff.mul contDiff_const).sub
    (Complex.imCLM.contDiff.mul contDiff_const))

theorem baur_mag_D_eq (B:ℝ) (f:ℂ→ℂ) (v:ℂ) (z:ℂ):
    baurMagD B f v z= -Complex.I*baurPlaneD f v z+(baurMagPotential B v z:ℂ)*f z := rfl

theorem baur_mag_D_cont {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (B:ℝ) (v:ℂ) :
    Continuous (baurMagD B f v) := by
  change Continuous (fun z=> -Complex.I*baurPlaneD f v z+(baurMagPotential B v z:ℂ)*f z)
  exact (continuous_const.mul (baur_plane_D_cont hf v)).add
    ((Complex.continuous_ofReal.comp (baur_mag_potential_smooth B v).continuous).mul hf.continuous)

theorem baur_mag_D_compact {f:ℂ→ℂ} (hc:HasCompactSupport f) (B:ℝ) (v:ℂ):
    HasCompactSupport (baurMagD B f v) := by
  change HasCompactSupport (fun z=> -Complex.I*baurPlaneD f v z+(baurMagPotential B v z:ℂ)*f z)
  exact ((hc.fderiv_apply ℝ v).mul_left).add hc.mul_left

theorem baur_mag_D_memLp {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (B:ℝ) (v:ℂ):
    MemLp (baurMagD B f v) 2 volume :=
  (baur_mag_D_cont hf B v).memLp_of_hasCompactSupport (baur_mag_D_compact hc B v)

def baurMagGraph (B:ℝ) (f:ℂ→ℂ) : BaurPlaneAmbient :=
  (baurPlaneToLp f,baurPlaneToLp (baurMagD B f 1),baurPlaneToLp (baurMagD B f Complex.I))

def baurMagCore (B:ℝ) (Ω:Set ℂ) : Set BaurPlaneAmbient :=
  {z | ∃ f:ℂ→ℂ,BaurSmoothDirichlet Ω f ∧ baurMagGraph B f=z}

/-- Friedrichs magnetic form graph: completion of actual physical smooth
compactly supported functions in mass and covariant Cartesian derivatives. -/
def baurMagH10 (B:ℝ) (Ω:Set ℂ) : Set BaurPlaneAmbient := closure (baurMagCore B Ω)

theorem baur_mag_D_add {f g:ℂ→ℂ} (hf:Differentiable ℝ f) (hg:Differentiable ℝ g) (B:ℝ) (v:ℂ):
    baurMagD B (f+g) v=baurMagD B f v+baurMagD B g v := by
  funext z
  simp only [baur_mag_D_eq,baur_plane_D_add hf hg,Pi.add_apply]
  ring

theorem baur_mag_D_smul {f:ℂ→ℂ} (hf:Differentiable ℝ f) (B:ℝ) (c v:ℂ):
    baurMagD B (c•f) v=c•baurMagD B f v := by
  funext z
  simp only [baur_mag_D_eq,baur_plane_D_smul hf,Pi.smul_apply,smul_eq_mul]
  ring

theorem baur_mag_graph_add {f g:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (hfc:HasCompactSupport f) (hgc:HasCompactSupport g) (B:ℝ):
    baurMagGraph B (f+g)=baurMagGraph B f+baurMagGraph B g := by
  unfold baurMagGraph
  rw [baur_mag_D_add (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    baur_mag_D_add (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    baur_plane_ToLp_add (hf.continuous.memLp_of_hasCompactSupport hfc) (hg.continuous.memLp_of_hasCompactSupport hgc),
    baur_plane_ToLp_add (baur_mag_D_memLp hf hfc B 1) (baur_mag_D_memLp hg hgc B 1),
    baur_plane_ToLp_add (baur_mag_D_memLp hf hfc B Complex.I) (baur_mag_D_memLp hg hgc B Complex.I)]
  rfl

theorem baur_mag_graph_smul {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (B:ℝ) (c:ℂ):
    baurMagGraph B (c•f)=c•baurMagGraph B f := by
  unfold baurMagGraph
  rw [baur_mag_D_smul (hf.differentiable (by norm_num)),baur_mag_D_smul (hf.differentiable (by norm_num)),
    baur_plane_ToLp_smul (hf.continuous.memLp_of_hasCompactSupport hc),
    baur_plane_ToLp_smul (baur_mag_D_memLp hf hc B 1),baur_plane_ToLp_smul (baur_mag_D_memLp hf hc B Complex.I)]
  rfl

def baurMagCoreSubmodule (B:ℝ) (Ω:Set ℂ) : Submodule ℂ BaurPlaneAmbient where
  carrier := baurMagCore B Ω
  zero_mem' := by
    refine ⟨0,⟨contDiff_const,HasCompactSupport.zero,?_⟩,?_⟩
    · change closure (Function.support (0:ℂ→ℂ)) ⊆ Ω
      rw [Function.support_zero,closure_empty]
      exact empty_subset _
    · have H := baur_mag_graph_smul (f:=0) contDiff_const HasCompactSupport.zero B 0
      simpa using H
  add_mem' := by
    rintro _ _ ⟨f,⟨hf,hfc,hfs⟩,rfl⟩ ⟨g,⟨hg,hgc,hgs⟩,rfl⟩
    refine ⟨f+g,⟨hf.add hg,hfc.add hgc,?_⟩,baur_mag_graph_add
      (hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top)))
      (hg.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))) hfc hgc B⟩
    exact (tsupport_add (f:=f) (g:=g)).trans (union_subset hfs hgs)
  smul_mem' := by
    rintro c _ ⟨f,⟨hf,hfc,hfs⟩,rfl⟩
    refine ⟨c•f,⟨contDiff_const.mul hf,hfc.smul_left,?_⟩,baur_mag_graph_smul
      (hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))) hfc B c⟩
    exact (closure_mono (Function.support_const_smul_subset c f)).trans hfs

def baurMagH10Submodule (B:ℝ) (Ω:Set ℂ) : Submodule ℂ BaurPlaneAmbient :=
  (baurMagCoreSubmodule B Ω).topologicalClosure

def baurMagEnergy (z:BaurPlaneAmbient) := ‖z.2.1‖^2+‖z.2.2‖^2
def baurMagMass (z:BaurPlaneAmbient) := ‖z.1‖^2

theorem baur_mag_graph_energy {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f) (B:ℝ):
    baurMagEnergy (baurMagGraph B f)=∫ z,actualMagneticEnergyDensity B f z := by
  unfold baurMagEnergy baurMagGraph
  rw [baur_plane_ToLp_square (baur_mag_D_memLp hf hc B 1),baur_plane_ToLp_square (baur_mag_D_memLp hf hc B Complex.I)]
  simp only [actualMagneticEnergyDensity,pow_two]
  exact (integral_add ((baur_mag_D_cont hf B 1).norm.mul (baur_mag_D_cont hf B 1).norm |>.integrable_of_hasCompactSupport
      ((baur_mag_D_compact hc B 1).norm.mul_left))
    ((baur_mag_D_cont hf B Complex.I).norm.mul (baur_mag_D_cont hf B Complex.I).norm |>.integrable_of_hasCompactSupport
      ((baur_mag_D_compact hc B Complex.I).norm.mul_left))).symm

#print axioms baur_mag_D_memLp
#print axioms baur_mag_graph_add
#print axioms baur_mag_graph_smul
#print axioms baurMagH10Submodule
#print axioms baur_mag_graph_energy
end BaurAnnulus
