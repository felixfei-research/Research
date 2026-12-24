import LiebActualLiftInputClassInvariant

/-! The standard zero-extended C-infinity compactly supported
test core in an arbitrary open physical Cartesian domain. Here jets
are *defined* as the true Frechet derivative, not supplied graph
coordinates. The H¹ ambient uses L² classes of values and all
Cartesian derivatives. -/
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "L" => Lp H 2 (volume:Measure X)

abbrev ActualH1Ambient (N d : ℕ) (H : Type*) [NormedAddCommGroup H] :=
  Lp H 2 (volume : Measure (Fin (N+1)→Fin (d+1)→ℝ)) ×
    ((Fin (N+1)×Fin (d+1))→Lp H 2 (volume : Measure (Fin (N+1)→Fin (d+1)→ℝ)))

structure ActualH1SmoothTest (Ω : Set X) where
  value : X→H
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value
  supported : tsupport value ⊆ Ω

def ActualH1SmoothTest.jet {Ω : Set X} (f : ActualH1SmoothTest (H:=H) Ω) (i:I) (x:X) :=
  fderiv ℝ f.value x (actualParticleCoordinateDirection i.1 i.2)

theorem actual_H1_test_jet_smooth {Ω : Set X} (f : ActualH1SmoothTest (H:=H) Ω) (i:I) :
    ContDiff ℝ ∞ (f.jet i) :=
  (f.smooth.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem actual_H1_test_common_support {Ω : Set X} (f : ActualH1SmoothTest (H:=H) Ω) (x:X) (hx : x∉tsupport f.value) :
    f.value x=0 ∧ ∀ i,f.jet i x=0 := by
  have h : fderiv ℝ f.value x=0 := by
    by_contra hz
    exact hx (support_fderiv_subset ℝ (show x∈Function.support (fderiv ℝ f.value) from hz))
  exact ⟨by by_contra h; exact hx (subset_closure h),fun i=>by simp [ActualH1SmoothTest.jet,h]⟩

theorem actual_H1_test_cartesian_derivative {Ω : Set X} (f : ActualH1SmoothTest (H:=H) Ω)
    (i:I) (Y : Fin N→Fin (d+1)→ℝ) (z : Fin d→ℝ) (t : ℝ) :
    HasDerivAt (fun u=>f.value (i.1.insertNth (i.2.insertNth u z) Y))
      (f.jet i (i.1.insertNth (i.2.insertNth t z) Y)) t :=
  (f.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (actual_particle_coordinate_path_derivative i.1 i.2 Y z t)

theorem actual_H1_test_memLp {Ω : Set X} (f : ActualH1SmoothTest (H:=H) Ω) :
    MemLp f.value 2 ∧ ∀ i,MemLp (f.jet i) 2 :=
  ⟨f.smooth.continuous.memLp_of_hasCompactSupport f.compact,
    fun i=>(actual_H1_test_jet_smooth f i).continuous.memLp_of_hasCompactSupport
      (f.compact.fderiv_apply ℝ (actualParticleCoordinateDirection i.1 i.2))⟩

def ActualH1SmoothTest.ambient {Ω : Set X} (f : ActualH1SmoothTest (H:=H) Ω) : ActualH1Ambient N d H :=
  ((actual_H1_test_memLp f).1.toLp f.value,fun i=>((actual_H1_test_memLp f).2 i).toLp (f.jet i))

def actualH1ZeroSet (Ω : Set X) : Set (ActualH1Ambient N d H) :=
  closure (Set.range (ActualH1SmoothTest.ambient (Ω:=Ω) (H:=H)))

theorem actual_H1_smooth_graph_jet_identification (g : X→H) (w : I→X→H) (hG : ContDiff ℝ ∞ g)
    (hD : ∀ i Y z t,HasDerivAt (fun u=>g (i.1.insertNth (i.2.insertNth u z) Y))
      (w i (i.1.insertNth (i.2.insertNth t z) Y)) t) (i:I) (x:X) :
    w i x=fderiv ℝ g x (actualParticleCoordinateDirection i.1 i.2) := by
  let Y := i.1.removeNth x
  let z := i.2.removeNth (x i.1)
  let t := x i.1 i.2
  have hx : i.1.insertNth (i.2.insertNth t z) Y=x := by
    simp only [Y,z,t,Fin.insertNth_self_removeNth]
  have h := hD i Y z t
  have h' := (hG.differentiable (by simp) (i.1.insertNth (i.2.insertNth t z) Y)).hasFDerivAt.comp_hasDerivAt t
    (actual_particle_coordinate_path_derivative i.1 i.2 Y z t)
  simpa only [hx] using h.unique h'

#print axioms actual_H1_test_jet_smooth
#print axioms actual_H1_test_common_support
#print axioms actual_H1_test_cartesian_derivative
#print axioms actual_H1_test_memLp
#print axioms actual_H1_smooth_graph_jet_identification
end LiebFiniteSpinSewing
