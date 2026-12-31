import BaurMagneticDirichletGraph
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1200000

theorem baur_mag_weak_smooth {f:ℂ→ℂ} (hf:ContDiff ℝ 2 f) (hc:HasCompactSupport f)
    (B:ℝ) (φ:ℂ→ℝ) (hφ:ContDiff ℝ 1 φ) (hφc:HasCompactSupport φ) (v:ℂ):
    baurPlanePair φ (baurPlaneToLp (baurMagD B f v)) =
      Complex.I*baurPlanePair (baurPlaneTestD φ v) (baurPlaneToLp f)+
      baurPlanePair (fun z=>φ z*baurMagPotential B v z) (baurPlaneToLp f) := by
  have hP := (baur_mag_potential_smooth B v).continuous
  have hfc : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hPC : HasCompactSupport (fun z=>φ z*baurMagPotential B v z) := hφc.mul_right
  rw [baur_plane_pair_actual hφ.continuous hφc (baur_mag_D_memLp hf hc B v),
    baur_plane_pair_actual (baur_plane_testD_cont hφ v) (hφc.fderiv_apply ℝ v) hfc,
    baur_plane_pair_actual (hφ.continuous.mul hP) hPC hfc]
  have hI : Integrable (fun z:ℂ=>(φ z:ℂ)*baurPlaneD f v z) volume :=
    (baur_real_test_memLp hφ.continuous hφc).integrable_mul (baur_plane_D_memLp hf hc v)
  have hJ : Integrable (fun z:ℂ=>((φ z*baurMagPotential B v z:ℝ):ℂ)*f z) volume :=
    (baur_real_test_memLp (hφ.continuous.mul hP) hPC).integrable_mul hfc
  have E : (fun z:ℂ=>(φ z:ℂ)*baurMagD B f v z)=fun z=>
      -Complex.I*((φ z:ℂ)*baurPlaneD f v z)+((φ z*baurMagPotential B v z:ℝ):ℂ)*f z := by
    funext z
    rw [baur_mag_D_eq]
    push_cast
    ring
  rw [E,integral_add (hI.const_mul _) hJ,integral_const_mul,baur_plane_IBP_complex hf hc φ hφ hφc v]
  ring

theorem baur_mag_weak_graph {Ω:Set ℂ} {B:ℝ} {z:BaurPlaneAmbient} (hz:z∈baurMagH10 B Ω)
    (φ:ℂ→ℝ) (hφ:ContDiff ℝ 1 φ) (hφc:HasCompactSupport φ):
    baurPlanePair φ z.2.1 = Complex.I*baurPlanePair (baurPlaneTestD φ 1) z.1+
      baurPlanePair (fun z=>φ z*baurMagPotential B 1 z) z.1 ∧
    baurPlanePair φ z.2.2 = Complex.I*baurPlanePair (baurPlaneTestD φ Complex.I) z.1+
      baurPlanePair (fun z=>φ z*baurMagPotential B Complex.I z) z.1 := by
  let S : Set BaurPlaneAmbient := {z|baurPlanePair φ z.2.1 = Complex.I*baurPlanePair (baurPlaneTestD φ 1) z.1+
      baurPlanePair (fun z=>φ z*baurMagPotential B 1 z) z.1 ∧
    baurPlanePair φ z.2.2 = Complex.I*baurPlanePair (baurPlaneTestD φ Complex.I) z.1+
      baurPlanePair (fun z=>φ z*baurMagPotential B Complex.I z) z.1}
  have hC (v:ℂ) : Continuous (fun z:BaurPlaneAmbient=>Complex.I*baurPlanePair (baurPlaneTestD φ v) z.1+
    baurPlanePair (fun z=>φ z*baurMagPotential B v z) z.1) :=
    (continuous_const.mul ((baur_plane_pair_cont _).comp continuous_fst)).add ((baur_plane_pair_cont _).comp continuous_fst)
  have hS : IsClosed S := IsClosed.inter
    (isClosed_eq ((baur_plane_pair_cont φ).comp (continuous_fst.comp continuous_snd)) (hC 1))
    (isClosed_eq ((baur_plane_pair_cont φ).comp (continuous_snd.comp continuous_snd)) (hC Complex.I))
  apply (closure_minimal (s:=baurMagCore B Ω) (t:=S) ?_ hS) hz
  rintro _ ⟨f,⟨hf,hfc,hfs⟩,rfl⟩
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  exact ⟨baur_mag_weak_smooth hf2 hfc B φ hφ hφc 1,baur_mag_weak_smooth hf2 hfc B φ hφ hφc Complex.I⟩

theorem baur_mag_graph_injective {Ω:Set ℂ} {B:ℝ} {z:BaurPlaneAmbient} (hz:z∈baurMagH10 B Ω)
    (h0:z.1=0):z=0 := by
  have hx : z.2.1=0 := baur_plane_pair_unique _ (fun φ hφ hc=>by
    have H := (baur_mag_weak_graph hz φ hφ hc).1
    rw [h0] at H
    simpa [baurPlanePair] using H)
  have hy : z.2.2=0 := baur_plane_pair_unique _ (fun φ hφ hc=>by
    have H := (baur_mag_weak_graph hz φ hφ hc).2
    rw [h0] at H
    simpa [baurPlanePair] using H)
  exact Prod.ext h0 (Prod.ext hx hy)

#print axioms baur_mag_weak_smooth
#print axioms baur_mag_weak_graph
#print axioms baur_mag_graph_injective
end BaurAnnulus
