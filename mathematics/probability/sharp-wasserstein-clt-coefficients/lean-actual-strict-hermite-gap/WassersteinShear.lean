import WassersteinUniformLaw
import Mathlib.MeasureTheory.Group.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

abbrev planeVolume : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume

def yShear (f : ℝ → ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (z.1,z.2+f z.1)
def xShear (f : ℝ → ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (z.1+f z.2,z.2)

def yShearEquiv (f : ℝ → ℝ) (hf : Measurable f) : (ℝ×ℝ) ≃ᵐ ℝ×ℝ where
  toFun := yShear f
  invFun := yShear (-f)
  left_inv := by intro z; ext <;> simp [yShear,Pi.neg_apply]
  right_inv := by intro z; ext <;> simp [yShear,Pi.neg_apply]
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add (hf.neg.comp measurable_fst))

def xShearEquiv (f : ℝ → ℝ) (hf : Measurable f) : (ℝ×ℝ) ≃ᵐ ℝ×ℝ :=
  MeasurableEquiv.prodComm.trans ((yShearEquiv f hf).trans MeasurableEquiv.prodComm)

theorem yShear_preserves_volume (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (yShearEquiv f hf) planeVolume planeVolume := by
  refine ⟨(yShearEquiv f hf).measurable,?_⟩
  ext A hA
  rw [Measure.map_apply (yShearEquiv f hf).measurable hA, Measure.prod_apply
    (hA.preimage (yShearEquiv f hf).measurable),Measure.prod_apply hA]
  congr 1
  funext x
  have h : MeasurableSet ((fun y : ℝ => (x,y)) ⁻¹' A) := hA.preimage (by fun_prop)
  have hp := measurePreserving_add_right (volume : Measure ℝ) (f x)
  calc
    _ = (volume : Measure ℝ) ((fun y : ℝ => y+f x) ⁻¹' ((fun y => (x,y)) ⁻¹' A)) := rfl
    _ = _ := by rw [← Measure.map_apply hp.measurable h, hp.map_eq]

theorem xShear_preserves_volume (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (xShearEquiv f hf) planeVolume planeVolume :=
  Measure.measurePreserving_swap.comp ((yShear_preserves_volume f hf).comp Measure.measurePreserving_swap)

def commutator (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (s : ℝ) :
    (ℝ×ℝ) ≃ᵐ ℝ×ℝ :=
  (xShearEquiv (s • f) (hf.const_mul s)).trans
    ((yShearEquiv (s • g) (hg.const_mul s)).trans
      ((xShearEquiv ((-s) • f) (hf.const_mul (-s))).trans
        (yShearEquiv ((-s) • g) (hg.const_mul (-s)))))

theorem commutator_preserves_volume (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (s : ℝ) :
    MeasurePreserving (commutator f g hf hg s) planeVolume planeVolume :=
  (yShear_preserves_volume _ (hg.const_mul _)).comp
    ((xShear_preserves_volume _ (hf.const_mul _)).comp
     ((yShear_preserves_volume _ (hg.const_mul _)).comp
      (xShear_preserves_volume _ (hf.const_mul _))))

theorem commutator_coordinates (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (s : ℝ)
    (x y : ℝ) :
    let a := x+s*f y
    let b := y+s*g a
    let c := a-s*f b
    commutator f g hf hg s (x,y) = (c,b-s*g c) := by
  change (x + s*f y + -s*f (y+s*g (x+s*f y)),
    y+s*g (x+s*f y) + -s*g (x+s*f y + -s*f (y+s*g (x+s*f y)))) = _
  simp only [neg_mul, ←sub_eq_add_neg]

end HermiteGap
