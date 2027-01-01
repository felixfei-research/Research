import RobinLimitStripGeometry
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def stripShear (a b:ℝ) (p:ℝ×ℝ):ℝ×ℝ:=(p.1,a*p.1+b+p.2)
def stripUnshear (a b:ℝ) (p:ℝ×ℝ):ℝ×ℝ:=(p.1,p.2-(a*p.1+b))
theorem strip_shear_continuous (a b:ℝ):Continuous (stripShear a b):=
  continuous_fst.prodMk ((continuous_const.mul continuous_fst).add continuous_const |>.add continuous_snd)
theorem strip_unshear_continuous (a b:ℝ):Continuous (stripUnshear a b):=
  continuous_fst.prodMk (continuous_snd.sub ((continuous_const.mul continuous_fst).add continuous_const))
def stripShearEquiv (a b:ℝ):MeasurableEquiv (ℝ×ℝ) (ℝ×ℝ) where
  toFun:=stripShear a b
  invFun:=stripUnshear a b
  left_inv:=by intro p;ext <;> simp [stripShear,stripUnshear]
  right_inv:=by intro p;ext <;> simp [stripShear,stripUnshear]
  measurable_toFun:=(strip_shear_continuous a b).measurable
  measurable_invFun:=(strip_unshear_continuous a b).measurable
theorem strip_shear_preserving (a b:ℝ):MeasurePreserving (stripShearEquiv a b) (volume:Measure (ℝ×ℝ)) volume:=by
  refine ⟨(strip_shear_continuous a b).measurable,?_⟩
  apply Measure.ext
  intro S hS
  change Measure.map (stripShear a b) ((volume:Measure ℝ).prod volume) S=((volume:Measure ℝ).prod volume) S
  rw [Measure.map_apply (strip_shear_continuous a b).measurable hS,Measure.prod_apply ((strip_shear_continuous a b).measurable hS),Measure.prod_apply hS]
  congr 1
  funext x
  have hT:MeasurableSet ((fun y:ℝ=>(x,y)) ⁻¹' S):=(measurable_const.prodMk measurable_id) hS
  have H:Measure.map (fun y:ℝ=>a*x+b+y) volume=volume:=(measurePreserving_add_left (volume:Measure ℝ) (a*x+b)).map_eq
  calc
    _=Measure.map (fun y:ℝ=>a*x+b+y) volume ((fun y:ℝ=>(x,y)) ⁻¹' S):=by
      rw [Measure.map_apply (show Measurable (fun y:ℝ=>a*x+b+y) from measurable_const.add measurable_id) hT]
      rfl
    _=_:=by rw [H]
def stripCoordinates (a b:ℝ):MeasurableEquiv (ℝ×ℝ) (Point 2):=
  (stripShearEquiv a b).trans euclideanCoordinates.symm
theorem strip_coordinates_preserving (a b:ℝ):MeasurePreserving (stripCoordinates a b) volume volume:=
  (euclideanCoordinates_volumePreserving.symm euclideanCoordinates).comp (strip_shear_preserving a b)
theorem strip_coordinates_apply (a b:ℝ) (x y:ℝ):
    stripCoordinates a b (x,y)=planeCart x (a*x+b+y):=rfl
theorem strip_coordinates_mem (J:Set ℝ) (a b:ℝ) (x y:ℝ):
    stripCoordinates a b (x,y)∈limitStrip J a b ↔ x∈J ∧ y∈Ioo (0:ℝ) 1 := by
  rw [strip_coordinates_apply]
  simp only [limitStrip,mem_setOf_eq,planeCart_x,planeCart_y,mem_Ioo]
  constructor <;> rintro ⟨hx,h1,h2⟩ <;> exact ⟨hx,by linarith,by linarith⟩
#print axioms strip_shear_continuous
#print axioms strip_unshear_continuous
#print axioms strip_shear_preserving
#print axioms strip_coordinates_preserving
#print axioms strip_coordinates_mem
end RobinFull
