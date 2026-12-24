import IwaniecActualPlanarExteriorPrimitive

/-! The true planar fields correspond to the actual exterior
insertion/deletion model, with the exact Euclidean Hilbert norm
and product Lebesgue integral, not a separately assumed isometry. -/
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualPlanarE1 (j : Fin 2) : ActualExteriorSpace (Fin 2) :=
  EuclideanSpace.basisFun (Finset (Fin 2)) ℝ {j}

def actualPlanarEmbed (z : ℝ×ℝ) : ActualExteriorSpace (Fin 2) :=
  z.1 • actualPlanarE1 0+z.2 • actualPlanarE1 1

theorem actual_planar_embed_add (x y : ℝ×ℝ) :
    actualPlanarEmbed (x+y)=actualPlanarEmbed x+actualPlanarEmbed y := by
  simp [actualPlanarEmbed,add_smul]
  abel

theorem actual_planar_embed_sub (x y : ℝ×ℝ) :
    actualPlanarEmbed (x-y)=actualPlanarEmbed x-actualPlanarEmbed y := by
  simp [actualPlanarEmbed,sub_smul]
  abel

theorem actual_planar_embed_norm (z : ℝ×ℝ) :
    ‖actualPlanarEmbed z‖=actualPlanarRadius z := by
  have hO := (EuclideanSpace.basisFun (Finset (Fin 2)) ℝ).orthonormal
  have hI := orthonormal_iff_ite.mp hO
  have h0 : inner ℝ (actualPlanarE1 0) (actualPlanarE1 0)=1 := by
    unfold actualPlanarE1; rw [hI,if_pos rfl]
  have h1 : inner ℝ (actualPlanarE1 1) (actualPlanarE1 1)=1 := by
    unfold actualPlanarE1; rw [hI,if_pos rfl]
  have h01 : inner ℝ (actualPlanarE1 0) (actualPlanarE1 1)=0 := by
    unfold actualPlanarE1; rw [hI,if_neg (by decide)]
  have h10 : inner ℝ (actualPlanarE1 1) (actualPlanarE1 0)=0 := by
    unfold actualPlanarE1; rw [hI,if_neg (by decide)]
  have h : ‖actualPlanarEmbed z‖^2=z.1^2+z.2^2 := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [actualPlanarEmbed,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h0,h1,h01,h10]
    ring
  unfold actualPlanarRadius
  rw [←h,Real.sqrt_sq (norm_nonneg _)]

theorem actual_planar_wedge_E0 (j : Fin 2) :
    actualExteriorWedge j actualPlanarE0=actualPlanarE1 j := by
  unfold actualPlanarE0 actualPlanarE1
  rw [actual_wedge_basis]
  simp [actualWedgeSign]

theorem actual_planar_contraction_E2 :
    (actualExteriorWedge (0:Fin 2)).adjoint actualPlanarE2=actualPlanarE1 1 ∧
    (actualExteriorWedge (1:Fin 2)).adjoint actualPlanarE2= -actualPlanarE1 0 := by
  have hS : ∀ S : Finset (Fin 2),S=∅∨S={0}∨S={1}∨S=Finset.univ := by decide
  have h01 : ({0,1}:Finset (Fin 2))=Finset.univ := by decide
  have h10 : ({1,0}:Finset (Fin 2))=Finset.univ := by decide
  have h0 : ({0}:Finset (Fin 2))≠Finset.univ := by decide
  have h1 : ({1}:Finset (Fin 2))≠Finset.univ := by decide
  have hE0 : (∅:Finset (Fin 2))≠{0} := by decide
  have hE1 : (∅:Finset (Fin 2))≠{1} := by decide
  have hF : ({0}:Finset (Fin 2)).filter (fun j=>j=0)={0} := by decide
  constructor
  · apply PiLp.ext
    intro S
    rw [actual_contraction_coordinate]
    rcases hS S with h|h|h|h <;> subst S <;>
      simp [actualPlanarE2,actualPlanarE1,actualWedgeSign,
        EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,h01,h10,h0,h1,h0.symm,h1.symm,hE0,hE1,hF]
  · apply PiLp.ext
    intro S
    rw [actual_contraction_coordinate]
    rcases hS S with h|h|h|h <;> subst S <;>
      simp [actualPlanarE2,actualPlanarE1,actualWedgeSign,
        EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,h01,h10,h0,h1,h0.symm,h1.symm,hE0,hE1,hF]

theorem actual_planar_exterior_fields (ε p : ℝ) (hε : 0<ε) (x : Fin 2→ℝ) :
    actualEuclideanExteriorContinuous actualExteriorWedge (actualPlanarLowerU ε p hε) x=
      actualPlanarEmbed (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) (actualPlanarCoordinates x)) ∧
    actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualPlanarLowerV ε p hε) x=
      actualPlanarEmbed (actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) (actualPlanarCoordinates x)) := by
  constructor
  · change (∑ j : Fin 2,actualExteriorWedge j (actualLowerUJet ε p j (actualPlanarCoordinates x) • actualPlanarE0))=_
    rw [Fin.sum_univ_two,map_smul,map_smul,actual_planar_wedge_E0,actual_planar_wedge_E0]
    simp [actualLowerUJet,actualPlanarEmbed]
  · change (∑ j : Fin 2,(actualExteriorWedge j).adjoint (actualLowerVJet ε p j (actualPlanarCoordinates x) • actualPlanarE2))=_
    rw [Fin.sum_univ_two,map_smul,map_smul,actual_planar_contraction_E2.1,actual_planar_contraction_E2.2]
    simp [actualLowerVJet,actualPlanarEmbed]
    abel

theorem actual_planar_coordinate_integral (f : ℝ×ℝ→ℝ) :
    (∫ x : Fin 2→ℝ,f (actualPlanarCoordinates x))=∫ z : ℝ×ℝ,f z := by
  exact (measurePreserving_piFinTwo (fun _ : Fin 2=>(volume:Measure ℝ))).integral_comp
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2=>ℝ)).measurableEmbedding f

theorem actual_planar_exterior_energy (ε p : ℝ) (hε : 0<ε) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge (actualPlanarLowerU ε p hε)
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) (actualPlanarLowerV ε p hε)
    ((∫ x,‖X x+Y x‖^p)=actualLowerEnergyPlus ε p) ∧
    ((∫ x,‖X x-Y x‖^p)=actualLowerEnergyMinus ε p) := by
  dsimp only
  have h1 (x : Fin 2→ℝ) := (actual_planar_exterior_fields ε p hε x).1
  have h2 (x : Fin 2→ℝ) := (actual_planar_exterior_fields ε p hε x).2
  simp_rw [h1,h2,←actual_planar_embed_add,←actual_planar_embed_sub,actual_planar_embed_norm]
  exact ⟨actual_planar_coordinate_integral (fun z=>actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) z+
    actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) z)^p),
    actual_planar_coordinate_integral (fun z=>actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) z-
    actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) z)^p)⟩

#print axioms IwaniecMartin.actual_planar_embed_norm
#print axioms IwaniecMartin.actual_planar_wedge_E0
#print axioms IwaniecMartin.actual_planar_contraction_E2
#print axioms IwaniecMartin.actual_planar_exterior_fields
#print axioms IwaniecMartin.actual_planar_coordinate_integral
#print axioms IwaniecMartin.actual_planar_exterior_energy
end IwaniecMartin
