import IwaniecActualTransversePrimitive

/-! Scalar planar potentials for the literal transverse product construction,
with the actual previous U,V jets and exact compact support. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualPlanarScalarU (ε p : ℝ) (hε : 0<ε) : ActualEuclideanC1Test (Fin 2) ℝ where
  value := ⟨fun x=>actualPlanarU (actualLowerG ε p) (actualPlanarCoordinates x),
    (actual_lower_planar_continuity ε p hε).1.comp actual_planar_coordinates_continuous⟩
  jet j := ⟨fun x=>actualLowerUJet ε p j (actualPlanarCoordinates x),
    (actual_lower_UJet_continuous ε p hε j).comp actual_planar_coordinates_continuous⟩
  derivative x j := by
    change HasDerivAt (fun s : ℝ=>actualPlanarU (actualLowerG ε p)
      (actualPlanarCoordinates (x+s • (Pi.single (M:=fun _ : Fin 2=>ℝ) j 1))))
      (actualLowerUJet ε p j (actualPlanarCoordinates x)) 0
    simp_rw [actual_planar_coordinate_direction]
    have h := (actual_lower_planar_directional_all ε p hε (actualPlanarCoordinates x)
      (if j=0 then (1,0) else (0,1))).1
    fin_cases j <;> simpa [actualLowerUJet] using h

def actualPlanarScalarV (ε p : ℝ) (hε : 0<ε) : ActualEuclideanC1Test (Fin 2) ℝ where
  value := ⟨fun x=>actualPlanarV (actualLowerG ε p) (actualPlanarCoordinates x),
    (actual_lower_planar_continuity ε p hε).2.1.comp actual_planar_coordinates_continuous⟩
  jet j := ⟨fun x=>actualLowerVJet ε p j (actualPlanarCoordinates x),
    (actual_lower_VJet_continuous ε p hε j).comp actual_planar_coordinates_continuous⟩
  derivative x j := by
    change HasDerivAt (fun s : ℝ=>actualPlanarV (actualLowerG ε p)
      (actualPlanarCoordinates (x+s • (Pi.single (M:=fun _ : Fin 2=>ℝ) j 1))))
      (actualLowerVJet ε p j (actualPlanarCoordinates x)) 0
    simp_rw [actual_planar_coordinate_direction]
    have h := (actual_lower_planar_directional_all ε p hε (actualPlanarCoordinates x)
      (if j=0 then (1,0) else (0,1))).2
    fin_cases j <;> simpa [actualLowerVJet] using h

theorem actual_planar_scalar_support (ε p : ℝ) (hε : 0<ε) :
    ActualCubeSupport 2 (actualPlanarScalarU ε p hε).value ∧
    ActualCubeSupport 2 (actualPlanarScalarV ε p hε).value ∧
    (∀ j,ActualCubeSupport 2 ((actualPlanarScalarU ε p hε).jet j)) ∧
    (∀ j,ActualCubeSupport 2 ((actualPlanarScalarV ε p hε).jet j)) := by
  have hR (x : Fin 2→ℝ) (hx : ∃ j,2≤|x j|) : 2≤actualPlanarRadius (actualPlanarCoordinates x) := by
    obtain ⟨j,hj⟩ := hx
    exact hj.trans (actual_planar_coordinate_radius_bound x j)
  refine ⟨fun x hx=>?_,fun x hx=>?_,fun j x hx=>?_,fun j x hx=>?_⟩
  · exact (actual_lower_planar_zeros ε p hε _ (Or.inr (hR x hx))).1
  · exact (actual_lower_planar_zeros ε p hε _ (Or.inr (hR x hx))).2.1
  · change actualLowerUJet ε p j (actualPlanarCoordinates x)=0
    simp [actualLowerUJet,(actual_lower_planar_zeros ε p hε _ (Or.inr (hR x hx))).2.2.1]
  · change actualLowerVJet ε p j (actualPlanarCoordinates x)=0
    simp [actualLowerVJet,(actual_lower_planar_zeros ε p hε _ (Or.inr (hR x hx))).2.2.2]

theorem actual_mixed_head_planar (m : ℕ) (x : Fin (2+m)→ℝ) :
    actualPlanarCoordinates (actualMixedHead m x)=actualMixedPlane m x := rfl

theorem actual_transverse_embed_add (i j : Fin (2+m)) (W : Finset (Fin (2+m))) (x y : ℝ×ℝ) :
    actualTransverseEmbed i j W (x+y)=actualTransverseEmbed i j W x+actualTransverseEmbed i j W y := by
  simp [actualTransverseEmbed,add_smul]; abel

theorem actual_transverse_embed_sub (i j : Fin (2+m)) (W : Finset (Fin (2+m))) (x y : ℝ×ℝ) :
    actualTransverseEmbed i j W (x-y)=actualTransverseEmbed i j W x-actualTransverseEmbed i j W y := by
  simp [actualTransverseEmbed,sub_smul]; abel

#print axioms IwaniecMartin.actual_planar_scalar_support
#print axioms IwaniecMartin.actual_mixed_head_planar
#print axioms IwaniecMartin.actual_transverse_embed_add
#print axioms IwaniecMartin.actual_transverse_embed_sub
end IwaniecMartin
