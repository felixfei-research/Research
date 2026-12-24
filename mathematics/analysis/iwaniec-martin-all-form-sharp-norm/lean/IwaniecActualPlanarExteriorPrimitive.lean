import IwaniecActualLowerC1

/-! Literal coordinate exterior primitives on the plane.
The coexact sign follows δ=-sum contraction_i ∂_i, with
V=-v dx₁∧dx₂ represented in the positive contraction convention. -/
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualPlanarCoordinates (x : Fin 2→ℝ) : ℝ×ℝ := (x 0,x 1)

theorem actual_planar_coordinates_continuous : Continuous actualPlanarCoordinates :=
  (continuous_apply (0:Fin 2)).prodMk (continuous_apply (1:Fin 2))

def actualPlanarE0 : ActualExteriorSpace (Fin 2) := EuclideanSpace.basisFun (Finset (Fin 2)) ℝ ∅
def actualPlanarE2 : ActualExteriorSpace (Fin 2) := EuclideanSpace.basisFun (Finset (Fin 2)) ℝ Finset.univ

theorem actual_planar_coordinate_direction (x : Fin 2→ℝ) (j : Fin 2) (s : ℝ) :
    actualPlanarCoordinates (x+s • (Pi.single (M:=fun _ : Fin 2=>ℝ) j 1 : Fin 2→ℝ))=
      actualPlanarCoordinates x+s • (if j=0 then (1,0) else (0,1)) := by
  fin_cases j <;> ext <;> simp [actualPlanarCoordinates,Pi.single_apply]

def actualLowerUJet (ε p : ℝ) (j : Fin 2) (x : ℝ×ℝ) : ℝ :=
  if j=0 then (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x).1
  else (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x).2

def actualLowerVJet (ε p : ℝ) (j : Fin 2) (x : ℝ×ℝ) : ℝ :=
  if j=0 then (actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x).2
  else -(actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x).1

theorem actual_lower_UJet_continuous (ε p : ℝ) (hε : 0<ε) (j : Fin 2) :
    Continuous (actualLowerUJet ε p j) := by
  unfold actualLowerUJet
  split_ifs
  · exact continuous_fst.comp (actual_lower_planar_continuity ε p hε).2.2.1
  · exact continuous_snd.comp (actual_lower_planar_continuity ε p hε).2.2.1

theorem actual_lower_VJet_continuous (ε p : ℝ) (hε : 0<ε) (j : Fin 2) :
    Continuous (actualLowerVJet ε p j) := by
  unfold actualLowerVJet
  split_ifs
  · exact continuous_snd.comp (actual_lower_planar_continuity ε p hε).2.2.2
  · exact (continuous_fst.comp (actual_lower_planar_continuity ε p hε).2.2.2).neg

def actualPlanarLowerU (ε p : ℝ) (hε : 0<ε) : ActualEuclideanC1Test (Fin 2) (ActualExteriorSpace (Fin 2)) where
  value := ⟨fun x=>actualPlanarU (actualLowerG ε p) (actualPlanarCoordinates x) • actualPlanarE0,
    ((actual_lower_planar_continuity ε p hε).1.comp actual_planar_coordinates_continuous).smul continuous_const⟩
  jet j := ⟨fun x=>actualLowerUJet ε p j (actualPlanarCoordinates x) • actualPlanarE0,
    ((actual_lower_UJet_continuous ε p hε j).comp actual_planar_coordinates_continuous).smul continuous_const⟩
  derivative x j := by
    change HasDerivAt (fun s : ℝ=>actualPlanarU (actualLowerG ε p)
      (actualPlanarCoordinates (x+s • (Pi.single (M:=fun _ : Fin 2=>ℝ) j 1 : Fin 2→ℝ))) • actualPlanarE0)
      (actualLowerUJet ε p j (actualPlanarCoordinates x) • actualPlanarE0) 0
    simp_rw [actual_planar_coordinate_direction]
    have h := (actual_lower_planar_directional_all ε p hε (actualPlanarCoordinates x)
      (if j=0 then (1,0) else (0,1))).1.smul_const actualPlanarE0
    fin_cases j <;> simpa [actualLowerUJet] using h

def actualPlanarLowerV (ε p : ℝ) (hε : 0<ε) : ActualEuclideanC1Test (Fin 2) (ActualExteriorSpace (Fin 2)) where
  value := ⟨fun x=>actualPlanarV (actualLowerG ε p) (actualPlanarCoordinates x) • actualPlanarE2,
    ((actual_lower_planar_continuity ε p hε).2.1.comp actual_planar_coordinates_continuous).smul continuous_const⟩
  jet j := ⟨fun x=>actualLowerVJet ε p j (actualPlanarCoordinates x) • actualPlanarE2,
    ((actual_lower_VJet_continuous ε p hε j).comp actual_planar_coordinates_continuous).smul continuous_const⟩
  derivative x j := by
    change HasDerivAt (fun s : ℝ=>actualPlanarV (actualLowerG ε p)
      (actualPlanarCoordinates (x+s • (Pi.single (M:=fun _ : Fin 2=>ℝ) j 1 : Fin 2→ℝ))) • actualPlanarE2)
      (actualLowerVJet ε p j (actualPlanarCoordinates x) • actualPlanarE2) 0
    simp_rw [actual_planar_coordinate_direction]
    have h := (actual_lower_planar_directional_all ε p hε (actualPlanarCoordinates x)
      (if j=0 then (1,0) else (0,1))).2.smul_const actualPlanarE2
    fin_cases j <;> simpa [actualLowerVJet] using h

theorem actual_planar_coordinate_radius_bound (x : Fin 2→ℝ) (j : Fin 2) :
    |x j|≤actualPlanarRadius (actualPlanarCoordinates x) := by
  have hr := actual_planar_radius_sq (actualPlanarCoordinates x)
  have hR := Real.sqrt_nonneg ((actualPlanarCoordinates x).1^2+(actualPlanarCoordinates x).2^2)
  change 0≤actualPlanarRadius (actualPlanarCoordinates x) at hR
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs,hr]
  fin_cases j <;> dsimp [actualPlanarCoordinates] <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

theorem actual_planar_lower_compact_support (ε p : ℝ) (hε : 0<ε) :
    ActualCubeSupport 2 (actualPlanarLowerU ε p hε).value ∧
    ActualCubeSupport 2 (actualPlanarLowerV ε p hε).value ∧
    (∀ j,ActualCubeSupport 2 ((actualPlanarLowerU ε p hε).jet j)) ∧
    (∀ j,ActualCubeSupport 2 ((actualPlanarLowerV ε p hε).jet j)) := by
  have hZ (x : Fin 2→ℝ) (hx : ∃ j,2≤|x j|) :
      actualPlanarU (actualLowerG ε p) (actualPlanarCoordinates x)=0 ∧
      actualPlanarV (actualLowerG ε p) (actualPlanarCoordinates x)=0 ∧
      actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) (actualPlanarCoordinates x)=0 ∧
      actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) (actualPlanarCoordinates x)=0 := by
    obtain ⟨j,hj⟩ := hx
    exact actual_lower_planar_zeros ε p hε _ (Or.inr (hj.trans (actual_planar_coordinate_radius_bound x j)))
  refine ⟨fun x hx=>?_,fun x hx=>?_,fun j x hx=>?_,fun j x hx=>?_⟩
  · change actualPlanarU (actualLowerG ε p) _ • actualPlanarE0=0
    rw [(hZ x hx).1,zero_smul]
  · change actualPlanarV (actualLowerG ε p) _ • actualPlanarE2=0
    rw [(hZ x hx).2.1,zero_smul]
  · change actualLowerUJet ε p j _ • actualPlanarE0=0
    simp [actualLowerUJet,(hZ x hx).2.2.1]
  · change actualLowerVJet ε p j _ • actualPlanarE2=0
    simp [actualLowerVJet,(hZ x hx).2.2.2]

#print axioms IwaniecMartin.actual_planar_coordinate_direction
#print axioms IwaniecMartin.actual_lower_UJet_continuous
#print axioms IwaniecMartin.actual_lower_VJet_continuous
#print axioms IwaniecMartin.actual_planar_coordinate_radius_bound
#print axioms IwaniecMartin.actual_planar_lower_compact_support
end IwaniecMartin
