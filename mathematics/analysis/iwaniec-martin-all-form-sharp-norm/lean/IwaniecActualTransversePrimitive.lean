import IwaniecActualTransverseCoordinates

/-! Actual transverse product primitive and literal coordinate jets.
The two planar coordinates and all m transverse derivatives are
separated by Fin.addCases, not assumed as an analytic decomposition. -/
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualMixedHead (m : ℕ) (x : Fin (2+m)→ℝ) : Fin 2→ℝ :=
  fun a=>x (Fin.castAdd m a)

theorem actual_mixed_head_continuous (m : ℕ) : Continuous (actualMixedHead m) :=
  continuous_pi fun a=>continuous_apply (Fin.castAdd m a)

theorem actual_mixed_cross_ne (m : ℕ) (a : Fin 2) (b : Fin m) :
    Fin.castAdd m a≠Fin.natAdd 2 b := by
  intro h
  have hh := congrArg Fin.val h
  change a.val=2+b.val at hh
  omega

theorem actual_mixed_planar_direction (m : ℕ) (x : Fin (2+m)→ℝ) (a : Fin 2) (t : ℝ) :
    actualMixedHead m (x+t • (Pi.single (M:=fun _ : Fin (2+m)=>ℝ) (Fin.castAdd m a) 1))=
      actualMixedHead m x+t • (Pi.single (M:=fun _ : Fin 2=>ℝ) a 1) ∧
    actualMixedTransverse m (x+t • (Pi.single (M:=fun _ : Fin (2+m)=>ℝ) (Fin.castAdd m a) 1))=
      actualMixedTransverse m x := by
  constructor
  · ext j
    simp [actualMixedHead,Pi.single_apply,Fin.castAdd_inj]
  · ext j
    simp [actualMixedTransverse,Pi.single_apply,Ne.symm (actual_mixed_cross_ne m a j)]

theorem actual_mixed_transverse_direction (m : ℕ) (x : Fin (2+m)→ℝ) (b : Fin m) (t : ℝ) :
    actualMixedHead m (x+t • (Pi.single (M:=fun _ : Fin (2+m)=>ℝ) (Fin.natAdd 2 b) 1))=
      actualMixedHead m x ∧
    actualMixedTransverse m (x+t • (Pi.single (M:=fun _ : Fin (2+m)=>ℝ) (Fin.natAdd 2 b) 1))=
      actualMixedTransverse m x+t • (Pi.single (M:=fun _ : Fin m=>ℝ) b 1) := by
  constructor
  · ext j
    simp [actualMixedHead,Pi.single_apply,actual_mixed_cross_ne m j b]
  · ext j
    simp [actualMixedTransverse,Pi.single_apply,Fin.natAdd_inj]

def actualMixedScalarJet (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ) (j : Fin (2+m)) : C(Fin (2+m)→ℝ,ℝ) :=
  Fin.addCases (fun a=>⟨fun x=>B.value (actualMixedTransverse m x)*A.jet a (actualMixedHead m x),
    (B.value.continuous.comp (actual_mixed_transverse_continuous m)).mul
      ((A.jet a).continuous.comp (actual_mixed_head_continuous m))⟩)
    (fun b=>⟨fun x=>B.jet b (actualMixedTransverse m x)*A.value (actualMixedHead m x),
    ((B.jet b).continuous.comp (actual_mixed_transverse_continuous m)).mul
      (A.value.continuous.comp (actual_mixed_head_continuous m))⟩) j

def actualMixedPrimitive (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ) (E : ActualExteriorSpace (Fin (2+m))) :
    ActualEuclideanC1Test (Fin (2+m)) (ActualExteriorSpace (Fin (2+m))) where
  value := ⟨fun x=>(B.value (actualMixedTransverse m x)*A.value (actualMixedHead m x)) • E,
    ((B.value.continuous.comp (actual_mixed_transverse_continuous m)).mul
      (A.value.continuous.comp (actual_mixed_head_continuous m))).smul continuous_const⟩
  jet j := ⟨fun x=>actualMixedScalarJet m A B j x • E,
    (actualMixedScalarJet m A B j).continuous.smul continuous_const⟩
  derivative x j := by
    change HasDerivAt (fun s : ℝ=>(B.value (actualMixedTransverse m
      (x+s • (Pi.single (M:=fun _ : Fin (2+m)=>ℝ) j 1)))*
        A.value (actualMixedHead m (x+s • (Pi.single (M:=fun _ : Fin (2+m)=>ℝ) j 1)))) • E)
      (actualMixedScalarJet m A B j x • E) 0
    refine Fin.addCases (fun a=>?_) (fun b=>?_) j
    · simp_rw [(actual_mixed_planar_direction m x a _).1,(actual_mixed_planar_direction m x a _).2]
      rw [actualMixedScalarJet,Fin.addCases_left]
      exact (HasDerivAt.const_mul (B.value (actualMixedTransverse m x))
        (A.derivative (actualMixedHead m x) a)).smul_const E
    · simp_rw [(actual_mixed_transverse_direction m x b _).1,(actual_mixed_transverse_direction m x b _).2]
      rw [actualMixedScalarJet,Fin.addCases_right]
      exact ((B.derivative (actualMixedTransverse m x) b).mul_const (A.value (actualMixedHead m x))).smul_const E

theorem actual_mixed_primitive_jet_planar (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ) (E : ActualExteriorSpace (Fin (2+m)))
    (a : Fin 2) (x : Fin (2+m)→ℝ) :
    (actualMixedPrimitive m A B E).jet (Fin.castAdd m a) x=
      (B.value (actualMixedTransverse m x)*A.jet a (actualMixedHead m x)) • E := by
  change actualMixedScalarJet m A B (Fin.castAdd m a) x • E=_
  rw [actualMixedScalarJet,Fin.addCases_left]
  rfl

theorem actual_mixed_primitive_jet_transverse (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ) (E : ActualExteriorSpace (Fin (2+m)))
    (b : Fin m) (x : Fin (2+m)→ℝ) :
    (actualMixedPrimitive m A B E).jet (Fin.natAdd 2 b) x=
      (B.jet b (actualMixedTransverse m x)*A.value (actualMixedHead m x)) • E := by
  change actualMixedScalarJet m A B (Fin.natAdd 2 b) x • E=_
  rw [actualMixedScalarJet,Fin.addCases_right]
  rfl

theorem actual_mixed_primitive_support (m : ℕ) (A : ActualEuclideanC1Test (Fin 2) ℝ)
    (B : ActualEuclideanC1Test (Fin m) ℝ) (E : ActualExteriorSpace (Fin (2+m)))
    (a b : ℝ) (hA : ActualCubeSupport a A.value) (hAj : ∀ j,ActualCubeSupport a (A.jet j))
    (hB : ActualCubeSupport b B.value) (hBj : ∀ j,ActualCubeSupport b (B.jet j)) :
    ActualCubeSupport (max a b) (actualMixedPrimitive m A B E).value ∧
      ∀ j,ActualCubeSupport (max a b) ((actualMixedPrimitive m A B E).jet j) := by
  have hCase (x : Fin (2+m)→ℝ) (hx : ∃ j,max a b≤|x j|) :
      (∃ j,a≤|actualMixedHead m x j|)∨(∃ j,b≤|actualMixedTransverse m x j|) := by
    obtain ⟨j,hj⟩ := hx
    revert hj
    refine Fin.addCases (fun i hi=>?_) (fun i hi=>?_) j
    · exact Or.inl ⟨i,(le_max_left _ _).trans hi⟩
    · exact Or.inr ⟨i,(le_max_right _ _).trans hi⟩
  constructor
  · intro x hx
    change (B.value (actualMixedTransverse m x)*A.value (actualMixedHead m x)) • E=0
    rcases hCase x hx with h|h
    · rw [hA _ h,mul_zero,zero_smul]
    · rw [hB _ h,zero_mul,zero_smul]
  · intro j x hx
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · rw [actual_mixed_primitive_jet_planar]
      rcases hCase x hx with h|h
      · rw [hAj i _ h,mul_zero,zero_smul]
      · rw [hB _ h,zero_mul,zero_smul]
    · rw [actual_mixed_primitive_jet_transverse]
      rcases hCase x hx with h|h
      · rw [hA _ h,mul_zero,zero_smul]
      · rw [hBj i _ h,zero_mul,zero_smul]

#print axioms IwaniecMartin.actual_mixed_cross_ne
#print axioms IwaniecMartin.actual_mixed_planar_direction
#print axioms IwaniecMartin.actual_mixed_transverse_direction
#print axioms IwaniecMartin.actual_mixed_primitive_jet_planar
#print axioms IwaniecMartin.actual_mixed_primitive_jet_transverse
#print axioms IwaniecMartin.actual_mixed_primitive_support
end IwaniecMartin
