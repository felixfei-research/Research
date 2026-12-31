import SteklovActualGoodCollarWindows
noncomputable section
open Set Finset
open scoped BigOperators NNReal
namespace SharpSteklov
set_option maxHeartbeats 2500000
structure SteklovWindowMesh where
  e : ℝ
  η : ℝ
  trim : ℝ
  m : ℕ
  epos : 0<e
  esmall : e<1/2
  ηpos : 0<η
  ηsmall : η≤1/4
  trimpos : 0<trim
  trimsmall : trim<1/4

namespace SteklovWindowMesh
def step (C : SteklovWindowMesh) : ℝ := (1-2*C.e)/((C.m:ℝ)+2)
def grid (C : SteklovWindowMesh) := collarGridPoint C.e C.m
def centerSlope (C : SteklovWindowMesh) (f : ℝ→ℝ) (i : ℕ) := collarGridSlope f C.e C.m (i+1)
def left (C : SteklovWindowMesh) (i : ℕ) := C.grid (i+1)+C.trim*C.step
def right (C : SteklovWindowMesh) (i : ℕ) := C.grid (i+2)-C.trim*C.step
def good (C : SteklovWindowMesh) (f : ℝ→ℝ) : Finset ℕ :=
  (Finset.range C.m).filter fun i=>¬C.η<collarGridSpread f C.e C.m i
def rotatedLength (C : SteklovWindowMesh) (f : ℝ→ℝ) (i : ℕ) :=
  collarLongitudinal (C.centerSlope f i) (C.right i) (f (C.right i))-
  collarLongitudinal (C.centerSlope f i) (C.left i) (f (C.left i))

theorem step_pos (C : SteklovWindowMesh) : 0<C.step :=
  div_pos (by linarith [C.esmall]) (by positivity)

theorem grid_strict (C : SteklovWindowMesh) : StrictMono C.grid := by
  intro i j hij
  change C.e+(i:ℝ)*C.step<C.e+(j:ℝ)*C.step
  exact add_lt_add_left (mul_lt_mul_of_pos_right (by exact_mod_cast hij) C.step_pos) _

theorem grid_trim (C : SteklovWindowMesh) {i : ℕ} (hi : i≤C.m+2) :
    C.grid i∈Icc C.e (1-C.e) := by
  have H : (i:ℝ)≤(C.m:ℝ)+2:=by exact_mod_cast hi
  have H1:=mul_le_mul_of_nonneg_right H C.step_pos.le
  have H2 : ((C.m:ℝ)+2)*C.step=1-2*C.e:=by unfold step;field_simp
  rw [H2] at H1
  change C.e≤C.e+(i:ℝ)*C.step ∧ C.e+(i:ℝ)*C.step≤1-C.e
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) C.step_pos.le),by linarith⟩

theorem grid_diff (C : SteklovWindowMesh) (i : ℕ) :
    C.grid (i+2)-C.grid (i+1)=C.step := by
  simp only [grid,collarGridPoint,Nat.cast_add,Nat.cast_ofNat,step]
  ring

theorem shrunk (C : SteklovWindowMesh) (i : ℕ) :
    C.left i<C.right i ∧ Icc (C.left i) (C.right i)⊆Icc (C.grid (i+1)) (C.grid (i+2)) := by
  have H:=C.grid_diff i
  have H1:=mul_lt_mul_of_pos_right C.trimsmall C.step_pos
  have H2:=mul_pos C.trimpos C.step_pos
  constructor
  · unfold left right;linarith only [H,H1,C.step_pos]
  · intro x hx
    change C.grid (i+1)+C.trim*C.step≤x ∧ x≤C.grid (i+2)-C.trim*C.step at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem all_secants (C : SteklovWindowMesh) {f : ℝ→ℝ} (hf : ConcaveOn ℝ (Icc (0:ℝ) 1) f)
    {i : ℕ} (hi : i∈C.good f) {x y : ℝ}
    (hx : x∈Icc (C.grid (i+1)) (C.grid (i+2))) (hy : y∈Icc (C.grid (i+1)) (C.grid (i+2))) (hxy : x<y) :
    |collarSecant f x y-C.centerSlope f i|≤C.η := by
  have hMi:=Finset.mem_filter.mp hi
  have hN:=Finset.mem_range.mp hMi.1
  have hGood : collarGridSpread f C.e C.m i≤C.η:=le_of_not_gt hMi.2
  have H:=collarGrid_window_brackets_actual_secants hf C.epos C.esmall hN hx hy hxy
  have hab := C.grid_strict (show i+1 < i+2 by omega)
  have hAB:=collarGrid_window_brackets_actual_secants hf C.epos C.esmall hN
    (show C.grid (i+1)∈Icc (C.grid (i+1)) (C.grid (i+2)) from ⟨le_rfl,hab.le⟩)
    (show C.grid (i+2)∈Icc (C.grid (i+1)) (C.grid (i+2)) from ⟨hab.le,le_rfl⟩) hab
  change _≤C.centerSlope f i ∧ C.centerSlope f i≤_ at hAB
  unfold collarGridSpread at hGood
  exact abs_le.mpr ⟨by linarith only [hGood,H.1,hAB.2],by linarith only [hGood,H.2,hAB.1]⟩
end SteklovWindowMesh
#print axioms SteklovWindowMesh.shrunk
#print axioms SteklovWindowMesh.all_secants
end SharpSteklov
