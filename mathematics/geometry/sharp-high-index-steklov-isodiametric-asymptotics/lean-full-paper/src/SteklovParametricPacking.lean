import SteklovParametricWindows
import SteklovActualUniformFittedWindow
import SteklovActualThinMaxArea
noncomputable section
open Set
open scoped NNReal
namespace SharpSteklov
namespace SteklovWindowMesh
set_option maxHeartbeats 3000000
def guard (C : SteklovWindowMesh) (H₀ : ℝ) := C.e*H₀
def depth (C : SteklovWindowMesh) (H₀ : ℝ) :=
  min (C.trim*C.step/4) (C.guard H₀/(64*(1+2/C.e)))
theorem guard_pos (C : SteklovWindowMesh) {H₀ : ℝ} (hH : 0<H₀) : 0<C.guard H₀:=mul_pos C.epos hH
theorem depth_pos (C : SteklovWindowMesh) {H₀ : ℝ} (hH : 0<H₀) : 0<C.depth H₀:=by
  unfold depth
  exact lt_min (div_pos (mul_pos C.trimpos C.step_pos) (by norm_num)) (div_pos (C.guard_pos hH) (by have:=C.epos;positivity))
def midline (C : SteklovWindowMesh) (K : DiameterAlignedBody) (x : ℝ) : ℝ :=
  let p:=collarClamp C.e (1-C.e) x
  (K.roof p+K.floor p)/2
theorem midline_eq (C : SteklovWindowMesh) (K : DiameterAlignedBody) {x : ℝ}
    (hx : x∈Icc C.e (1-C.e)) : C.midline K x=(K.roof x+K.floor x)/2 := by
  simp only [midline,collarClamp_eq_of_mem hx]
theorem midline_cont (C : SteklovWindowMesh) (K : DiameterAlignedBody) : Continuous (C.midline K) := by
  let p:=collarClamp C.e (1-C.e)
  have hp : LipschitzWith 1 p := (LipschitzWith.id.const_max _).const_min _
  have hI : C.e≤1-C.e:=by linarith [C.esmall]
  have hpM : MapsTo p univ (Icc C.e (1-C.e)):=fun x _=>⟨le_min hI (le_max_left _ _),min_le_left _ _⟩
  have hLipX : ∀ x∈Icc C.e (1-C.e),x∈Ioo (0:ℝ) 1 := by
    intro x hx;exact ⟨C.epos.trans_le hx.1,hx.2.trans_lt (by linarith [C.epos])⟩
  have hR : ContinuousOn K.roof (Icc C.e (1-C.e)):=fun x hx=>(K.roof_continuousAt_central (hLipX x hx)).continuousWithinAt
  have hF : ContinuousOn K.floor (Icc C.e (1-C.e)):=fun x hx=>(K.floor_continuousAt_central (hLipX x hx)).continuousWithinAt
  exact ((continuousOn_univ.mp (hR.comp hp.continuous.continuousOn hpM)).add
    (continuousOn_univ.mp (hF.comp hp.continuous.continuousOn hpM))).div_const 2
def upper (C : SteklovWindowMesh) (K : DiameterAlignedBody) (H₀ : ℝ) : Set Plane :=
  {z|C.midline K (euclideanX z)+C.guard H₀/4≤euclideanY z}
def lower (C : SteklovWindowMesh) (K : DiameterAlignedBody) (H₀ : ℝ) : Set Plane :=
  {z|euclideanY z≤C.midline K (euclideanX z)-C.guard H₀/4}
def buffer (C : SteklovWindowMesh) (K : DiameterAlignedBody) (H₀ : ℝ) (i : ℕ) : Set Plane :=
  (euclideanX ⁻¹' Icc (C.grid (i+1)+C.trim*C.step/2) (C.grid (i+2)-C.trim*C.step/2))∩C.upper K H₀
theorem upper_closed (C : SteklovWindowMesh) (K : DiameterAlignedBody) (H₀ : ℝ) : IsClosed (C.upper K H₀):=
  isClosed_le (((C.midline_cont K).comp euclideanX_lipschitz.continuous).add continuous_const) euclideanY_lipschitz.continuous
theorem lower_closed (C : SteklovWindowMesh) (K : DiameterAlignedBody) (H₀ : ℝ) : IsClosed (C.lower K H₀):=
  isClosed_le euclideanY_lipschitz.continuous (((C.midline_cont K).comp euclideanX_lipschitz.continuous).sub continuous_const)
theorem upper_lower_disjoint (C : SteklovWindowMesh) (K : DiameterAlignedBody) {H₀ : ℝ} (hH : 0<H₀) :
    Disjoint (C.upper K H₀) (C.lower K H₀) := by
  rw [Set.disjoint_left]
  intro z hz hw
  change C.midline K (euclideanX z)+C.guard H₀/4≤euclideanY z at hz
  change euclideanY z≤C.midline K (euclideanX z)-C.guard H₀/4 at hw
  linarith only [hz,hw,C.guard_pos hH]
theorem buffer_closed (C : SteklovWindowMesh) (K : DiameterAlignedBody) (H₀ : ℝ) (i : ℕ) :
    IsClosed (C.buffer K H₀ i) :=
  (isClosed_Icc.preimage euclideanX_lipschitz.continuous).inter (C.upper_closed K H₀)
theorem buffer_pairwise (C : SteklovWindowMesh) (K : DiameterAlignedBody) (H₀ : ℝ) :
    Pairwise fun i j=>Disjoint (C.buffer K H₀ i) (C.buffer K H₀ j) := by
  have hOrd {i j : ℕ} (h : i<j) : Disjoint (C.buffer K H₀ i) (C.buffer K H₀ j) := by
    rw [Set.disjoint_left]
    intro z hz hw
    have hx : euclideanX z≤C.grid (i+2)-C.trim*C.step/2:=hz.1.2
    have hy : C.grid (j+1)+C.trim*C.step/2≤euclideanX z:=hw.1.1
    have H:=C.grid_strict.monotone (show i+2≤j+1 by omega)
    linarith only [hx,hy,H,mul_pos C.trimpos C.step_pos]
  intro i j hij
  rcases lt_or_gt_of_ne hij with e|e
  · exact hOrd e
  · exact (hOrd e).symm
#print axioms SteklovWindowMesh.buffer_pairwise
end SteklovWindowMesh
end SharpSteklov
