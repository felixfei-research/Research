import LiebActualWeightedSlotBound

/-! Actual physical head Hilbert fibre and globally bounded normalized
direction. The normalized fibre agrees almost everywhere with Ψ/r
under the exact density law, including zero density where both
representatives vanish. This avoids a pointwise fibre-bound assumption
and supports weighted strong limits. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "V" => ActualSpinFibre N s K
local notation "L" => Lp V 2 (volume : Measure Y)

def actualPhysicalHeadFibre (v : X→V) (x : E) : L :=
  actualHilbertFibreL2 volume (fun p : E×Y=>v (Fin.cons p.1 p.2)) x

def actualBoundedPhysicalHeadFibre (v : X→V) (x : E) : L :=
  (Real.sqrt ((N+1:ℕ):ℝ))⁻¹ • actualHilbertDirection (actualPhysicalHeadFibre v x)

theorem actual_physical_head_fibre_MemLp (F : ActualPhysicalConfigApprox N d V) :
    MemLp (actualPhysicalHeadFibre F.value) 2 := by
  have h := (actual_head_fibre_strong F.headField).1.1
  have he : F.headField.fibre=actualPhysicalHeadFibre F.value := by
    unfold ActualFullSobolevField.fibre actualPhysicalHeadFibre
    congr 1
    funext p
    rcases p with ⟨x,y⟩
    change F.value (actualPhysicalConsSplit N d (x,y))=_
    rw [actual_physical_cons_split_apply]
  rw [he] at h; exact h

theorem actual_physical_head_fibre_density (v : X→V) (hv : MemLp v 2) (r : E→ℝ)
    (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x) :
    ∀ᵐ x ∂volume,(r x)^2=((N+1:ℕ):ℝ)*‖actualPhysicalHeadFibre v x‖^2 := by
  let p : E×Y→V := fun z=>v (Fin.cons z.1 z.2)
  have he := actual_physical_cons_split_measure N d
  have hp : MemLp p 2 ((volume : Measure E).prod (volume : Measure Y)) := by
    have h := hv.comp_measurePreserving he
    change MemLp (fun z : E×Y=>v (actualPhysicalConsSplit N d z)) 2 _ at h
    simpa only [p,show ∀ z : E×Y,actualPhysicalConsSplit N d z=Fin.cons z.1 z.2 by
      intro z; rcases z with ⟨x,y⟩; exact actual_physical_cons_split_apply x y] using h
  filter_upwards [hR,actual_Hilbert_fibre_L2_ae volume volume p hp] with x hx hP
  have hn := actual_Hilbert_fibre_L2_norm volume p x hP
  rw [hx,actualSpinPhysicalDensity]
  change ((N+1:ℕ):ℝ)*(∫ y,‖p (x,y)‖^2)=((N+1:ℕ):ℝ)*‖actualHilbertFibreL2 volume p x‖^2
  rw [hn]

theorem actual_bounded_physical_head_fibre_bound (v : X→V) (x : E) :
    ‖actualBoundedPhysicalHeadFibre v x‖≤(Real.sqrt ((N+1:ℕ):ℝ))⁻¹ := by
  unfold actualBoundedPhysicalHeadFibre
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (actual_Hilbert_direction_bound _)

theorem actual_bounded_physical_head_fibre_eq (v : X→V) (hv : MemLp v 2)
    (r : E→ℝ) (hr : ∀ x,0≤r x) (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x) :
    ∀ᵐ x ∂volume,actualBoundedPhysicalHeadFibre v x=(r x)⁻¹ • actualPhysicalHeadFibre v x := by
  filter_upwards [actual_physical_head_fibre_density v hv r hR] with x hx
  let C := Real.sqrt ((N+1:ℕ):ℝ)
  have hC : 0≤C := Real.sqrt_nonneg _
  have hrNorm : r x=C*‖actualPhysicalHeadFibre v x‖ := by
    apply (sq_eq_sq₀ (hr x) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact hx
  unfold actualBoundedPhysicalHeadFibre actualHilbertDirection
  rw [smul_smul]
  congr 1
  rw [hrNorm,mul_inv_rev,mul_comm]

theorem actual_physical_head_fibre_difference_energy (v w : X→V) (hv : MemLp v 2) (hw : MemLp w 2) :
    (∫ x,‖actualPhysicalHeadFibre v x-actualPhysicalHeadFibre w x‖^2)=∫ x,‖v x-w x‖^2 := by
  let p : X→E×Y := (actualPhysicalConsSplit N d).symm
  let e := actualPhysicalConsSplit N d
  have he := actual_physical_cons_split_measure N d
  have heq (z : E×Y) : e z=Fin.cons z.1 z.2 := by rcases z with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hv' : MemLp (v ∘ e) 2 ((volume : Measure E).prod (volume : Measure Y)) := hv.comp_measurePreserving he
  have hw' : MemLp (w ∘ e) 2 ((volume : Measure E).prod (volume : Measure Y)) := hw.comp_measurePreserving he
  have h := (actual_Hilbert_fibre_L2_difference_square_integrable volume volume (v ∘ e) (w ∘ e) hv' hw').2
  have hE := he.integral_comp e.measurableEmbedding (fun x=>‖v x-w x‖^2)
  change (∫ z : E×Y,‖v (e z)-w (e z)‖^2 ∂((volume : Measure E).prod (volume : Measure Y)))=_ at hE
  simp_rw [heq] at hE
  have hvEq : v ∘ e = (fun z : E×Y=>v (Fin.cons z.1 z.2)) := by funext z; rw [Function.comp_apply,heq]
  have hwEq : w ∘ e = (fun z : E×Y=>w (Fin.cons z.1 z.2)) := by funext z; rw [Function.comp_apply,heq]
  rw [hvEq,hwEq] at h
  exact h.trans hE
#print axioms actual_physical_head_fibre_MemLp
#print axioms actual_physical_head_fibre_density
#print axioms actual_bounded_physical_head_fibre_bound
#print axioms actual_bounded_physical_head_fibre_eq
#print axioms actual_physical_head_fibre_difference_energy
end LiebFiniteSpinSewing
