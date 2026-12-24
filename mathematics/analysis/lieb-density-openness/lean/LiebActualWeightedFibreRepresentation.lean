import LiebActualNormalizedPhysicalFibre

/-! The true physical fibre of the density-weighted slot equals the
numerator times the bounded normalized Hilbert fibre. This is
an actual L² quotient identity, verified by almost-everywhere
representatives rather than assumed as an abstract slice map. -/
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

theorem actual_physical_head_fibre_ae (v : X→V) (hv : MemLp v 2) :
    ∀ᵐ x : E ∂volume,MemLp (fun y : Y=>v (Fin.cons x y)) 2 := by
  let p : E×Y→V := fun z=>v (Fin.cons z.1 z.2)
  have he := actual_physical_cons_split_measure N d
  have hp : MemLp p 2 ((volume : Measure E).prod (volume : Measure Y)) := by
    have h := hv.comp_measurePreserving he
    change MemLp (fun z : E×Y=>v (actualPhysicalConsSplit N d z)) 2 _ at h
    simpa only [p,show ∀ z : E×Y,actualPhysicalConsSplit N d z=Fin.cons z.1 z.2 by
      intro z; rcases z with ⟨x,y⟩; exact actual_physical_cons_split_apply x y] using h
  exact actual_Hilbert_fibre_L2_ae volume volume p hp

theorem actual_weighted_physical_head_fibre_representation (r D : E→ℝ) (v : X→V)
    (hv : MemLp v 2) (hU : MemLp (actualDensityWeightedSlot r D v 0) 2)
    (hr : ∀ x,0≤r x) (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x) :
    ∀ᵐ x ∂volume,actualPhysicalHeadFibre (actualDensityWeightedSlot r D v 0) x=
      D x • actualBoundedPhysicalHeadFibre v x := by
  filter_upwards [actual_physical_head_fibre_ae v hv,
    actual_physical_head_fibre_ae (actualDensityWeightedSlot r D v 0) hU,
    actual_bounded_physical_head_fibre_eq v hv r hr hR] with x hV hW hx
  rw [hx,smul_smul]
  unfold actualPhysicalHeadFibre actualHilbertFibreL2
  rw [dif_pos hW,dif_pos hV]
  apply Lp.ext
  filter_upwards [hW.coeFn_toLp,hV.coeFn_toLp,Lp.coeFn_smul (D x*(r x)⁻¹) (hV.toLp (fun y=>v (Fin.cons x y)))] with y hW' hV' hS
  rw [hW',hS]
  change (D x/r x) • v (Fin.cons x y)=(D x*(r x)⁻¹) • (hV.toLp (fun y=>v (Fin.cons x y))) y
  rw [hV',div_eq_mul_inv]

theorem actual_bounded_physical_fibre_measurable (F : ActualPhysicalConfigApprox N d V) :
    AEStronglyMeasurable (actualBoundedPhysicalHeadFibre F.value) volume := by
  have h := (actual_physical_head_fibre_MemLp F).aestronglyMeasurable
  exact (actual_Hilbert_direction_measurable volume _ h).const_smul ((Real.sqrt ((N+1:ℕ):ℝ))⁻¹)
#print axioms actual_physical_head_fibre_ae
#print axioms actual_weighted_physical_head_fibre_representation
#print axioms actual_bounded_physical_fibre_measurable
end LiebFiniteSpinSewing
