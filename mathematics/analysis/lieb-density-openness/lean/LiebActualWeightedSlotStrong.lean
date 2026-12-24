import LiebActualWeightedHeadStrong

/-! Transport the physical weighted-head strong limit to every
particle using the original common signed spin permutation law.
The *difference* of actual weighted slots transforms by the same
unit sign, so no unjustified symmetry of independently weighted
fields is required. -/
set_option maxHeartbeats 1700000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s

theorem actual_weighted_slot_difference_transport (r D r0 D0 : E→ℝ) (v v0 : X→V)
    (σ : Equiv.Perm J) (sgn : ℝ) (hs : |sgn|=1)
    (h : ∀ᵐ x ∂volume,∀ a : A,v (actualPhysicalPermute σ x) (fun j=>a (σ j))=sgn • v x a)
    (h0 : ∀ᵐ x ∂volume,∀ a : A,v0 (actualPhysicalPermute σ x) (fun j=>a (σ j))=sgn • v0 x a)
    (j : J) (hj : σ 0=j) :
    (∫ x,‖actualDensityWeightedSlot r D v j x-actualDensityWeightedSlot r0 D0 v0 j x‖^2)=
      ∫ x,‖actualDensityWeightedSlot r D v 0 x-actualDensityWeightedSlot r0 D0 v0 0 x‖^2 := by
  let e := actualPhysicalPermute (d:=d) σ
  have he := actual_physical_permute_measure (d:=d) σ
  let g x := actualDensityWeightedSlot r D v 0 x-actualDensityWeightedSlot r0 D0 v0 0 x
  let f x := actualDensityWeightedSlot r D v j x-actualDensityWeightedSlot r0 D0 v0 j x
  change (∫ x,‖f x‖^2)=∫ x,‖g x‖^2
  rw [←he.integral_comp e.measurableEmbedding (fun x=>‖g x‖^2)]
  apply integral_congr_ae
  filter_upwards [h,h0] with x hx hx0
  have hNorm := actual_spin_norm_unit_relabel σ (f x) (g (e x)) sgn hs (by
    intro a
    simp only [f,g,e,actualDensityWeightedSlot,PiLp.sub_apply,PiLp.smul_apply,actual_physical_permute_apply,hj,
      hx,hx0,smul_smul,smul_sub,mul_comm])
  rw [hNorm]

theorem actual_weighted_physical_slot_strong (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (r D : ℕ→E→ℝ) (r0 D0 : E→ℝ)
    (hr : ∀ n,Measurable (r n)) (hD : ∀ n,Measurable (D n)) (hr0 : Measurable r0) (hD0 : Measurable D0)
    (hDM : ∀ n,MemLp (D n) 2) (hDM0 : MemLp D0 2)
    (hrn : ∀ n x,0≤r n x) (hrn0 : ∀ x,0≤r0 x)
    (hR : ∀ n,∀ᵐ x ∂volume,(r n x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0 x)^2=actualSpinPhysicalDensity F0.value x)
    (hz : ∀ n,∀ᵐ x ∂volume,r n x=0→D n x=0)
    (hz0 : ∀ᵐ x ∂volume,r0 x=0→D0 x=0)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hDs : Tendsto (fun n=>∫ x,(D n x-D0 x)^2) atTop (𝓝 0))
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ a : A,(F n).value (actualPhysicalPermute σ x) (fun j=>a (σ j))=sgn σ • (F n).value x a)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ a : A,F0.value (actualPhysicalPermute σ x) (fun j=>a (σ j))=sgn σ • F0.value x a)
    (j : J) :
    Tendsto (fun n=>∫ x,‖actualDensityWeightedSlot (r n) (D n) (F n).value j x-
      actualDensityWeightedSlot r0 D0 F0.value j x‖^2) atTop (𝓝 0) := by
  have h := actual_weighted_physical_head_strong F F0 r D r0 D0 hr hD hr0 hD0 hDM hDM0 hrn hrn0 hR hR0 hz hz0 hF hDs
  apply h.congr'
  filter_upwards [] with n
  exact (actual_weighted_slot_difference_transport (r n) (D n) r0 D0 (F n).value F0.value
    (Equiv.swap 0 j) (sgn _) (hs _) (hLaw n _) (hLaw0 _) j (Equiv.swap_apply_left _ _)).symm
#print axioms actual_weighted_slot_difference_transport
#print axioms actual_weighted_physical_slot_strong
end LiebFiniteSpinSewing
