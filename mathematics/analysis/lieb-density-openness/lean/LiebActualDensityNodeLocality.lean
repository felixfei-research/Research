import LiebActualWeightedSlotStrong
/-! Physical density nodes force the entire wavefunction and all
Cartesian graph jets to vanish on each corresponding particle slot. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K
theorem actual_density_head_node_locality (r : E→ℝ) (v : X→V)
    (hr : Measurable r) (hv : MemLp v 2)
    (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x) :
    ∀ᵐ x ∂volume,r (x 0)=0→v x=0 := by
  let e := actualPhysicalConsSplit N d
  have he := actual_physical_cons_split_measure N d
  have hSide : ∀ᵐ x ∂volume,∀ᵐ y : Y ∂volume,r x=0→v (Fin.cons x y)=0 := by
    filter_upwards [hR,actual_spin_density_slice v hv] with x hx hI
    by_cases hz : r x=0
    · have hZero : (∫ y:Y,‖v (Fin.cons x y)‖^2)=0 := by
        change (r x)^2=((N+1:ℕ):ℝ)*(∫ y:Y,‖v (Fin.cons x y)‖^2) at hx
        have hC : 0<((N+1:ℕ):ℝ) := by positivity
        rw [hz,zero_pow (by decide : 2≠0),zero_eq_mul] at hx
        exact hx.resolve_left hC.ne'
      have hAE := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y:Y=>sq_nonneg ‖v (Fin.cons x y)‖) hI).mp hZero
      filter_upwards [hAE] with y hy _
      exact norm_eq_zero.mp (pow_eq_zero hy)
    · exact Eventually.of_forall fun y hy=>False.elim (hz hy)
  let a (p : E×Y) := r p.1
  let b (p : E×Y) := ‖v (e p)‖
  have ha : AEMeasurable a ((volume : Measure E).prod (volume : Measure Y)) := (hr.comp measurable_fst).aemeasurable
  have hb : AEMeasurable b ((volume : Measure E).prod (volume : Measure Y)) :=
    (hv.aestronglyMeasurable.norm.comp_quasiMeasurePreserving he.quasiMeasurePreserving).aemeasurable
  have hNorm : ∀ᵐ x ∂volume,∀ᵐ y ∂volume,a (x,y)=0→b (x,y)=0 := by
    simpa only [a,b,e,actual_physical_cons_split_apply,norm_eq_zero] using hSide
  have h := (he.symm e).quasiMeasurePreserving.ae
    (actual_ae_product_zero_implication (volume : Measure E) (volume : Measure Y) a b ha hb hNorm)
  have hfst (x:X) : (e.symm x).1=x 0 := by
    rfl
  simpa only [a,b,e.apply_symm_apply,hfst,norm_eq_zero] using h

theorem actual_density_slot_node_locality (r : E→ℝ) (F : ActualPhysicalConfigApprox N d V)
    (hr : Measurable r)
    (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity F.value x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖F.value (actualPhysicalPermute σ x)‖=‖F.value x‖)
    (j : J) (i : J×Fin (d+1)) :
    ∀ᵐ x ∂volume,r (x j)=0→F.value x=0 ∧ F.jet i x=0 := by
  let σ := Equiv.swap (0:J) j
  let e := actualPhysicalPermute (d:=d) σ
  have he := actual_physical_permute_measure (d:=d) σ
  have h := he.quasiMeasurePreserving.ae (actual_density_head_node_locality r F.value hr F.valueMem hR)
  filter_upwards [h,hSym σ,actual_configuration_Hilbert_jet_locality F i] with x hx hh hl hz
  have hZ : F.value (e x)=0 := hx (by simpa only [e,actual_physical_permute_apply,σ,Equiv.swap_apply_left] using hz)
  have hv : F.value x=0 := by
    apply norm_eq_zero.mp
    rw [←hh]
    exact norm_eq_zero.mpr hZ
  exact ⟨hv,hl hv⟩
#print axioms actual_density_head_node_locality
#print axioms actual_density_slot_node_locality
end LiebFiniteSpinSewing
