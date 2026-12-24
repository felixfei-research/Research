import LiebActualConstructedBDiagonal

/-! Literal density-weighted derivative factor on the actual
configuration-space finite-spin Hilbert wavefunction. Physical Fubini
and particle permutations give exact L² energy of D/r times Ψ.
This handles unbounded coefficients without assuming their global
ordinary L² or the integrability of the product. -/
set_option maxHeartbeats 1500000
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

def actualDensityWeightedSlot (r D : E→ℝ) (v : X→V) (j : J) (x : X) :=
  (D (x j)/r (x j)) • v x

theorem actual_density_weighted_head_L2 (r D : E→ℝ) (v : X→V)
    (hr : Measurable r) (hD : Measurable D) (hDM : MemLp D 2) (hv : MemLp v 2)
    (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (hZero : ∀ᵐ x ∂volume,r x=0→D x=0) :
    MemLp (actualDensityWeightedSlot r D v 0) 2 ∧
      (∫ x,‖actualDensityWeightedSlot r D v 0 x‖^2)=
        (∫ x,(D x)^2)/((N+1:ℕ):ℝ) := by
  let C : ℝ := (N+1:ℕ)
  have hC : 0<C := by positivity
  let q x := D x/r x
  let e := actualPhysicalConsSplit N d
  have he := actual_physical_cons_split_measure N d
  have heq (z : E×Y) : e z=Fin.cons z.1 z.2 := by rcases z with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  let U x := actualDensityWeightedSlot r D v 0 x
  let F (p : E×Y) := ‖U (e p)‖^2
  have hqm : Measurable q := hD.div hr
  have hUM : AEStronglyMeasurable U volume := (hqm.comp (measurable_pi_apply 0)).aestronglyMeasurable.smul hv.aestronglyMeasurable
  have hFM : AEStronglyMeasurable F ((volume : Measure E).prod (volume : Measure Y)) :=
    ((hUM.comp_quasiMeasurePreserving he.quasiMeasurePreserving).norm.pow 2)
  have hF (x : E) (y : Y) : F (x,y)=(q x)^2*‖v (Fin.cons x y)‖^2 := by
    simp only [F,U,actualDensityWeightedSlot,heq,Fin.cons_zero,q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hSlice := actual_spin_density_slice v hv
  have hFI : ∀ᵐ x ∂volume,Integrable (fun y : Y=>F (x,y)) := by
    filter_upwards [hSlice] with x hx
    simp_rw [hF]
    exact hx.const_mul _
  have hInt : ∀ᵐ x ∂volume,(∫ y : Y,F (x,y))=(D x)^2/C := by
    filter_upwards [hR,hZero] with x hx hz
    simp_rw [hF]
    rw [integral_const_mul]
    change (r x)^2=C*(∫ y : Y,‖v (Fin.cons x y)‖^2) at hx
    by_cases h : r x=0
    · simp [q,h,hz h]
    · rw [show (∫ y : Y,‖v (Fin.cons x y)‖^2)=(r x)^2/C by
        apply (eq_div_iff hC.ne').mpr; linarith only [hx]]
      unfold q
      field_simp [h,hC.ne']
  have hDI := (memLp_two_iff_integrable_sq hDM.aestronglyMeasurable).mp hDM
  have hInner : Integrable (fun x=>∫ y : Y,‖F (x,y)‖) := by
    refine ((hDI.div_const C).congr ?_)
    filter_upwards [hInt] with x hx
    rw [←hx]
    apply integral_congr_ae
    filter_upwards [] with y
    exact (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hFInt := (integrable_prod_iff hFM).mpr ⟨hFI,hInner⟩
  have hUI : Integrable (fun x=>‖U x‖^2) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp hFInt
  have hEq := he.integral_comp e.measurableEmbedding (fun x=>‖U x‖^2)
  change (∫ p : E×Y,F p ∂((volume : Measure E).prod (volume : Measure Y)))=∫ x,‖U x‖^2 at hEq
  have hE : (∫ x,‖U x‖^2)=(∫ x,(D x)^2)/C := by
    rw [←hEq,integral_prod F hFInt,integral_congr_ae hInt,integral_div]
  exact ⟨(memLp_two_iff_integrable_sq_norm hUM).mpr hUI,hE⟩

theorem actual_density_weighted_slot_L2 (r D : E→ℝ) (v : X→V)
    (hr : Measurable r) (hD : Measurable D) (hDM : MemLp D 2) (hv : MemLp v 2)
    (hR : ∀ᵐ x ∂volume,(r x)^2=actualSpinPhysicalDensity v x)
    (hZero : ∀ᵐ x ∂volume,r x=0→D x=0)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖v (actualPhysicalPermute σ x)‖=‖v x‖)
    (j : J) :
    MemLp (actualDensityWeightedSlot r D v j) 2 ∧
      (∫ x,‖actualDensityWeightedSlot r D v j x‖^2)=(∫ x,(D x)^2)/((N+1:ℕ):ℝ) := by
  obtain ⟨hH,hI⟩ := actual_density_weighted_head_L2 r D v hr hD hDM hv hR hZero
  let σ := Equiv.swap (0:J) j
  let e := actualPhysicalPermute (d:=d) σ
  have he := actual_physical_permute_measure (d:=d) σ
  have hNorm : (fun x=>‖actualDensityWeightedSlot r D v j x‖)=ᵐ[volume]
      (fun x=>‖actualDensityWeightedSlot r D v 0 (e x)‖) := by
    filter_upwards [hSym σ] with x hx
    simp only [actualDensityWeightedSlot,norm_smul,e,actual_physical_permute_apply,σ,Equiv.swap_apply_left,hx]
  have hUM : AEStronglyMeasurable (actualDensityWeightedSlot r D v j) volume :=
    (((hD.div hr).comp (measurable_pi_apply j)).aestronglyMeasurable).smul hv.aestronglyMeasurable
  have hL := (hH.comp_measurePreserving he).norm
  have hj : MemLp (actualDensityWeightedSlot r D v j) 2 := (memLp_norm_iff hUM).mp ((memLp_congr_ae hNorm).mpr hL)
  refine ⟨hj,?_⟩
  rw [←hI,←he.integral_comp e.measurableEmbedding (fun x=>‖actualDensityWeightedSlot r D v 0 x‖^2)]
  exact integral_congr_ae (hNorm.mono (fun x hx=>by simp only [hx,e]))

#print axioms actual_density_weighted_head_L2
#print axioms actual_density_weighted_slot_L2
end LiebFiniteSpinSewing
