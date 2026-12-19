import BoseActualPerronSectors

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace
noncomputable section
namespace BoseTransfer
open Classical

theorem actual_history_ordered_ae :
    ∀ᵐ a : BondHistory ∂bondMeasure, StrictMono a.2 := by
  unfold bondMeasure
  rw [Measure.ae_sum_iff]
  intro s
  apply (historyEmbedding s).ae_map_iff.mpr
  filter_upwards [ae_restrict_mem (simplex_measurable s.1 1)] with x hx
  exact hx.1

theorem actual_endpoint_enn_support_ae (β U μ J : ℝ) (hβJ : 0 < β*J) (w : ℤ) (s : Bool) :
    ∀ᵐ a : BondHistory ∂bondMeasure,
      0 < ennEndpointKernel β U μ J (if s then -w else w) s a ↔ a ∈ historySector w := by
  filter_upwards [actual_history_ordered_ae] with a ha
  cases s
  · have ht : Function.Injective (joinTimes emptyBoseBondHistory a) := by
      simpa using endpoint_join_time_injective a ha false
    change 0 < infiniteShiftedKernel β U μ J w emptyBoseBondHistory a ↔ historyCharge a = w
    rw [actual_shifted_kernel_support β U μ J hβJ w _ _ ht,empty_bose_history_charge]
    omega
  · have ht : Function.Injective (joinTimes a emptyBoseBondHistory) := by
      simpa using endpoint_join_time_injective a ha true
    change 0 < infiniteShiftedKernel β U μ J (-w) a emptyBoseBondHistory ↔ historyCharge a = w
    rw [actual_shifted_kernel_support β U μ J hβJ (-w) _ _ ht,empty_bose_history_charge]
    omega

theorem actual_endpoint_l2_support_ae (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J)
    (w : ℤ) (s : Bool) :
    ∀ᵐ a : BondHistory ∂bondMeasure,
      0 < boseEndpointL2 β U μ J hβ hU hJ.le (if s then -w else w) s a ↔ a ∈ historySector w := by
  filter_upwards [actual_endpoint_enn_support_ae β U μ J (mul_pos hβ hJ) w s,
    boseEndpointL2_represents β U μ J hβ hU hJ.le (if s then -w else w) s] with a ha hb
  rw [hb,ENNReal.ofReal_pos] at ha
  exact ha

theorem bose_zero_boundary_eq_one {L Q : ℕ} (x y : Fin L) (hxy : x ≠ y) :
    (BoseWinding.boundary (Q:=Q) x y 0) = 1 := by
  rw [boundary_tensor_exact x y hxy]
  ext a b
  have hz (i : Fin L) : chargeAtSites x y 0 i = 0 := by simp [chargeAtSites]
  simp only [hz,manySiteTensor,siteBoundaryShift,add_zero,Int.ofNat_inj,Matrix.one_apply]
  by_cases h : a = b
  · subst b
    simp
  · rw [if_neg h]
    have hh : ∃ i, (a i).val ≠ (b i).val := by
      by_contra hn
      push_neg at hn
      exact h (funext fun i => Fin.ext (hn i))
    obtain ⟨i,hi⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem actual_zero_charge_is_open {L Q : ℕ} (hL : 2 ≤ L) (β U μ J : ℝ) :
    BoseWinding.chargedZ L Q hL β U μ J 0 = BoseWinding.Z (L:=L) (Q:=Q) β U μ J := by
  have hxy : BoseWinding.endpointLeft L hL ≠ BoseWinding.endpointRight L hL := by
    intro h
    have he := congrArg Fin.val h
    change 0 = L-1 at he
    omega
  simp [BoseWinding.chargedZ,BoseWinding.Z,bose_zero_boundary_eq_one _ _ hxy]

theorem timeSimplex_open_pos (n : ℕ) : 0 < (volume : Measure (Times n)) (timeSimplex n 1) := by
  have ho : IsOpen (timeSimplex n 1) := by
    have h : timeSimplex n 1 =
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x | x i < x j}) ∩
          ⋂ i : Fin n, (fun x : Times n => x i) ⁻¹' Ioo 0 1 := by
      ext x
      simp [timeSimplex,StrictMono]
    rw [h]
    exact (isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
      isOpen_iInter_of_finite (fun _ => isOpen_lt (continuous_apply i) (continuous_apply j))))).inter
        (isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i)))
  apply ho.measure_pos volume
  let a := fun i : Fin n => ((i.val : ℝ)+1)/(n+1)
  have hh : 0 < (n : ℝ)+1 := by positivity
  refine ⟨a,⟨?_,?_⟩⟩
  · intro i j hij
    have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact (div_lt_div_iff_of_pos_right hh).mpr (add_lt_add_right h 1)
  · intro i
    refine ⟨div_pos (by positivity) hh, (div_lt_one hh).mpr ?_⟩
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    linarith

theorem actual_historySector_mass_pos (w : ℤ) : 0 < bondMeasure (historySector w) := by
  let s : MarkShape := ⟨w.natAbs, fun _ => decide (0 ≤ w)⟩
  have hs (x : Times s.1) : ((⟨s,x⟩ : BondHistory)) ∈ historySector w := by
    change (∑ i : Fin s.1, markCharge (s.2 i)) = w
    by_cases hh : 0 ≤ w
    · have hw : (w.natAbs : ℤ) = w := by omega
      simp [s,hh,markCharge,hw]
    · have hw : (w.natAbs : ℤ) = -w := by omega
      simp [s,hh,markCharge,hw]
  unfold bondMeasure
  rw [Measure.sum_apply _ (historySector_measurable w)]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum s)
  rw [Measure.map_apply (measurable_history_mk s) (historySector_measurable w)]
  have hu : (fun x : Times s.1 => (⟨s,x⟩ : BondHistory)) ⁻¹' historySector w = univ := by
    exact Set.eq_univ_of_forall hs
  rw [hu,Measure.restrict_apply_univ]
  exact timeSimplex_open_pos _

theorem positive_sector_L2_overlap (w : ℤ) (f g : HistL2 bondMeasure)
    (hf0 : ∀ᵐ a ∂bondMeasure, 0 ≤ f a)
    (hg0 : ∀ᵐ a ∂bondMeasure, 0 ≤ g a)
    (hf : ∀ᵐ a ∂bondMeasure, 0 < f a ↔ a ∈ historySector w)
    (hg : ∀ᵐ a ∂bondMeasure, 0 < g a ↔ a ∈ historySector w) :
    0 < ⟪f,g⟫_ℝ := by
  rw [L2.inner_def]
  have hI := L2.integrable_inner (𝕜:=ℝ) f g
  have hn : ∀ᵐ a ∂bondMeasure, 0 ≤ ⟪f a,g a⟫_ℝ := by
    filter_upwards [hf0,hg0] with a ha hb
    exact mul_nonneg hb ha
  rw [integral_pos_iff_support_of_nonneg_ae hn hI]
  have he : Function.support (fun a => ⟪f a,g a⟫_ℝ) =ᵐ[bondMeasure] historySector w := by
    filter_upwards [hf0,hg0,hf,hg] with a hf0' hg0' hfa hga
    change (g a * f a ≠ 0) = (a ∈ historySector w)
    apply propext
    constructor
    · intro h
      exact hfa.mp (lt_of_le_of_ne hf0' (Ne.symm (fun hh => h (by rw [hh,mul_zero]))))
    · intro h
      exact ne_of_gt (mul_pos (hga.mpr h) (hfa.mpr h))
  rw [measure_congr he]
  exact actual_historySector_mass_pos w

#print axioms actual_historySector_mass_pos
#print axioms positive_sector_L2_overlap
#print axioms actual_endpoint_l2_support_ae
#print axioms actual_zero_charge_is_open
end BoseTransfer
