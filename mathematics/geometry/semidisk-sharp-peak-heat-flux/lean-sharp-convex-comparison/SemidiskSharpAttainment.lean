import SemidiskUniversal
import SemidiskMidpoint

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology NNReal

theorem first_positive_j1_zero_unique {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hza : j1 a=0) (hzb : j1 b=0)
    (hna : ∀ t∈Ioo 0 a,0<j1 t) (hnb : ∀ t∈Ioo 0 b,0<j1 t) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((hnb _ ⟨ha,h⟩).ne' hza).elim
  · exact h
  · exact ((hna _ ⟨hb,h⟩).ne' hzb).elim

theorem same_first_root_model_attains_sharp
    {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ t∈Ioo 0 j,0<j1 t) :
    firstRayleigh (j/k)=k^2 ∧
    (∫ p in domain (j/k),(normalizedMode k j p)^2)=1 ∧
    IsLeast {L : ℝ | ∀ᵐ x ∂(volume.restrict (Ioo (-(j/k)) (j/k))),
      diameterFlux k j x≤L} (fluxCap k j) ∧
    fluxCap k j/k^2=1/(Real.sqrt Real.pi*j*|j0 j|) := by
  have hR : 0<j/k := div_pos hj hk
  have hP := actual_boundary_normal_peak hk hj hz hFirst
  refine ⟨rayleigh_first_root hk hj hz hFirst,normalized_mode_mass_one hk hj hz hFirst,?_,hP.2.2.2⟩
  constructor
  · change ∀ᵐ x ∂(volume.restrict (Ioo (-(j/k)) (j/k))),diameterFlux k j x≤fluxCap k j
    filter_upwards with x
    obtain ⟨g,hg,hgB⟩ := hP.2.1 x
    unfold diameterFlux fluxCap
    rw [hg.deriv]
    exact (le_abs_self _).trans hgB
  · intro L hL
    change (∀ᵐ x ∂(volume.restrict (Ioo (-(j/k)) (j/k))),diameterFlux k j x≤L) at hL
    by_contra h
    have hq : L < k/(2*normFactor k j) := lt_of_not_ge h
    obtain ⟨δ,hδ,hδR,hPos⟩ := midpoint_peak_positive_length hR hq
    have hss : Ioo (-δ) δ ⊆ Ioo (-(j/k)) (j/k) :=
      fun _ hx=>⟨(neg_le_neg hδR).trans_lt hx.1,hx.2.trans_le hδR⟩
    have hE := ae_restrict_of_ae_restrict_of_subset hss hL
    have hFalse : ∀ᵐ x ∂(volume.restrict (Ioo (-δ) δ)),False := by
      filter_upwards [hE,ae_restrict_mem measurableSet_Ioo] with x hx hxs
      exact (not_lt_of_ge hx) (hPos x hxs)
    have hz : volume (Ioo (-δ) δ)=0 := by
      have H : (volume.restrict (Ioo (-δ) δ)) univ=0 := by
        rw [ae_iff] at hFalse
        simpa only [not_false_eq_true,Set.setOf_true] using hFalse
      simpa only [Measure.restrict_apply_univ] using H
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
    linarith

#print axioms same_first_root_model_attains_sharp
end SemidiskModel
