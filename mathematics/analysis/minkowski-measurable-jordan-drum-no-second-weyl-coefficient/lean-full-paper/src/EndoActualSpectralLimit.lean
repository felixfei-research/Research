import EndoOriginalCountBrackets
open Set MeasureTheory EndoSpray EndoJordan Filter
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
theorem endo_actual_spectral_limit {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    (area : ℝ) (areaSum : area=paperArea D (2*q)+passageTotalArea D q)
    (i : ℕ→ℕ) (hi : Tendsto i atTop atTop) (m : Bool) (hm : ∀ n, decide ((i n+1)%2=1) = m) :
    Tendsto (fun n => connectedRemainder D (endoActualCount hd hD q) area (spectralEnergy D (paperMid (2*q) (i n)))) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂volume.restrict (Ioi 0))) := by
  let M:=endoPaperMixedCount D q
  obtain ⟨W,bounds,ground,stable⟩:=endo_paper_room_excess D q
  let p := 2*q
  let J : ℕ→ℝ := fun n=>paperMid p (i n)
  have hJ (n : ℕ) : 0<J n := paperMid_pos p (i n)
  have hInf : Tendsto J atTop atTop := (paperMid_inf p).comp hi
  have hd0 : 0<D := by linarith
  have hR := paper_spray_limit p hd hD i hi m hm
  have hPassL := passage_normalized_vanishes hd q false J hJ hInf
  have hPassU := passage_normalized_vanishes hd q true J hJ hInf
  have hMix := normalized_full_excess hd hD p W M 8 1 (by norm_num) zero_lt_one bounds ground stable J hJ hInf
  let L (en : ℝ) := paperCount D p (paperSignal p) en+passageCounts D q false en
  let U (en : ℝ) := mixedRoomCounts D p M en+passageCounts D q true en
  let R (F : ℝ→ℝ) (en : ℝ) := (F en-area*en/(4*Real.pi))/en^(D/2)
  have hL : Tendsto (fun n => R L (spectralEnergy D (J n))) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂volume.restrict (Ioi 0))) := by
    have hh := hR.add hPassL
    simp only [add_zero] at hh
    apply hh.congr
    intro n
    have he : 0≤spectralEnergy D (J n) := Real.rpow_nonneg (hJ n).le _
    unfold R L paperRemainder
    rw [areaSum,energy_normalization hd0 (hJ n)]
    change _ = _
    have hg : ((paperMid p (i n))^(2/D))^(D/2)=J n := energy_normalization hd0 (hJ n)
    rw [hg]
    dsimp only [spectralEnergy,J,p]
    ring
  have hU : Tendsto (fun n => R U (spectralEnergy D (J n))) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂volume.restrict (Ioi 0))) := by
    have hh := (hR.add hPassU).add hMix
    simp only [add_zero] at hh
    apply hh.congr
    intro n
    have he : 0≤spectralEnergy D (J n) := Real.rpow_nonneg (hJ n).le _
    unfold R U paperRemainder
    rw [room_direct_sum_identity hd hD p W M ground _ he,areaSum,energy_normalization hd0 (hJ n)]
    have hg : ((paperMid p (i n))^(2/D))^(D/2)=J n := energy_normalization hd0 (hJ n)
    rw [hg]
    dsimp only [spectralEnergy,J,p]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun n=>?_) (fun n=>?_)
  · unfold R connectedRemainder
    rw [energy_normalization hd0 (hJ n)]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (endo_actual_count_brackets hd hD q hq (Real.rpow_nonneg (hJ n).le _)).1 _) (hJ n).le
  · unfold R connectedRemainder
    rw [energy_normalization hd0 (hJ n)]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (endo_actual_count_brackets hd hD q hq (Real.rpow_nonneg (hJ n).le _)).2 _) (hJ n).le

#print axioms endo_actual_spectral_limit
end EndoConnected
