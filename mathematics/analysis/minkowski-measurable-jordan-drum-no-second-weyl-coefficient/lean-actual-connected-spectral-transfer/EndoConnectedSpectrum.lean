import EndoFormBracketing
import EndoPassageSpectrum
import EndoTotalExcess

open Set MeasureTheory EndoSpray EndoJordan Filter
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected

def passageCounts (D : ℝ) (q : ℕ) (isMixed : Bool) (en : ℝ) : ℝ :=
  ∑' k : PassageId q, (if isMixed then passageMCount else passageDCount) (passSide D q k) en

def mixedRoomCounts (D : ℝ) (p : ℕ) (M : ℕ→Fin 3→ℝ→ℕ) (en : ℝ) : ℝ :=
  ∑' k, pairMixed M k (paperSignal p k) (en*paperScale D p k^2)

def spectralEnergy (D J : ℝ) : ℝ := J^(2/D)

theorem energy_normalization {D J : ℝ} (hD : 0<D) (hJ : 0<J) :
    (spectralEnergy D J)^(D/2)=J := by
  rw [spectralEnergy,←Real.rpow_mul hJ.le,show (2/D)*(D/2)=1 by field_simp,Real.rpow_one]

theorem passage_normalized_vanishes {D : ℝ} (hd : 1<D) (q : ℕ) (isMixed : Bool)
    (J : ℕ→ℝ) (hJ : ∀ n, 0<J n) (hInf : Tendsto J atTop atTop) :
    Tendsto (fun n=>(passageCounts D q isMixed (spectralEnergy D (J n)) -
      passageTotalArea D q*spectralEnergy D (J n)/(4*Real.pi))/J n) atTop (𝓝 0) := by
  have hd0 : 0<D := by linarith
  have hExp : 0<1-1/D := by
    have h1 : 1/D<1 := (div_lt_iff₀ hd0).2 (by simpa using hd)
    linarith
  let C := (3/Real.pi)*(∑' k : PassageId q,passSide D q k)
  have hu : Tendsto (fun n => C*(J n)^(1/D-1)) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop hExp).comp hInf).const_mul C
    simpa only [show -(1-1/D)=1/D-1 by ring,mul_zero] using hh
  apply squeeze_zero_norm (fun n=>?_) hu
  have hn0 : 0≤spectralEnergy D (J n) := Real.rpow_nonneg (hJ n).le _
  have hB := (passage_error_sum D hd0 q (spectralEnergy D (J n)) hn0 isMixed).2
  rw [norm_div,Real.norm_of_nonneg (hJ n).le]
  refine (div_le_div_of_nonneg_right hB (hJ n).le).trans_eq ?_
  have hS : Real.sqrt (spectralEnergy D (J n))=(J n)^(1/D) := by
    rw [spectralEnergy,Real.sqrt_eq_rpow,←Real.rpow_mul (hJ n).le,
      show (2/D)*(1/2)=1/D by ring]
  rw [hS]
  rw [←show (J n)^(1/D)/(J n)=(J n)^(1/D-1) by rw [Real.rpow_sub (hJ n),Real.rpow_one]]
  unfold C
  ring

theorem room_direct_sum_identity {D : ℝ} (hd : 1<D) (hD : D<2) (p W : ℕ)
    (M : ℕ→Fin 3→ℝ→ℕ) (ground : ∀ j≥W, ∀ v, 0≤v → v<1 → pairExcess M p j v=0)
    (en : ℝ) (he : 0≤en) :
    mixedRoomCounts D p M en = paperCount D p (paperSignal p) en +
      ∑' j, pairExcess M p j (en*paperScale D p j^2) := by
  have h1 := sum_paperPairCount (energy:=en) hd hD p (paperSignal p)
  have h2 := excess_summable hd hD p W M en 1 he zero_lt_one ground
  unfold mixedRoomCounts paperCount
  rw [←h1.tsum_add h2]
  apply tsum_congr
  intro j
  unfold pairExcess
  ring

def connectedRemainder (D : ℝ) (N : ℝ→ℕ) (area : ℝ) (en : ℝ) : ℝ :=
  ((N en:ℝ)-area*en/(4*Real.pi))/en^(D/2)

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem connected_spectral_limit {D : ℝ} (hd : 1<D) (hD : D<2) (q W : ℕ)
    (M : ℕ→Fin 3→ℝ→ℕ)
    (bounds : ∀ j v, 0≤v→0≤pairExcess M (2*q) j v ∧ pairExcess M (2*q) j v≤8*(1+Real.sqrt v))
    (ground : ∀ j≥W, ∀ v, 0≤v → v<1 → pairExcess M (2*q) j v=0)
    (stable : ∀ (k : ℕ→ℕ) (v : ℕ→ℝ) (w : ℝ), Tendsto k atTop atTop → Tendsto v atTop (𝓝 w) →
      0≤w → w∉badEnergies → ∀ᶠ n in atTop, pairExcess M (2*q) (k n) (v n)=0)
    (cutDirCore globalCore : Set (E×K)) (mixedGraph : Submodule ℝ (E×K))
    (closedM : IsClosed (mixedGraph : Set (E×K)))
    (cutExtension : cutDirCore⊆globalCore) (globalRestriction : globalCore⊆mixedGraph)
    (Nlo N Nhi : ℝ→ℕ)
    (hLo : FormCounts (completedGraph cutDirCore) Nlo)
    (hN : FormCounts (completedGraph globalCore) N)
    (hHi : FormCounts mixedGraph Nhi)
    (loSum : ∀ en≥0, (Nlo en:ℝ)=paperCount D (2*q) (paperSignal (2*q)) en+passageCounts D q false en)
    (hiSum : ∀ en≥0, (Nhi en:ℝ)=mixedRoomCounts D (2*q) M en+passageCounts D q true en)
    (area : ℝ) (areaSum : area=paperArea D (2*q)+passageTotalArea D q)
    (i : ℕ→ℕ) (hi : Tendsto i atTop atTop) (m : Bool) (hm : ∀ n, decide ((i n+1)%2=1) = m) :
    Tendsto (fun n => connectedRemainder D N area (spectralEnergy D (paperMid (2*q) (i n)))) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂volume.restrict (Ioi 0))) := by
  let p := 2*q
  let J : ℕ→ℝ := fun n=>paperMid p (i n)
  have hJ (n : ℕ) : 0<J n := paperMid_pos p (i n)
  have hInf : Tendsto J atTop atTop := (paperMid_inf p).comp hi
  have hd0 : 0<D := by linarith
  have hR := paper_spray_limit p hd hD i hi m hm
  have hPassL := passage_normalized_vanishes hd q false J hJ hInf
  have hPassU := passage_normalized_vanishes hd q true J hJ hInf
  have hMix := normalized_full_excess hd hD p W M 8 1 (by norm_num) zero_lt_one bounds ground stable J hJ hInf
  have hBracket := smoothCores_form_bracket cutDirCore globalCore mixedGraph closedM cutExtension globalRestriction
    Nlo N Nhi hLo hN hHi
  have hL : Tendsto (fun n => connectedRemainder D Nlo area (spectralEnergy D (J n))) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂volume.restrict (Ioi 0))) := by
    have hh := hR.add hPassL
    simp only [add_zero] at hh
    apply hh.congr
    intro n
    have he : 0≤spectralEnergy D (J n) := Real.rpow_nonneg (hJ n).le _
    unfold connectedRemainder paperRemainder
    rw [loSum _ he,areaSum,energy_normalization hd0 (hJ n)]
    change _ = _
    have hg : ((paperMid p (i n))^(2/D))^(D/2)=J n := energy_normalization hd0 (hJ n)
    rw [hg]
    dsimp only [spectralEnergy,J,p]
    ring
  have hU : Tendsto (fun n => connectedRemainder D Nhi area (spectralEnergy D (J n))) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂volume.restrict (Ioi 0))) := by
    have hh := (hR.add hPassU).add hMix
    simp only [add_zero] at hh
    apply hh.congr
    intro n
    have he : 0≤spectralEnergy D (J n) := Real.rpow_nonneg (hJ n).le _
    unfold connectedRemainder paperRemainder
    rw [hiSum _ he,room_direct_sum_identity hd hD p W M ground _ he,areaSum,energy_normalization hd0 (hJ n)]
    have hg : ((paperMid p (i n))^(2/D))^(D/2)=J n := energy_normalization hd0 (hJ n)
    rw [hg]
    dsimp only [spectralEnergy,J,p]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun n=>?_) (fun n=>?_)
  · unfold connectedRemainder
    rw [energy_normalization hd0 (hJ n)]
    have hh : (Nlo (spectralEnergy D (J n)):ℝ)≤N (spectralEnergy D (J n)) := by
      exact_mod_cast (hBracket (spectralEnergy D (J n))).1
    exact div_le_div_of_nonneg_right (sub_le_sub_right hh _) (hJ n).le
  · unfold connectedRemainder
    rw [energy_normalization hd0 (hJ n)]
    have hh : (N (spectralEnergy D (J n)):ℝ)≤Nhi (spectralEnergy D (J n)) := by
      exact_mod_cast (hBracket (spectralEnergy D (J n))).2
    exact div_le_div_of_nonneg_right (sub_le_sub_right hh _) (hJ n).le

#print axioms connected_spectral_limit
end EndoConnected
