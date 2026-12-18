import EndoPrintedCount
import EndoPrintedEpoch
import EndoPure
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray
local notation "vpos" => volume.restrict (Ioi (0:ℝ))

def paperRemainder (D : ℝ) (p : ℕ) (energy : ℝ) : ℝ :=
  (paperCount D p (paperSignal p) energy - paperArea D p*energy/(4*Real.pi))/energy^(D/2)

theorem paperStepRepresentation {D J : ℝ} (p : ℕ) (hd : 1 < D) (hD : D < 2) (hJ : 0 < J) :
    (∫ t, pair (paperSignal p (cellIndex J t)) (paperEnergyAt D p J t) ∂vpos) =
       paperRemainder D p (J^(2/D)) := by
  classical
  let energy := J^(2/D)
  let f := fun t => pair (paperSignal p (cellIndex J t)) (paperEnergyAt D p J t)
  let A := fun n => pair (paperSignal p n) (energy*paperScale D p n^2)
  have hd' : 0 < D := by linarith
  have hEq (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : f t = cellStep J A t := by
    unfold f cellStep A
    rw [paperEnergy_is_scaled p hJ t]
  have hcell : Measurable (cellIndex J) :=
    (measurable_of_countable (fun n : ℕ => n-1)).comp (Nat.measurable_ceil.comp
      (show Measurable (fun t : ℝ => J*t) from measurable_const.mul measurable_id))
  have hInt : Integrable f vpos := by
    refine Integrable.mono' (f:=f) (g:=stepDom D 1) (stepDom_integrable hd hD) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have hm := (measurable_of_countable (paperSignal p)).comp hcell
      have he := paperEnergy_meas D p J
      have hm' : ∀ t, (paperSignal p ∘ cellIndex J) t = paperSignal p (cellIndex J t) := fun _ => rfl
      letI : DecidablePred (fun t : ℝ => (paperSignal p ∘ cellIndex J) t ∈ ({true}:Set Bool)) := Classical.decPred _
      have hr : Measurable (fun t => if (paperSignal p ∘ cellIndex J) t ∈ ({true}:Set Bool)
          then pair true (paperEnergyAt D p J t) else pair false (paperEnergyAt D p J t)) :=
        ((pair_meas true).comp he).ite (hm (measurableSet_singleton true)) ((pair_meas false).comp he)
      have hh : f = fun t => if (paperSignal p ∘ cellIndex J) t ∈ ({true}:Set Bool)
          then pair true (paperEnergyAt D p J t) else pair false (paperEnergyAt D p J t) := by
        funext t
        by_cases h : paperSignal p (cellIndex J t) = true <;> simp [f,pair,hm',h]
      exact hh.symm ▸ hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hb := paperEnergy_le (p:=p) hd' hJ ht
      exact stepDom_bounds ht zero_le_one hb.1 (by simpa using hb.2) _
  have hInt' : IntegrableOn (cellStep J A) (Ioi 0) :=
    hInt.congr ((ae_restrict_mem measurableSet_Ioi).mono hEq)
  have hePow : energy^(D/2) = J := by
    dsimp [energy]
    rw [← Real.rpow_mul hJ.le,show (2/D)*(D/2)=1 by field_simp,Real.rpow_one]
  change (∫ t, f t ∂vpos) = paperRemainder D p energy
  rw [setIntegral_congr_fun (s:=Ioi (0:ℝ)) measurableSet_Ioi hEq, integral_step hJ A hInt', paperRemainder,hePow]
  congr 1
  exact sum_paperRemainder (energy:=energy) hd hD p (paperSignal p)

theorem pair_profile_integrable {D : ℝ} (hd : 1 < D) (hD : D < 2) (m : Bool) :
    Integrable (fun t : ℝ => pair m (t^(-2/D))) vpos := by
  refine Integrable.mono' (stepDom_integrable (K:=1) hd hD)
    ((pair_meas m).comp (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact stepDom_bounds ht zero_le_one (Real.rpow_nonneg ht.le _) (by rw [one_mul]) _

def evenIndex (k : ℕ) := 2*k
def oddIndex (k : ℕ) := 2*k+1

theorem evenIndex_inf : Tendsto evenIndex atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_id
  intro k
  change k ≤ 2*k
  omega
theorem oddIndex_inf : Tendsto oddIndex atTop atTop := by
  refine tendsto_atTop_mono ?_ evenIndex_inf
  intro k; exact Nat.le_succ _

theorem paper_spray_limit {D : ℝ} (p : ℕ) (hd : 1 < D) (hD : D < 2)
    (i : ℕ → ℕ) (hi : Tendsto i atTop atTop) (m : Bool)
    (hm : ∀ n, decide ((i n+1)%2=1) = m) :
    Tendsto (fun n => paperRemainder D p ((paperMid p (i n))^(2/D))) atTop
      (𝓝 (∫ t, pair m (t^(-2/D)) ∂vpos)) := by
  have hd' : 0 < D := by linarith
  have hSignal (t : ℝ) (ht : 0 < t) :
      ∀ᶠ n in atTop, paperSignal p (cellIndex (paperMid p (i n)) t) = m := by
    filter_upwards [hi.eventually (paper_epoch_event p ht)] with n hn
    simp only [paperSignal,hn,hm]
  have H := pair_spray_DCT (D:=D) (K:=1) hd hD zero_le_one
    (fun n => paperEnergyAt D p (paperMid p (i n)))
    (fun n t => paperSignal p (cellIndex (paperMid p (i n)) t)) m
    (fun n => paperEnergy_meas _ _ _)
    (fun n => (measurable_of_countable (paperSignal p)).comp ((measurable_of_countable (fun n : ℕ => n-1)).comp
      (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))))
    (fun n t ht => by simpa using paperEnergy_le (p:=p) hd' (paperMid_pos p (i n)) ht)
    (fun t ht => (paperEnergy_limit (D:=D) p ht).comp ((paperMid_inf p).comp hi)) hSignal
  exact H.congr (fun n => paperStepRepresentation p hd hD (paperMid_pos p (i n)))

/-- The genuine disconnected room spray with the matched rectangle pairs has two distinct
finite subsequential limits of its spectral Weyl remainder, at every dimension D in (1,2). -/
theorem printed_room_spray_spectral_oscillation {D : ℝ} (q : ℕ) (hd : 1 < D) (hD : D < 2) :
    let p := 2*q
    ∃ (energyA energyB : ℕ → ℝ) (LA LB : ℝ), LB < LA ∧
      Tendsto energyA atTop atTop ∧ Tendsto energyB atTop atTop ∧
      Tendsto (paperRemainder D p ∘ energyA) atTop (𝓝 LA) ∧
      Tendsto (paperRemainder D p ∘ energyB) atTop (𝓝 LB) := by
  let p := 2*q
  change ∃ (energyA energyB : ℕ → ℝ) (LA LB : ℝ), LB < LA ∧
      Tendsto energyA atTop atTop ∧ Tendsto energyB atTop atTop ∧
      Tendsto (paperRemainder D p ∘ energyA) atTop (𝓝 LA) ∧
      Tendsto (paperRemainder D p ∘ energyB) atTop (𝓝 LB)
  let LA := ∫ t, pair true (t^(-2/D)) ∂vpos
  let LB := ∫ t, pair false (t^(-2/D)) ∂vpos
  have hd' : 0 < D := by linarith
  have hp : 0 < 2/D := div_pos (by norm_num) hd'
  have hs : LB < LA := by
    apply sub_pos.mp
    change 0 < (∫ t, pair true (t^(-2/D)) ∂vpos) - (∫ t, pair false (t^(-2/D)) ∂vpos)
    rw [← integral_sub (pair_profile_integrable hd hD true) (pair_profile_integrable hd hD false)]
    exact strict_pure_profiles hd
  refine ⟨fun n => (paperMid p (evenIndex n))^(2/D),
    fun n => (paperMid p (oddIndex n))^(2/D), LA,LB,hs,
    (tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp evenIndex_inf),
    (tendsto_rpow_atTop hp).comp ((paperMid_inf p).comp oddIndex_inf),?_,?_⟩
  · apply paper_spray_limit p hd hD evenIndex evenIndex_inf true
    intro n
    have H : (evenIndex n+1)%2=1 := by unfold evenIndex; omega
    simp [H]
  · apply paper_spray_limit p hd hD oddIndex oddIndex_inf false
    intro n
    have H : (oddIndex n+1)%2≠1 := by unfold oddIndex; omega
    simp [H]
#print axioms printed_room_spray_spectral_oscillation

/-- Printed energy sampling convention: J is the geometric mean and the
spectral energy is the 1/D-power of the product of consecutive epoch edges. -/
theorem paper_sample_energy_exact (D : ℝ) (p k : ℕ) :
    paperMid p k ^ (2/D) = ((paperEdge p k:ℝ)*paperEdge p (k+1))^(1/D) := by
  rw [paperMid,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem paper_scale_on_block {D : ℝ} {p j n : ℕ} (hn : 0 < n)
    (hp : blockEdge p (n-1) < j+1) (hc : j+1 ≤ blockEdge p n) :
    paperScale D p j = (blockEdge p n:ℝ)^(-1/D) := by
  let ex := blockExists p j
  have h : blockIndex p j=n := by
    change Nat.find ex=n
    refine le_antisymm (Nat.find_min' ex hc) ?_
    by_contra! h
    have hh : Nat.find ex ≤ n-1 := by omega
    exact (not_le_of_gt hp) ((Nat.find_spec ex).trans (blockEdge_mono p hh))
  rw [paperScale,blockTop,h]

#print axioms paper_sample_energy_exact
#print axioms paper_scale_on_block
