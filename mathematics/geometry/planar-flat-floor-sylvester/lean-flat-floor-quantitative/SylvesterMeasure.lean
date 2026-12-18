import SylvesterBoxes
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Sylvester
set_option maxRecDepth 1600
set_option maxHeartbeats 350000
open SylvesterGrid (Tile good pair)

abbrev Tup := Tile × Tile × Tile
def tuple (u : Tup) : Fin 3 → Tile := ![u.1,u.2.1,u.2.2]
def goodSet : Finset Tup := Finset.univ.filter fun u =>
  u.1.val < 121 ∧ good u.1 u.2.1 u.2.2 = true

noncomputable def key (i : Tile) : ℝ := -(lowX i / lowY i)

theorem pair_key {i j : Tile} (h : pair i j = true) : key i < key j := by
  let a : Pt := (lowX i,lowY i)
  let b : Pt := (lowX j,lowY j)
  have ha : a∈ C i := ⟨⟨le_rfl,by unfold a highX; linarith⟩,⟨le_rfl,by unfold a highY; linarith⟩⟩
  have hb : b∈ C j := ⟨⟨le_rfl,by unfold b highX; linarith⟩,⟨le_rfl,by unfold b highY; linarith⟩⟩
  have ht := (pair_real h ha hb).1
  have hp (k : Tile) : 0<lowY k := by
    unfold lowY
    have he := epos
    positivity
  simp only [orient,sub_zero,a,b] at ht
  unfold key
  rw [neg_lt_neg_iff]
  exact (div_lt_div_iff₀ (hp j) (hp i)).mpr (by linarith)

theorem key_strict {u : Tup} (hu : u ∈ goodSet) : StrictMono (key ∘ tuple u) := by
  have h := (Finset.mem_filter.mp hu).2.2
  simp only [good,Bool.and_eq_true] at h
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  · exact pair_key h.1.1.1
  · exact pair_key h.1.1.2
  · exact pair_key h.1.2

abbrev Index := {u : Tup // u ∈ goodSet} × Equiv.Perm (Fin 3)

def label (j : Index) (i : Fin 3) : Tile := tuple j.1.val (j.2 i)

theorem label_inj : Function.Injective label := by
  intro j k h
  let σ := j.2.symm.trans k.2
  have he (i : Fin 3) : tuple j.1.val i = tuple k.1.val (σ i) := by
    have hh := congrFun h (j.2.symm i)
    simpa [σ,label] using hh
  have hσ : StrictMono σ := by
    intro a b hab
    apply (key_strict k.1.property).lt_iff_lt.mp
    change key (tuple k.1.val (σ a)) < key (tuple k.1.val (σ b))
    rw [← he,← he]
    exact key_strict j.1.property hab
  have hi (i : Fin 3) : σ i = i := by
    apply le_antisymm _ (hσ.id_le i)
    have hh : StrictMono σ.symm := by
      intro a b hab
      apply hσ.lt_iff_lt.mp
      simpa using hab
    simpa using hh.id_le (σ i)
  have ht : tuple j.1.val = tuple k.1.val := by
    funext i
    simpa only [hi] using he i
  have hjk : j.1 = k.1 := by
    apply Subtype.ext
    exact Prod.ext (congrFun ht 0) (Prod.ext (congrFun ht 1) (congrFun ht 2))
  apply Prod.ext hjk
  ext i
  have hh := hi (j.2 i)
  simpa [σ] using congrArg Fin.val hh.symm

noncomputable def scaled (i : Tile) : Set Pt := Ti ⁻¹' C i
theorem Ti_cont : Continuous Ti := by unfold Ti; fun_prop
theorem scaled_measurable (i : Tile) : MeasurableSet (scaled i) :=
  (measurableSet_Ico.prod measurableSet_Ico : MeasurableSet (C i)).preimage Ti_cont.measurable

theorem scaled_subset (i : Tile) : scaled i ⊆ K := by
  rw [k_eq_preimage]
  exact preimage_mono (cell_in_P i)

theorem raw_mass (i : Tile) : planar (C i) = ENNReal.ofReal (99/12100) := by
  simp only [planar,C,Measure.prod_prod,Real.volume_Ico]
  rw [show highX i-lowX i=1/11 by unfold highX; ring,
    show highY i-lowY i=99/1100 by unfold highY; ring, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem scale_mass (i : Tile) :
    ENNReal.ofReal (99/12100) ≤ (planar.restrict K) (scaled i) := by
  rw [Measure.restrict_apply (scaled_measurable i), inter_eq_left.mpr (scaled_subset i)]
  have he : T ⁻¹' scaled i = C i := by
    ext z
    simp only [scaled, mem_preimage, inverse_left]
  have hm := congrArg (fun μ : Measure Pt => μ (scaled i)) map_T
  dsimp only at hm
  rw [Measure.map_apply Tcont.measurable (scaled_measurable i),he,
    Measure.smul_apply,smul_eq_mul,raw_mass] at hm
  rw [hm]
  calc
    _ ≤ 1 * planar (scaled i) := mul_le_mul_right' (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal mass_le) _
    _ = _ := one_mul _

instance : SigmaFinite planar := by unfold planar; infer_instance

noncomputable def probability : Measure (Fin 3 → Pt) :=
  Measure.pi (fun _ => planar.restrict K)

theorem law_total : probability Set.univ = 1 := by
  rw [probability, Measure.pi_univ]
  have h : (planar.restrict K) Set.univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, K_unit]
  simp [h]

noncomputable def box (j : Index) : Set (Fin 3 → Pt) :=
  Set.pi univ (fun i => scaled (label j i))

theorem box_measurable (j : Index) : MeasurableSet (box j) :=
  MeasurableSet.pi countable_univ (fun _ _ => scaled_measurable _)

theorem boxes_disjoint : Pairwise (fun a b : Index => Disjoint (box a) (box b)) := by
  intro a b hab
  rw [disjoint_left]
  intro z hza hzb
  apply hab
  apply label_inj
  funext i
  by_contra h
  exact (disjoint_left.mp (cell_disjoint h)) (hza i (mem_univ i)) (hzb i (mem_univ i))

theorem box_weight (j : Index) :
    ENNReal.ofReal ((99/12100)^3) ≤ probability (box j) := by
  rw [probability, box, Measure.pi_pi]
  have h : (∏ _ : Fin 3, ENNReal.ofReal (99/12100))
      ≤ ∏ i : Fin 3, (planar.restrict K) (scaled (label j i)) :=
    Finset.prod_le_prod' fun i _ => scale_mass (label j i)
  simpa [← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤99/12100)] using h

theorem event_perm (z : Fin 3 → Pt) (p : Equiv.Perm (Fin 3)) :
    event (z ∘ p) → event z := by
  intro h i
  have hr : Set.range (z ∘ p) = Set.range z := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p.symm i,by simp⟩
  have hh := h (p.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, hr] at hh; exact hh

theorem box_subset_event (j : Index) : box j ⊆ {z | event z} := by
  intro z hz
  apply event_perm z j.2.symm
  let z' := z ∘ j.2.symm
  have hC (i : Fin 3) : Ti (z' i) ∈ C (tuple j.1.val i) := by
    have hh := hz (j.2.symm i) (mem_univ _)
    simpa [scaled,label,z'] using hh
  have hg := (Finset.mem_filter.mp j.1.property).2.2
  exact good_geom hg (hC 0) (hC 1) (hC 2) z'
    (inverse_right (z' 0)).symm (inverse_right (z' 1)).symm (inverse_right (z' 2)).symm

theorem probability_result (hcount : 63478 ≤ goodSet.card) :
    ENNReal.ofReal (1644157209101/7881787089701) < probability {z | event z} := by
  classical
  have he : probability (⋃ j : Index, box j) ≤ probability {z | event z} :=
    measure_mono (iUnion_subset box_subset_event)
  rw [measure_iUnion boxes_disjoint box_measurable, tsum_fintype] at he
  have hm := (Finset.sum_le_sum fun (j : Index) (_ : j∈Finset.univ) => box_weight j).trans he
  have hcard : 380868 ≤ Fintype.card Index := by
    simp only [Index,Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin]
    norm_num [Nat.factorial] at *
    omega
  have hnum : ENNReal.ofReal (1644157209101/7881787089701) < (380868:ℝ≥0∞)*ENNReal.ofReal ((99/12100)^3) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  apply hnum.trans_le
  refine (mul_le_mul_right' (by exact_mod_cast hcard : (380868:ℝ≥0∞) ≤ Fintype.card Index) _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hm

end Sylvester
