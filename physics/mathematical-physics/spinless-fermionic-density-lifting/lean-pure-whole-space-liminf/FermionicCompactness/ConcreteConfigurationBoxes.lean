import FermionicCompactness.ConfigurationCartesianChart
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Literal half-open equal-volume cells and the full physical displacement box

The cells are indexed by one genuine mesh index per physical particle axis.
A positive mesh with m cells and a chosen origin exactly exhausts the
corresponding large half-open cube. Volume and displacement control are
proved for the actual physical product measure, not assumed. The
displacement box has volume ratio 2^D, independent of the outer cutoff.
-/

open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace FermionicCompactness
set_option maxHeartbeats 750000

abbrev BoxIndex (d n m : ℕ) := PhysicalAxis d n → Fin m

private def meshInterval {m : ℕ} (o s : ℝ) (j : Fin m) : Set ℝ :=
  Ico (o+((j : ℕ) : ℝ)*s) (o+((j : ℕ) : ℝ)*s+s)

def configurationBox {d n m : ℕ} (o s : ℝ) (k : BoxIndex d n m) :
    Set (PhysicalConfig d n) :=
  cartesianConfiguration d n ⁻¹' univ.pi (fun p => meshInterval o s (k p))

def configurationCube (d n : ℕ) (a b : ℝ) : Set (PhysicalConfig d n) :=
  cartesianConfiguration d n ⁻¹' univ.pi (fun _ => Ico a b)

def oneBodyCube (d : ℕ) (a b : ℝ) : Set (PhysicalPoint d) :=
  (EuclideanSpace.measurableEquiv (Fin (d+1))) ⁻¹' univ.pi (fun _ => Ico a b)

theorem configurationCube_mem {d n : ℕ} {a b : ℝ} (X : PhysicalConfig d n) :
    X ∈ configurationCube d n a b ↔ ∀ j, X j ∈ oneBodyCube d a b := by
  simp only [configurationCube, oneBodyCube, mem_preimage, mem_univ_pi,
    cartesianConfiguration_apply]
  change (∀ p : PhysicalAxis d n, X p.1 p.2 ∈ Ico a b) ↔
    (∀ (j : Fin (n+1)) (i : Fin (d+1)), X j i ∈ Ico a b)
  constructor
  · exact fun h j i => h (j,i)
  · exact fun h p => h p.1 p.2

theorem oneBodyCube_measurableSet (d : ℕ) (a b : ℝ) : MeasurableSet (oneBodyCube d a b) :=
  (EuclideanSpace.measurableEquiv (Fin (d+1))).measurable
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico))

theorem configurationCube_measurableSet (d n : ℕ) (a b : ℝ) :
    MeasurableSet (configurationCube d n a b) :=
  (cartesianConfiguration d n).measurable
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico))

theorem configurationBox_measurableSet {d n m : ℕ} (o s : ℝ) (k : BoxIndex d n m) :
    MeasurableSet (configurationBox o s k) :=
  (cartesianConfiguration d n).measurable
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico))

private theorem meshInterval_disjoint {m : ℕ} (o : ℝ) {s : ℝ} (hs : 0 < s) :
    Pairwise (Disjoint on (meshInterval (m := m) o s)) := by
  have dichotomy : ∀ j k : Fin m, j < k → Disjoint (meshInterval o s j) (meshInterval o s k) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hc : ((j : ℕ) : ℝ)+1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (show j.val < k.val from hjk))
    have hle : o+((j : ℕ) : ℝ)*s+s ≤ o+((k : ℕ) : ℝ)*s := by
      nlinarith [mul_le_mul_of_nonneg_right hc hs.le]
    exact (not_lt_of_ge (hle.trans hy.1)) hx.2
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact dichotomy j k h
  · exact (dichotomy k j h).symm

theorem configurationBox_disjoint (d n m : ℕ) (o : ℝ) {s : ℝ} (hs : 0 < s) :
    Pairwise (Disjoint on (configurationBox (d := d) (n := n) (m := m) o s)) := by
  classical
  intro j k hjk
  have hne : ¬ ∀ p : PhysicalAxis d n, j p = k p := fun h => hjk (funext h)
  obtain ⟨p,hp⟩ := not_forall.mp hne
  apply Set.disjoint_left.mpr
  intro X hXj hXk
  exact Set.disjoint_left.mp (meshInterval_disjoint o hs hp)
    (mem_univ_pi.mp hXj p) (mem_univ_pi.mp hXk p)

-- Use the actual physical chart to count the full Cartesian dimension once.
theorem configurationBox_volume {d n m : ℕ} (o : ℝ) {s : ℝ} (hs : 0 < s)
    (k : BoxIndex d n m) :
    (volume : Measure (PhysicalConfig d n)) (configurationBox o s k) =
      ENNReal.ofReal (s ^ Fintype.card (PhysicalAxis d n)) := by
  unfold configurationBox
  rw [(cartesianConfiguration_preserving d n).measure_preimage_equiv _, volume_pi_pi]
  have hOne (p : PhysicalAxis d n) : (volume : Measure ℝ) (meshInterval o s (k p)) =
      ENNReal.ofReal s := by unfold meshInterval; rw [Real.volume_Ico]; congr 1; ring
  simp only [hOne, Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hs.le]

theorem configurationCube_volume {d n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    (volume : Measure (PhysicalConfig d n)) (configurationCube d n a b) =
      ENNReal.ofReal ((b-a)^Fintype.card (PhysicalAxis d n)) := by
  unfold configurationCube
  rw [(cartesianConfiguration_preserving d n).measure_preimage_equiv _, volume_pi_pi]
  simp only [Real.volume_Ico, Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (sub_nonneg.mpr hab)]

private theorem mem_some_meshInterval {m : ℕ} (o : ℝ) {s x : ℝ} (hs : 0 < s)
    (hx : x ∈ Ico o (o+(m:ℝ)*s)) : ∃ j : Fin m, x ∈ meshInterval o s j := by
  let z := (x-o)/s
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx.1) hs.le
  have hzm : z < (m : ℝ) := (div_lt_iff₀ hs).mpr (by linarith [hx.2])
  let k : Fin m := ⟨⌊z⌋₊,(Nat.floor_lt hz0).mpr hzm⟩
  have hl := Nat.floor_le hz0
  have hr := Nat.lt_floor_add_one z
  have hl' := (le_div_iff₀ hs).mp hl
  have hr' := (div_lt_iff₀ hs).mp hr
  refine ⟨k, ⟨?_, ?_⟩⟩
  · change o+(⌊z⌋₊ : ℝ)*s ≤ x
    linarith
  · change x < o+(⌊z⌋₊ : ℝ)*s+s
    nlinarith only [hr']

theorem configurationCube_covered (d n m : ℕ) (o : ℝ) {s : ℝ} (hs : 0 < s) :
    configurationCube d n o (o+(m:ℝ)*s) ⊆
      ⋃ k : BoxIndex d n m, configurationBox o s k := by
  intro X hX
  have hex (p : PhysicalAxis d n) : ∃ j : Fin m, X p.1 p.2 ∈ meshInterval o s j :=
    mem_some_meshInterval o hs (mem_univ_pi.mp hX p)
  choose k hk using hex
  exact mem_iUnion.mpr ⟨k, mem_univ_pi.mpr hk⟩

theorem configurationBox_pair_displacement {d n m : ℕ} (o : ℝ) {s : ℝ}
    (k : BoxIndex d n m) {x y : PhysicalConfig d n}
    (hx : x ∈ configurationBox o s k) (hy : y ∈ configurationBox o s k) :
    y-x ∈ configurationCube d n (-s) s := by
  apply mem_univ_pi.mpr
  intro p
  have hx' := mem_univ_pi.mp hx p
  have hy' := mem_univ_pi.mp hy p
  change x p.1 p.2 ∈ Ico _ _ at hx'
  change y p.1 p.2 ∈ Ico _ _ at hy'
  change (y-x) p.1 p.2 ∈ Ico (-s) s
  simp only [Pi.sub_apply, PiLp.sub_apply]
  exact ⟨by linarith [hx'.2, hy'.1], by linarith [hx'.1,hy'.2]⟩

theorem configurationCube_subset {d n : ℕ} {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    configurationCube d n a b ⊆ configurationCube d n a' b' := by
  intro X hX
  exact mem_univ_pi.mpr (fun p => ⟨ha.trans (mem_univ_pi.mp hX p).1,
    lt_of_lt_of_le (mem_univ_pi.mp hX p).2 hb⟩)

end FermionicCompactness
