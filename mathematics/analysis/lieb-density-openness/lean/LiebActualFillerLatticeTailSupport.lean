import LiebActualFillerScaledLattice

/-! Uniform spatial tails for the concrete smooth partition, as used
in Lemma 3's localized countable determinant continuity. The finite
head works for every scale bounded away from zero, and a vanishing
nonnegative cell forces its genuine derivative to vanish as well. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal ENat
namespace LiebFiniteSpinSewing
noncomputable section

def latticeIntegerHead (d R : ℕ) : Finset (Fin d→ℤ) :=
  Finset.univ.image (fun k : Fin d→Fin (2*R+1)=>fun i=>(k i).val-(R:ℤ))

theorem actual_lattice_integer_head_membership {d R : ℕ} (z : Fin d→ℤ)
    (hz : ∀ i,-(R:ℤ)≤z i ∧ z i≤(R:ℤ)) : z∈latticeIntegerHead d R := by
  apply Finset.mem_image.mpr
  have hL (i) : 0≤z i+(R:ℤ) := by have := (hz i).1; omega
  have hU (i) : z i+(R:ℤ)<(2*R+1:ℕ) := by
    have := (hz i).2
    omega
  let j (i : Fin d) : Fin (2*R+1) := ⟨(z i+(R:ℤ)).toNat,(Int.toNat_lt (hL i)).mpr (hU i)⟩
  refine ⟨j,Finset.mem_univ _,?_⟩
  funext i
  dsimp [j]
  rw [Int.toNat_of_nonneg (hL i)]
  omega

theorem actual_scaled_lattice_partition {d : ℕ} (h : ℝ) (x : Position d) :
    (∀ z,0≤scaledLatticeEta h z x) ∧
      Summable (fun z=>(scaledLatticeEta h z x)^2) ∧ (∑' z,(scaledLatticeEta h z x)^2)=1 := by
  exact ⟨(actual_smooth_lattice_partition (scaledLatticeCoordinates h x)).2.1,
    (actual_smooth_lattice_partition (scaledLatticeCoordinates h x)).2.2.1,
    (actual_smooth_lattice_partition (scaledLatticeCoordinates h x)).2.2.2.1⟩

theorem actual_scaled_lattice_zero_deriv {d : ℕ} (h : ℝ) (z : Fin d→ℤ) (x : Position d)
    (hz : scaledLatticeEta h z x=0) :
    fderiv ℝ (scaledLatticeEta h z) x=0 := by
  have hmin : IsLocalMin (scaledLatticeEta h z) x := by
    apply IsMinOn.isLocalMin (s:=Set.univ) _ (by simp)
    intro y _
    rw [hz]
    exact (actual_scaled_lattice_partition h y).1 z
  exact hmin.fderiv_eq_zero

def actualLatticeTailHead (d : ℕ) (a : ℝ) (k : ℕ) : Finset (Fin d→ℤ) :=
  latticeIntegerHead d (⌈(k:ℝ)/a+2⌉₊)

def actualLatticeTailRegion {d : ℕ} (k : ℕ) : Set (Position d) :=
  {x | (k:ℝ)<‖x‖}

theorem actual_lattice_spatial_tail_support {d : ℕ}
    (a h : ℝ) (ha : 0<a) (hh : a≤h) (k : ℕ) (z : Fin d→ℤ)
    (hz : z∉actualLatticeTailHead d a k) (x : Position d)
    (hx : x∉actualLatticeTailRegion k) :
    scaledLatticeEta h z x=0 ∧ fderiv ℝ (scaledLatticeEta h z) x=0 := by
  have hpos : 0<h := ha.trans_le hh
  have hR : ‖x‖≤(k:ℝ) := le_of_not_gt hx
  have hz0 : scaledLatticeEta h z x=0 := by
    by_contra hAct
    apply hz
    apply actual_lattice_integer_head_membership
    intro i
    have hC (i : Fin d) : |scaledLatticeCoordinates h x i-(z i:ℝ)|<2 := by
      by_contra hi
      exact hAct (actual_lattice_eta_zero_outside_cell z (scaledLatticeCoordinates h x) i (le_of_not_gt hi)).1
    have hxI : |x i|≤(k:ℝ) := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hR
    have hI : |scaledLatticeCoordinates h x i|≤(k:ℝ)/a := by
      rw [actual_scaled_lattice_coordinates,abs_mul,abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      calc
        _ ≤ h⁻¹*(k:ℝ) := mul_le_mul_of_nonneg_left hxI (inv_nonneg.mpr hpos.le)
        _ ≤ a⁻¹*(k:ℝ) := mul_le_mul_of_nonneg_right (inv_le_inv₀ hpos ha |>.2 hh) (Nat.cast_nonneg k)
        _ = _ := by rw [mul_comm,div_eq_mul_inv]
    have hZ : |(z i:ℝ)|≤(k:ℝ)/a+2 := by
      have he : (z i:ℝ)=scaledLatticeCoordinates h x i-(scaledLatticeCoordinates h x i-(z i:ℝ)) := by ring
      rw [he]
      have h := norm_sub_le (scaledLatticeCoordinates h x i) (scaledLatticeCoordinates h x i-(z i:ℝ))
      simp only [Real.norm_eq_abs] at h
      linarith only [h,hI,(hC i).le]
    have hCeil := Nat.le_ceil ((k:ℝ)/a+2)
    have hh' := abs_le.mp (hZ.trans hCeil)
    exact ⟨by exact_mod_cast hh'.1,by exact_mod_cast hh'.2⟩
  exact ⟨hz0,actual_scaled_lattice_zero_deriv h z x hz0⟩

theorem actual_lattice_tail_region_measurable {d : ℕ} (k : ℕ) :
    MeasurableSet (actualLatticeTailRegion (d:=d) k) :=
  measurableSet_lt measurable_const continuous_norm.measurable

theorem actual_lattice_tail_region_escape {d : ℕ} :
    ∀ x : Position d,∀ᶠ k : ℕ in atTop,x∉actualLatticeTailRegion k := by
  intro x
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  apply Filter.eventually_atTop.mpr
  refine ⟨k,fun l hl=>?_⟩
  have h : ‖x‖≤(l:ℝ) := hk.le.trans (by exact_mod_cast hl)
  exact fun h' => h.not_gt h'

theorem actual_lattice_partition_finite_mass {d : ℕ} (h : ℝ) (x : Position d)
    (A : Finset (Fin d→ℤ)) :
    (∑ z∈A,(scaledLatticeEta h z x)^2)≤1 := by
  have hp := actual_scaled_lattice_partition h x
  rw [←hp.2.2]
  exact hp.2.1.sum_le_tsum A (fun _ _=>sq_nonneg _)

#print axioms actual_lattice_integer_head_membership
#print axioms actual_scaled_lattice_partition
#print axioms actual_scaled_lattice_zero_deriv
#print axioms actual_lattice_spatial_tail_support
#print axioms actual_lattice_tail_region_measurable
#print axioms actual_lattice_tail_region_escape
#print axioms actual_lattice_partition_finite_mass
end
end LiebFiniteSpinSewing
