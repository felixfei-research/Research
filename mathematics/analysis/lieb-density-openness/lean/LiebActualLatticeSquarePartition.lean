import LiebActualNormWeakGraph

/-! The literal lattice square partition in Lemma 3: a normalized
product of a compact plateau bump, with finite local support and an
explicit overlap bound independent of position. The actual smooth bump
and differentiability are supplied by the next module. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

def latticeRaw {d : ℕ} (b : ℝ→ℝ) (z : Fin d→ℤ) (x : Fin d→ℝ) : ℝ :=
  ∏ i, b (x i-(z i:ℝ))

def latticeLocalBox {d : ℕ} (x : Fin d→ℝ) : Finset (Fin d→ℤ) :=
  Finset.univ.image (fun j : Fin d→Fin 7=>fun i=>⌊x i⌋+((j i).val:ℤ)-3)

theorem actual_lattice_box_card {d : ℕ} (x : Fin d→ℝ) :
    (latticeLocalBox x).card≤7^d := by
  unfold latticeLocalBox
  simpa [Fintype.card_fun] using (Finset.card_image_le (s:=(Finset.univ : Finset (Fin d→Fin 7)))
    (f:=fun j i=>⌊x i⌋+((j i).val:ℤ)-3))

theorem actual_lattice_coordinate_box {d : ℕ} (x y : Fin d→ℝ) (z : Fin d→ℤ)
    (hNear : ∀ i,|y i-x i|≤1)
    (hActive : ∀ i,|y i-(z i:ℝ)|<2) :
    z∈latticeLocalBox x := by
  unfold latticeLocalBox
  apply Finset.mem_image.mpr
  have hL (i : Fin d) : 0≤z i-⌊x i⌋+3 := by
    have h1 := (abs_le.mp (hNear i)).1
    have h2 := (abs_lt.mp (hActive i)).2
    have h3 := Int.floor_le (x i)
    have h4 : (0:ℝ)≤(z i:ℝ)-(⌊x i⌋:ℝ)+3 := by linarith only [h1,h2,h3]
    exact_mod_cast h4
  have hU (i : Fin d) : z i-⌊x i⌋+3<7 := by
    have h1 := (abs_le.mp (hNear i)).2
    have h2 := (abs_lt.mp (hActive i)).1
    have h3 := Int.lt_floor_add_one (x i)
    have h4 : (z i:ℝ)-(⌊x i⌋:ℝ)+3<7 := by linarith only [h1,h2,h3]
    exact_mod_cast h4
  let j (i : Fin d) : Fin 7 := ⟨(z i-⌊x i⌋+3).toNat,(Int.toNat_lt (hL i)).mpr (hU i)⟩
  refine ⟨j,Finset.mem_univ _,?_⟩
  funext i
  dsimp [j]
  rw [Int.toNat_of_nonneg (hL i)]
  omega

theorem actual_lattice_raw_zero_outside_box {d : ℕ}
    (b : ℝ→ℝ) (hZero : ∀ t,2≤|t|→b t=0)
    (x y : Fin d→ℝ) (z : Fin d→ℤ) (hNear : ∀ i,|y i-x i|≤1)
    (hz : z∉latticeLocalBox x) :
    latticeRaw b z y=0 := by
  by_contra h
  have hAct (i : Fin d) : |y i-(z i:ℝ)|<2 := by
    by_contra hi
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) (hZero _ (le_of_not_gt hi)))
  exact hz (actual_lattice_coordinate_box x y z hNear hAct)

theorem actual_lattice_raw_floor_one {d : ℕ}
    (b : ℝ→ℝ) (hOne : ∀ t,|t|≤1→b t=1) (x : Fin d→ℝ) :
    latticeRaw b (fun i=>⌊x i⌋) x=1 := by
  unfold latticeRaw
  apply Finset.prod_eq_one
  intro i _
  apply hOne
  exact abs_le.mpr ⟨by linarith only [Int.floor_le (x i)],by linarith only [Int.lt_floor_add_one (x i)]⟩

theorem actual_lattice_raw_bounds {d : ℕ}
    (b : ℝ→ℝ) (hB : ∀ t,0≤b t ∧ b t≤1) (x : Fin d→ℝ) (z : Fin d→ℤ) :
    0≤latticeRaw b z x ∧ latticeRaw b z x≤1 :=
  ⟨Finset.prod_nonneg (fun i _=>(hB _).1),Finset.prod_le_one (fun i _=>(hB _).1) (fun i _=>(hB _).2)⟩

def latticeSquareDenominator {d : ℕ} (b : ℝ→ℝ) (x : Fin d→ℝ) : ℝ :=
  ∑' z : Fin d→ℤ,(latticeRaw b z x)^2

def latticeEta {d : ℕ} (b : ℝ→ℝ) (z : Fin d→ℤ) (x : Fin d→ℝ) : ℝ :=
  latticeRaw b z x/Real.sqrt (latticeSquareDenominator b x)

theorem actual_lattice_local_denominator {d : ℕ} (b : ℝ→ℝ) (hZero : ∀ t,2≤|t|→b t=0)
    (x y : Fin d→ℝ) (hNear : ∀ i,|y i-x i|≤1) :
    latticeSquareDenominator b y=∑ z∈latticeLocalBox x,(latticeRaw b z y)^2 := by
  unfold latticeSquareDenominator
  exact tsum_eq_sum (fun z hz=>by rw [actual_lattice_raw_zero_outside_box b hZero x y z hNear hz,zero_pow (by norm_num : (2:ℕ)≠0)])

theorem actual_lattice_denominator_bounds {d : ℕ}
    (b : ℝ→ℝ) (hB : ∀ t,0≤b t ∧ b t≤1) (hOne : ∀ t,|t|≤1→b t=1)
    (hZero : ∀ t,2≤|t|→b t=0) (x : Fin d→ℝ) :
    1≤latticeSquareDenominator b x ∧ latticeSquareDenominator b x≤7^d := by
  rw [actual_lattice_local_denominator b hZero x x (fun i=>by simp)]
  have hm : (fun i=>⌊x i⌋)∈latticeLocalBox x := by
    apply actual_lattice_coordinate_box x x _ (fun i=>by simp)
    intro i
    have h : |x i-(⌊x i⌋:ℝ)|≤1 := abs_le.mpr ⟨by linarith only [Int.floor_le (x i)],
      by linarith only [Int.lt_floor_add_one (x i)]⟩
    linarith only [h]
  have hl := Finset.single_le_sum (f:=fun z=>(latticeRaw b z x)^2) (fun i _=>sq_nonneg _) hm
  change (latticeRaw b (fun i=>⌊x i⌋) x)^2≤∑ z∈latticeLocalBox x,(latticeRaw b z x)^2 at hl
  rw [actual_lattice_raw_floor_one b hOne x,one_pow] at hl
  refine ⟨hl,?_⟩
  have hu : (∑ z∈latticeLocalBox x,(latticeRaw b z x)^2)≤
      ∑ z∈latticeLocalBox x,(1:ℝ) := by
    apply Finset.sum_le_sum
    intro z hz
    simpa only [one_pow] using (sq_le_sq₀ (actual_lattice_raw_bounds b hB x z).1 zero_le_one).mpr (actual_lattice_raw_bounds b hB x z).2
  exact hu.trans (by simp only [Finset.sum_const,nsmul_eq_mul,mul_one];exact_mod_cast actual_lattice_box_card x)

theorem actual_lattice_square_partition {d : ℕ}
    (b : ℝ→ℝ) (hB : ∀ t,0≤b t ∧ b t≤1) (hOne : ∀ t,|t|≤1→b t=1)
    (hZero : ∀ t,2≤|t|→b t=0) (x : Fin d→ℝ) :
    (∀ z,0≤latticeEta b z x) ∧ Summable (fun z=>(latticeEta b z x)^2) ∧
      (∑' z,(latticeEta b z x)^2)=1 := by
  have hDen := (actual_lattice_denominator_bounds b hB hOne hZero x).1
  have hp : 0<latticeSquareDenominator b x := zero_lt_one.trans_le hDen
  have hs : 0<Real.sqrt (latticeSquareDenominator b x) := Real.sqrt_pos.mpr hp
  have hz (z) (hz : z∉latticeLocalBox x) : (latticeEta b z x)^2=0 := by
    simp [latticeEta,actual_lattice_raw_zero_outside_box b hZero x x z (fun i=>by simp) hz]
  refine ⟨fun z=>div_nonneg (actual_lattice_raw_bounds b hB x z).1 hs.le,summable_of_ne_finset_zero hz,?_⟩
  rw [tsum_eq_sum hz]
  simp_rw [latticeEta,div_pow]
  rw [←Finset.sum_div,Real.sq_sqrt hp.le,←actual_lattice_local_denominator b hZero x x (fun i=>by simp),
    div_self hp.ne']

#print axioms actual_lattice_box_card
#print axioms actual_lattice_coordinate_box
#print axioms actual_lattice_raw_zero_outside_box
#print axioms actual_lattice_raw_floor_one
#print axioms actual_lattice_raw_bounds
#print axioms actual_lattice_local_denominator
#print axioms actual_lattice_denominator_bounds
#print axioms actual_lattice_square_partition
end
end LiebFiniteSpinSewing
