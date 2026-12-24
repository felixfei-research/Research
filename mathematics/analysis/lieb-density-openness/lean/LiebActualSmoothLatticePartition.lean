import LiebActualLatticeSquarePartition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Concrete C∞ plateau bump and its genuine infinite lattice
normalization. The infinite sum is locally finite, so no global
differentiability-of-tsum assumption is needed. -/
open Set Filter
open scoped Topology BigOperators ENat
namespace LiebFiniteSpinSewing
noncomputable section

def actualLatticeBump (t : ℝ) : ℝ := Real.smoothTransition ((4-t^2)/3)

theorem actual_lattice_bump_properties :
    (∀ t,0≤actualLatticeBump t ∧ actualLatticeBump t≤1) ∧
    (∀ t,|t|≤1→actualLatticeBump t=1) ∧
    (∀ t,2≤|t|→actualLatticeBump t=0) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) actualLatticeBump := by
  refine ⟨fun t=>⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_,?_⟩
  · intro t ht
    have h := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤1)).mpr ht
    rw [sq_abs] at h
    exact Real.smoothTransition.one_of_one_le (by nlinarith only [h])
  · intro t ht
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (abs_nonneg t)).mpr ht
    rw [sq_abs] at h
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith only [h])
  · unfold actualLatticeBump
    exact (Real.smoothTransition.contDiff (n:=(⊤ : ℕ∞))).comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

theorem actual_lattice_raw_smooth {d : ℕ} (b : ℝ→ℝ) (hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b)
    (z : Fin d→ℤ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (latticeRaw b z) := by
  classical
  have h (A : Finset (Fin d)) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Fin d→ℝ=>∏ i∈A,b (x i-(z i:ℝ))) := by
    induction A using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : Fin d→ℝ=>(1:ℝ)))
    | @insert i A hi hA =>
      have hB : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Fin d→ℝ=>b (x i-(z i:ℝ))) :=
        hb.comp ((contDiff_apply ℝ ℝ i).sub (contDiff_const (c:=(z i:ℝ))))
      simpa only [Finset.prod_insert hi] using hB.mul hA
  exact h Finset.univ

theorem actual_lattice_near_eventually {d : ℕ} (x : Fin d→ℝ) :
    ∀ᶠ y in 𝓝 x,∀ i,|y i-x i|≤1 := by
  have h (i : Fin d) : ∀ᶠ y in 𝓝 x,|y i-x i|≤1 := by
    have hT : Tendsto (fun y : Fin d→ℝ=>|y i-x i|) (𝓝 x) (𝓝 0) := by
      have hC : Continuous (fun y : Fin d→ℝ=>|y i-x i|) := ((continuous_apply i).sub continuous_const).abs
      simpa only [sub_self,abs_zero] using hC.tendsto x
    filter_upwards [hT.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with y hy
    exact le_of_lt hy
  have H : ∀ᶠ y in 𝓝 x,∀ i∈(Set.univ : Set (Fin d)),|y i-x i|≤1 :=
    (Filter.eventually_all_finite Set.finite_univ).mpr (fun i _=>h i)
  filter_upwards [H] with y hy i
  exact hy i (Set.mem_univ _)

theorem actual_lattice_denominator_smooth {d : ℕ} (b : ℝ→ℝ) (hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b)
    (hZero : ∀ t,2≤|t|→b t=0) : ContDiff ℝ (↑(⊤ : ℕ∞)) (latticeSquareDenominator b : (Fin d→ℝ)→ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hC : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : Fin d→ℝ=>∑ z∈latticeLocalBox x,(latticeRaw b z y)^2) :=
    ContDiff.sum (fun z _=>(actual_lattice_raw_smooth b hb z).pow 2)
  apply hC.contDiffAt.congr_of_eventuallyEq
  filter_upwards [actual_lattice_near_eventually x] with y hy
  exact actual_lattice_local_denominator b hZero x y hy

theorem actual_lattice_eta_smooth {d : ℕ} (b : ℝ→ℝ)
    (hB : ∀ t,0≤b t ∧ b t≤1) (hOne : ∀ t,|t|≤1→b t=1)
    (hZero : ∀ t,2≤|t|→b t=0) (hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b)
    (z : Fin d→ℤ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (latticeEta b z) := by
  have hDen (x : Fin d→ℝ) : 0<latticeSquareDenominator b x :=
    zero_lt_one.trans_le (actual_lattice_denominator_bounds b hB hOne hZero x).1
  exact (actual_lattice_raw_smooth b hb z).div
    ((actual_lattice_denominator_smooth b hb hZero).sqrt (fun x=>(hDen x).ne'))
    (fun x=>(Real.sqrt_pos.mpr (hDen x)).ne')

theorem actual_lattice_eta_zero_fderiv_outside {d : ℕ}
    (b : ℝ→ℝ) (hZero : ∀ t,2≤|t|→b t=0)
    (x : Fin d→ℝ) (z : Fin d→ℤ) (hz : z∉latticeLocalBox x) :
    latticeEta b z x=0 ∧ fderiv ℝ (latticeEta b z) x=0 := by
  have hEq : latticeEta b z =ᶠ[𝓝 x] (fun _=>0) := by
    filter_upwards [actual_lattice_near_eventually x] with y hy
    simp [latticeEta,actual_lattice_raw_zero_outside_box b hZero x y z hy hz]
  exact ⟨hEq.eq_of_nhds,by rw [hEq.fderiv_eq]; exact fderiv_const_apply _⟩

theorem actual_smooth_lattice_partition {d : ℕ} (x : Fin d→ℝ) :
    (∀ z : Fin d→ℤ,ContDiff ℝ (↑(⊤ : ℕ∞)) (latticeEta actualLatticeBump z)) ∧
    (∀ z,0≤latticeEta actualLatticeBump z x) ∧
    Summable (fun z=>(latticeEta actualLatticeBump z x)^2) ∧
    (∑' z,(latticeEta actualLatticeBump z x)^2)=1 ∧
    (∀ z∉latticeLocalBox x,latticeEta actualLatticeBump z x=0 ∧ fderiv ℝ (latticeEta actualLatticeBump z) x=0) := by
  obtain ⟨hB,hOne,hZero,hSmooth⟩ := actual_lattice_bump_properties
  obtain ⟨hNon,hSum,hOneSum⟩ := actual_lattice_square_partition actualLatticeBump hB hOne hZero x
  exact ⟨actual_lattice_eta_smooth actualLatticeBump hB hOne hZero hSmooth,hNon,hSum,hOneSum,
    fun z hz=>actual_lattice_eta_zero_fderiv_outside actualLatticeBump hZero x z hz⟩

#print axioms actual_lattice_bump_properties
#print axioms actual_lattice_raw_smooth
#print axioms actual_lattice_near_eventually
#print axioms actual_lattice_denominator_smooth
#print axioms actual_lattice_eta_smooth
#print axioms actual_lattice_eta_zero_fderiv_outside
#print axioms actual_smooth_lattice_partition
end
end LiebFiniteSpinSewing
