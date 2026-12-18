import TaggedStationaryActual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
open Set MeasureTheory Filter
open scoped Topology
namespace TaggedStable

noncomputable def rightSample (A x : ℝ) : ℝ := (⌈A*x⌉₊:ℝ)/A

noncomputable def positiveCell (A : ℝ) (n : ℕ) : Set ℝ :=
  Ioc ((n:ℝ)/A) (((n:ℝ)+1)/A)

theorem sample_in_cell {A x : ℝ} {n : ℕ} (hA : 0<A) (hx : x∈positiveCell A n) :
    rightSample A x=((n:ℝ)+1)/A := by
  have hlo : (n:ℝ)< A*x := by linarith [(div_lt_iff₀ hA).mp hx.1]
  have hhi : A*x≤((n+1:ℕ):ℝ) := by push_cast; linarith [(le_div_iff₀ hA).mp hx.2]
  rw [rightSample,le_antisymm (Nat.ceil_le.mpr hhi) (Nat.add_one_le_ceil_iff.mpr hlo), Nat.cast_add,Nat.cast_one]

theorem positive_cells_cover {A : ℝ} (hA : 0<A) :
    (⋃ n,positiveCell A n)=Ioi 0 := by
  ext x
  simp only [mem_iUnion,mem_Ioi]
  constructor
  · rintro ⟨n,hx⟩
    exact (div_nonneg (Nat.cast_nonneg _) hA.le).trans_lt hx.1
  · intro hx
    let m := ⌈A*x⌉₊
    have hpos : 1≤m := Nat.one_le_ceil_iff.mpr (mul_pos hA hx)
    obtain ⟨n,hn⟩ : ∃ n,m=n+1 := ⟨m-1,by omega⟩
    refine ⟨n, ?_, ?_⟩
    · apply (div_lt_iff₀ hA).mpr
      have := Nat.add_one_le_ceil_iff.mp (show n+1≤⌈A*x⌉₊ by exact hn.ge)
      linarith
    · apply (le_div_iff₀ hA).mpr
      have hh := Nat.le_ceil (A*x)
      change A*x≤(m:ℝ) at hh
      rw [hn,Nat.cast_add,Nat.cast_one] at hh
      linarith

theorem positive_cells_disjoint {A : ℝ} (hA : 0<A) :
    Pairwise (Function.onFun Disjoint (positiveCell A)) := by
  intro i j hij
  change Disjoint (positiveCell A i) (positiveCell A j)
  rw [Set.disjoint_left]
  intro x hi hj
  have h := sample_in_cell hA hi
  rw [sample_in_cell hA hj] at h
  have hx27 : ((j:ℝ)+1)=((i:ℝ)+1) := by field_simp [hA.ne'] at h; exact h
  exact hij (Nat.cast_inj.mp (add_right_cancel hx27.symm))

theorem sample_ge {A x : ℝ} (hA : 0<A) : x≤rightSample A x := by
  apply (le_div_iff₀ hA).mpr
  linarith [Nat.le_ceil (A*x)]

theorem sample_le {A x : ℝ} (hA : 0<A) (hx : 0≤x) : rightSample A x≤x+1/A := by
  apply (div_le_iff₀ hA).mpr
  have hc := (Nat.ceil_lt_add_one (mul_nonneg hA.le hx)).le
  have hr : (x+1/A)*A=A*x+1 := by field_simp
  rwa [hr]

theorem tendsto_rightSample {x : ℝ} (hx : 0≤x) :
    Tendsto (fun A => rightSample A x) atTop (𝓝 x) := by
  have hu : Tendsto (fun A : ℝ => x+1/A) atTop (𝓝 x) := by
    simpa [one_div] using tendsto_inv_atTop_zero.const_add x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
    exact sample_ge hA
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
    exact sample_le hA hx

theorem measurable_rightSample (A : ℝ) : Measurable (rightSample A) := by
  unfold rightSample
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))).div_const _

theorem stable_cell_integral_eq_tsum {A : ℝ} (hA : 0<A) {f : ℝ→ℂ}
    (hf : IntegrableOn (fun x => f (rightSample A x)) (Ioi 0)) :
    (∫ x in Ioi (0:ℝ),f (rightSample A x)) =
      ∑' n : ℕ,(1/A:ℝ) • f (((n:ℝ)+1)/A) := by
  have hU := positive_cells_cover hA
  rw [←hU] at hf ⊢
  rw [integral_iUnion (s:=positiveCell A) (fun n => measurableSet_Ioc) (positive_cells_disjoint hA) hf]
  congr with n
  rw [setIntegral_congr_fun (s:=positiveCell A n) measurableSet_Ioc (show EqOn
      (fun x => f (rightSample A x)) (fun _ => f (((n:ℝ)+1)/A)) (positiveCell A n) from
    fun x hx => congrArg f (sample_in_cell hA hx)),
    integral_const, measureReal_restrict_apply_univ, positiveCell,Real.volume_real_Ioc,
    show ((n:ℝ)+1)/A-(n:ℝ)/A=1/A by ring, max_eq_left (by positivity)]
end TaggedStable
