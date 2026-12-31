import EndoRealLpFiniteTruncation
import Mathlib.Analysis.InnerProductSpace.Dual
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1500000

variable {J : Type*} [DecidableEq J]
local notation "V" => lp (fun _ : J => ℝ) 2

theorem endo_lp_tendsto_inner_of_coords {z : ℕ→V} {v : V} {M : ℝ}
    (hM : ∀ n,‖z n‖≤M) (hv : ‖v‖≤M)
    (H : ∀ j,Tendsto (fun n=>z n j) atTop (𝓝 (v j))) (w : V) :
    Tendsto (fun n=>⟪w,z n⟫_ℝ) atTop (𝓝 ⟪w,v⟫_ℝ) := by
  have hM0 : 0≤M := (norm_nonneg _).trans hv
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε/(4*(M+1))
  have hδ : 0<δ := by dsimp [δ];positivity
  have hsum : HasSum (fun j : J=>lp.single 2 j (w j)) w := lp.hasSum_single ENNReal.ofNat_ne_top w
  have hNear : ∀ᶠ s : Finset J in atTop, dist (∑ j∈s,lp.single 2 j (w j)) w < δ :=
    (Metric.tendsto_nhds.mp hsum _ hδ)
  obtain ⟨s,hs⟩ := hNear.exists
  let W := endoRealFiniteTruncation s w
  have hW : ‖w-W‖<δ := by
    change dist (∑ j∈s,lp.single (E:=fun _ : J=>ℝ) 2 j (w j)) w<δ at hs
    rw [dist_comm,dist_eq_norm] at hs
    exact hs
  have Hfin : Tendsto (fun n=>⟪W,z n⟫_ℝ) atTop (𝓝 ⟪W,v⟫_ℝ) := by
    simp only [W,endoRealFiniteTruncation,sum_inner,lp.inner_single_left,real_inner_comm]
    apply tendsto_finset_sum
    intro j _
    convert (H j).mul_const (w j) using 1 <;> simp [mul_comm]
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp Hfin (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have A : |⟪w-W,z n⟫_ℝ|≤‖w-W‖*M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
  have C : |⟪w-W,v⟫_ℝ|≤‖w-W‖*M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hSmall : ‖w-W‖*M < ε/4 := by
    have h1 : ‖w-W‖*M ≤ δ*M := mul_le_mul_of_nonneg_right hW.le hM0
    have h2 : δ*M<ε/4 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith
    exact h1.trans_lt h2
  have B := hN n hn
  rw [Real.dist_eq] at B ⊢
  have E : ⟪w,z n⟫_ℝ-⟪w,v⟫_ℝ =
      ⟪w-W,z n⟫_ℝ + (⟪W,z n⟫_ℝ-⟪W,v⟫_ℝ) - ⟪w-W,v⟫_ℝ := by
    simp only [inner_sub_left]; ring
  rw [E]
  calc
    |⟪w-W,z n⟫_ℝ+(⟪W,z n⟫_ℝ-⟪W,v⟫_ℝ)-⟪w-W,v⟫_ℝ|
      ≤ |⟪w-W,z n⟫_ℝ+(⟪W,z n⟫_ℝ-⟪W,v⟫_ℝ)|+|⟪w-W,v⟫_ℝ| := abs_sub _ _
    _ ≤ |⟪w-W,z n⟫_ℝ|+|⟪W,z n⟫_ℝ-⟪W,v⟫_ℝ|+|⟪w-W,v⟫_ℝ| :=
      add_le_add_right (abs_add_le _ _) _
    _ < ε := by linarith

theorem endo_lp_weak_subseq [Countable J] (z : ℕ→V) (M : ℝ) (hM : ∀ n,‖z n‖≤M) :
    ∃ v : V,∃ φ : ℕ→ℕ,StrictMono φ ∧ ‖v‖≤M ∧
      ∀ w : V,Tendsto (fun n=>⟪w,z (φ n)⟫_ℝ) atTop (𝓝 ⟪w,v⟫_ℝ) := by
  let C : Set (J→ℝ) := univ.pi (fun _=>Metric.closedBall 0 M)
  have hc : IsCompact C := isCompact_univ_pi (fun _=>isCompact_closedBall _ _)
  let Z : ℕ→J→ℝ := fun n=>z n
  have hz (n : ℕ) : Z n∈C := by
    intro j _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (lp.norm_apply_le_norm (by norm_num) (z n) j).trans (hM n)
  obtain ⟨f,_,φ,hφ,hf⟩ := hc.tendsto_subseq (x:=Z) hz
  have hB : Bornology.IsBounded (range (z ∘ φ)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M,fun v hv=>?_⟩
    obtain ⟨n,hn⟩ := hv
    rw [←hn]
    exact hM (φ n)
  let v : V := ⟨f,lp.memℓp_of_tendsto hB hf⟩
  have hv : ‖v‖≤M := lp.norm_le_of_tendsto (Eventually.of_forall (fun n=>hM (φ n))) hf
  refine ⟨v,φ,hφ,hv,fun w=>?_⟩
  exact endo_lp_tendsto_inner_of_coords (fun n=>hM (φ n)) hv
    (fun j=> (continuous_apply j).continuousAt.tendsto.comp hf) w

#print axioms endo_lp_tendsto_inner_of_coords
#print axioms endo_lp_weak_subseq
end EndoConnected
