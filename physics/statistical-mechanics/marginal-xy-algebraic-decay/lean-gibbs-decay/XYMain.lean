import XYMaster
import XYPositive
open Set Filter Finset
open scoped Topology
noncomputable section
namespace MarginalXY

def profileClip (m : ℕ) (g : ℕ → ℝ) (i : ℕ) := if i<m then g i else 0

lemma rotationMajor_clip (A ε : ℝ) (F g : ℕ → ℝ) (m : ℕ) :
    rotationMajor A ε F (profileClip m g) m = rotationMajor A ε F g m := by
  unfold rotationMajor
  have h (i : ℕ) (hi : i ∈ range m) : profileClip m g i = g i := if_pos (mem_range.mp hi)
  have h1 : (∑ i ∈ range m, profileClip m g i) = ∑ i ∈ range m, g i := sum_congr rfl h
  have h2 : (∑ i ∈ range m, (profileClip m g i)^2*profileCost F i) =
      ∑ i ∈ range m, (g i)^2*profileCost F i := sum_congr rfl (fun i hi => by rw [h i hi])
  rw [h1,h2]

theorem envelope_master (B ε : ℝ) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (he1 : ε ≤ 1/2) (he2 : ε ≤ Real.log (3/2)) (m : ℕ)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    envelopeCorr B m ≤ rotationMajor (masterCoeff B) ε (envelopeCorr (Real.cosh 1*B)) g m := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro z (hz|hz)
  · rw [hz]; unfold rotationMajor; exact (Real.exp_pos _).le
  · obtain ⟨n,G,K,x,y,hK,hm,rfl⟩ := hz
    rw [← rotationMajor_clip]
    exact actual_master_single G B hB K hK x y m hm ε he he1 he2 _
      (fun i => by unfold profileClip; split; exact (hg i).1; exact le_rfl)
      (fun i => by unfold profileClip; split; exact (hg i).2; exact zero_le_one)
      (fun i hi => if_neg (not_lt_of_ge hi))

theorem envelope_algebraic_dyadic (B : ℝ) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, envelopeCorr B m ≤ Real.exp (-c*(m:ℝ)) := by
  let b (k : ℕ) := B * (Real.cosh 1)^k
  let η := min (1/2:ℝ) (Real.log (3/2))
  have hb (k : ℕ) : 0 ≤ b k := by unfold b; positivity
  have hstep (k : ℕ) : b (k+1) = Real.cosh 1*b k := by unfold b; rw [pow_succ]; ring
  have hη : 0 < η := lt_min (by norm_num) (Real.log_pos (by norm_num))
  have ha (k : ℕ) : 0 ≤ masterCoeff (b k) := by unfold masterCoeff; have := hb k; positivity
  have hh := all_three_profiles (fun k => envelopeCorr (b k)) (fun k => masterCoeff (b k)) η hη
    ((min_le_left _ _).trans (by norm_num)) ha
    (fun k => envelope_nonneg (b k)) (fun k => envelope_le_one' (b k))
    (fun k m ε hε hεη g hg => by
      dsimp only
      rw [hstep]
      exact envelope_master (b k) ε (hb k) hε.le
        (hεη.trans (min_le_left _ _)) (hεη.trans (min_le_right _ _)) m g hg)
  simpa [b] using hh 0

theorem marginal_xy_finite_algebraic (B : ℝ) (hB : 0 ≤ B) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (n : ℕ) (G : Geometry (n+1))
      (K : Fin (n+1) → Fin (n+1) → ℝ), Envelope G B K → ∀ x y,
        0 ≤ cosCorrelation K x y ∧ cosCorrelation K x y ≤ C*(1+G.d x y)^(-δ) := by
  obtain ⟨c,hc,hdec⟩ := envelope_algebraic_dyadic B hB
  let δ := c/Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := div_pos hc hl
  refine ⟨Real.exp c,δ,Real.exp_pos _,hδ,?_⟩
  intro n G K hK x y
  refine ⟨actual_ferromagnetic_correlation_nonneg K x y (fun p hp => (hK p hp).1), ?_⟩
  let r := radial G x y
  let m := dyadic r
  have hr : 1 ≤ r := radial_ge_one G x y
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hdy := dyadic_contains hr
  have hu : cosCorrelation K x y ≤ Real.exp (-c*(m:ℝ)) :=
    (member_le_envelope G B K x y m hK hdy.1).trans (hdec m)
  have hlog : Real.log r ≤ ((m:ℝ)+1)*Real.log 2 := by
    have hh := Real.log_le_log hr0 hdy.2.le
    rwa [Real.log_pow,Nat.cast_succ] at hh
  have hδlog : δ*Real.log 2 = c := div_mul_cancel₀ c hl.ne'
  have ht := mul_le_mul_of_nonneg_left hlog hδ.le
  have hZ : δ * (((m:ℝ)+1)*Real.log 2) = c*((m:ℝ)+1) := by
    rw [← mul_assoc, mul_comm δ ((m:ℝ)+1),mul_assoc,hδlog,mul_comm]
  rw [hZ] at ht
  refine hu.trans ?_
  change Real.exp (-c*(m:ℝ)) ≤ Real.exp c*r^(-δ)
  rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem marginal_xy_lattice_and_torus (B : ℝ) (hB : 0 ≤ B) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      (∀ (n : ℕ) (pos : Fin (n+1) ↪ ℤ × ℤ) (K : Fin (n+1) → Fin (n+1) → ℝ),
        Envelope (latticeGeom pos) B K → ∀ x y, 0 ≤ cosCorrelation K x y ∧
          cosCorrelation K x y ≤ C*(1+latticeDistance (pos x) (pos y))^(-δ)) ∧
      (∀ (n L : ℕ) (pos : Fin (n+1) ↪ Fin L × Fin L) (K : Fin (n+1) → Fin (n+1) → ℝ),
        Envelope (torusGeom pos) B K → ∀ x y, 0 ≤ cosCorrelation K x y ∧
          cosCorrelation K x y ≤ C*(1+torusDistance (pos x) (pos y))^(-δ)) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := marginal_xy_finite_algebraic B hB
  exact ⟨C,δ,hC,hδ,fun n pos K hK => h n (latticeGeom pos) K hK,
    fun n L pos K hK => h n (torusGeom pos) K hK⟩

#print axioms envelope_master
#print axioms marginal_xy_finite_algebraic
#print axioms marginal_xy_lattice_and_torus
end MarginalXY
