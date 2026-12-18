import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace BaranFisher
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def normDual (K : Set E) (x : E) : Set E :=
  {a | ∀ y ∈ K, 0 ≤ 1+⟪a,y-x⟫}

theorem normDual_nonempty (K : Set E) (x : E) : (normDual K x).Nonempty :=
  ⟨0,by simp [normDual]⟩

theorem normDual_isClosed (K : Set E) (x : E) : IsClosed (normDual K x) := by
  have hh : normDual K x = ⋂ y : K, {a | 0 ≤ 1+⟪a,(y:E)-x⟫} := by
    ext a
    simp [normDual]
  rw [hh]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem normDual_bound (K : Set E) {x : E} {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall x r ⊆ K) (a : E) (ha : a ∈ normDual K x) : ‖a‖ ≤ 1/r := by
  by_cases h : a=0
  · simp [h,hr.le]
  · let u := (-r/‖a‖) • a
    have hnorm : 0 < ‖a‖ := norm_pos_iff.mpr h
    have hmem : x+u ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hr,abs_of_pos hnorm,
        div_mul_cancel₀ _ hnorm.ne']
    have hh := ha (x+u) (hB hmem)
    rw [add_sub_cancel_left] at hh
    change 0 ≤ 1+⟪a,(-r/‖a‖) • a⟫ at hh
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
    have he : -r/‖a‖ * ‖a‖^2 = -r * ‖a‖ := by field_simp
    rw [he] at hh
    apply (le_div_iff₀ hr).mpr
    nlinarith

theorem normDual_compact (K : Set E) (x : E) (hx : x ∈ interior K) :
    IsCompact (normDual K x) := by
  letI : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hbr : Metric.closedBall x (r/2) ⊆ K :=
    (Metric.closedBall_subset_ball (by linarith)).trans hB
  apply (isCompact_closedBall (0:E) (1/(r/2))).of_isClosed_subset (normDual_isClosed K x)
  intro a ha
  simpa [Metric.mem_closedBall,dist_zero_right] using normDual_bound K (by linarith : 0 < r/2) hbr a ha

theorem K_eq_normDual_halfspaces (K : Set E) (hK : IsCompact K) (hCv : Convex ℝ K)
    (x : E) (hx : x ∈ interior K) (q : E) :
    q ∈ K ↔ ∀ a ∈ normDual K x, 0 ≤ 1+⟪a,q-x⟫ := by
  constructor
  · intro h a ha
    exact ha q h
  · intro hh
    by_contra hq
    obtain ⟨y,hy,hyM⟩ := exists_norm_eq_iInf_of_complete_convex ⟨x,interior_subset hx⟩ hK.isComplete hCv q
    have hsep := (norm_eq_iInf_iff_real_inner_le_zero hCv (u:=q) hy).mp hyM
    let n := y-q
    have hn : n ≠ 0 := sub_ne_zero.mpr fun h => hq (h ▸ hy)
    have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hlin (z : E) (hz : z ∈ K) : 0 ≤ ⟪n,z-y⟫ := by
      have := hsep z hz
      change 0 ≤ ⟪y-q,z-y⟫
      rw [← neg_sub q y,inner_neg_left]
      simpa using this
    obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let u := (-(r/2)/‖n‖) • n
    have hu : x+u ∈ K := hB (by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by linarith : 0 < r/2),
        abs_of_pos hnn,div_mul_cancel₀ _ hnn.ne']
      linarith)
    let c := ⟪n,x-y⟫
    have hc : 0 < c := by
      have h := hlin (x+u) hu
      rw [show x+u-y = x-y+u by abel,inner_add_right] at h
      change 0 ≤ c+⟪n,(-(r/2)/‖n‖) • n⟫ at h
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at h
      have he : -(r/2)/‖n‖ * ‖n‖^2 = -(r/2)*‖n‖ := by field_simp
      rw [he] at h
      nlinarith [mul_pos (by linarith : 0 < r/2) hnn]
    let a := c⁻¹ • n
    have ha : a ∈ normDual K x := by
      intro z hz
      change 0 ≤ 1+⟪c⁻¹ • n,z-x⟫
      rw [real_inner_smul_left,show z-x = (z-y)-(x-y) by abel,inner_sub_right]
      change 0 ≤ 1+c⁻¹*(⟪n,z-y⟫-c)
      rw [mul_sub,inv_mul_cancel₀ hc.ne']
      have h := mul_nonneg (inv_nonneg.mpr hc.le) (hlin z hz)
      linarith
    have hcq := hh a ha
    change 0 ≤ 1+⟪c⁻¹ • n,q-x⟫ at hcq
    rw [real_inner_smul_left,show q-x = -n-(x-y) by dsimp [n]; abel,inner_sub_right,
      inner_neg_right,real_inner_self_eq_norm_sq] at hcq
    change 0 ≤ 1+c⁻¹*(-‖n‖^2-c) at hcq
    rw [mul_sub,inv_mul_cancel₀ hc.ne'] at hcq
    have hh := mul_neg_of_pos_of_neg (inv_pos.mpr hc) (neg_neg_of_pos (sq_pos_of_pos hnn))
    linarith
def combos (A : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ : Fin n => A))

theorem combos_compact {A : Set E} (hA : IsCompact A) (n : ℕ) :
    IsCompact (combos A n) := by
  apply ((@isCompact_stdSimplex (Fin n) _).prod (isCompact_univ_pi fun _ => hA)).image
  fun_prop

theorem compact_convexHull {A : Set E} (hA : IsCompact A) : IsCompact (convexHull ℝ A) := by
  classical
  let d := Module.finrank ℝ E
  have hEq : convexHull ℝ A = ⋃ n : Fin (d+2), combos A n.1 := by
    ext a
    rw [mem_iUnion]
    constructor
    · intro ha
      obtain ⟨ι,hι,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull ha
      letI : Fintype ι := hι
      have hCard : Fintype.card ι ≤ d+1 := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let n : Fin (d+2) := ⟨Fintype.card ι,by omega⟩
      let e : ι ≃ Fin n.1 := Fintype.equivFin ι
      refine ⟨n,⟨(w ∘ e.symm,z ∘ e.symm),⟨⟨fun i => (hw _).le,?_⟩,?_⟩,?_⟩⟩
      · rw [← hs]
        exact (Fintype.sum_equiv e _ _ (fun i => by simp)).symm
      · intro i _
        exact hz ⟨_,rfl⟩
      · rw [← he]
        exact (Fintype.sum_equiv e _ _ (fun i => by simp)).symm
    · rintro ⟨n,⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
        (fun i => hz i (mem_univ i)) rfl
  rw [hEq]
  exact isCompact_iUnion fun n => combos_compact hA n.1
def gap (v z a : E) : ℝ := 1+⟪a,z⟫-⟪a,v⟫^2

def feasible (K : Set E) (x v z : E) : Prop := ∀ a ∈ normDual K x, 0 ≤ gap v z a

def contacts (K : Set E) (x v z : E) : Set E :=
  normDual K x ∩ {a | gap v z a = 0}

theorem continuous_gap (v z : E) : Continuous (gap v z) := by unfold gap; fun_prop

theorem contact_compact {K : Set E} {x : E} (hx : x ∈ interior K) (v z : E) :
    IsCompact (contacts K x v z) :=
  (normDual_compact K x hx).inter_right (isClosed_eq (continuous_gap v z) continuous_const)

theorem compact_positive_floor {A : Set E} (hA : IsCompact A) (g : E → ℝ) (hc : Continuous g)
    (hg : ∀ a ∈ A, 0 < g a) : ∃ c > 0, ∀ a ∈ A, c ≤ g a := by
  rcases A.eq_empty_or_nonempty with h|h
  · exact ⟨1,by norm_num,by simp [h]⟩
  · obtain ⟨a,ha,haMin⟩ := hA.exists_isMinOn h hc.continuousOn
    exact ⟨g a,hg a ha,fun b hb => haMin hb⟩

theorem beyond_of_strict {K : Set E} {x v z : E} (hx : x ∈ interior K)
    (hg : ∀ a ∈ normDual K x, 0 < gap v z a) :
    ∃ c : ℝ, 1 < c ∧ feasible K x (c • v) z := by
  have hc := normDual_compact K x hx
  obtain ⟨δ,hδ,hm⟩ := compact_positive_floor hc _ (continuous_gap _ _) hg
  obtain ⟨a,ha,hMax⟩ := hc.exists_isMaxOn (normDual_nonempty K x)
    (show ContinuousOn (fun b => ⟪b,v⟫^2) (normDual K x) by fun_prop)
  let M := ⟪a,v⟫^2
  have hM : 0 ≤ M := sq_nonneg _
  let c := Real.sqrt (1+δ/(M+1))
  have hp : 0 < δ/(M+1) := div_pos hδ (by linarith)
  have hcs : c^2 = 1+δ/(M+1) := Real.sq_sqrt (by linarith)
  have hc1 : 1 < c := by nlinarith [Real.sqrt_nonneg (1+δ/(M+1))]
  refine ⟨c,hc1,?_⟩
  intro b hb
  have hB : ⟪b,v⟫^2 ≤ M := hMax hb
  have fact : (δ/(M+1))*M ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<M+1)]
    nlinarith
  have h' := (mul_le_mul_of_nonneg_left hB hp.le).trans fact
  unfold gap at hm ⊢
  rw [real_inner_smul_right,mul_pow,hcs]
  nlinarith [hm b hb]

theorem contact_in_hull {K : Set E} {x v z : E} (hx : x ∈ interior K)
    (hf : feasible K x v z)
    (hmax : ∀ c > (1:ℝ), ∀ z', ¬ feasible K x (c • v) z') :
    (0:E) ∈ convexHull ℝ (contacts K x v z) := by
  classical
  by_contra hno
  have hC := contact_compact hx v z
  rcases (contacts K x v z).eq_empty_or_nonempty with he|he
  · have hg (a : E) (ha : a ∈ normDual K x) : 0 < gap v z a := by
      have hn : gap v z a ≠ 0 := fun hz => by
        have h0 : a ∈ contacts K x v z := ⟨ha,hz⟩
        rw [he] at h0
        exact h0
      exact (hf a ha).lt_of_ne hn.symm
    obtain ⟨c,hc,hcf⟩ := beyond_of_strict hx hg
    exact hmax c hc z hcf
  let B := convexHull ℝ (contacts K x v z)
  have hBc : IsCompact B := compact_convexHull hC
  have hBv : Convex ℝ B := convex_convexHull _ _
  obtain ⟨d,hd,hdM⟩ := exists_norm_eq_iInf_of_complete_convex
    (he.mono (subset_convexHull ℝ _)) hBc.isComplete hBv (0:E)
  have hn : d ≠ 0 := by intro h; apply hno; simpa [B,h] using hd
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero hBv (u:=(0:E)) hd).mp hdM
  have hgap (a : E) (ha : a ∈ contacts K x v z) : ‖d‖^2 ≤ ⟪a,d⟫ := by
    have h := hsep a (subset_convexHull ℝ _ ha)
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h
    rw [show ⟪d,a⟫ = ⟪a,d⟫ from real_inner_comm _ _] at h
    linarith
  let A := normDual K x
  have hA : IsCompact A := normDual_compact K x hx
  let C := A ∩ {a | ⟪a,d⟫ ≤ ‖d‖^2/2}
  have hCc : IsCompact C := hA.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hNot (a : E) (ha : a ∈ C) : 0 < gap v z a := by
    have h0 := hf a ha.1
    have hd2 : 0 < ‖d‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
    have hlt : gap v z a ≠ 0 := fun hz => by
      have h := hgap a ⟨ha.1,hz⟩
      have h' : ⟪a,d⟫ ≤ ‖d‖^2/2 := ha.2
      linarith
    exact h0.lt_of_ne hlt.symm
  obtain ⟨η,hη,hηB⟩ := compact_positive_floor hCc _ (continuous_gap _ _) hNot
  obtain ⟨a,ha,hMax⟩ := hA.exists_isMaxOn (normDual_nonempty K x)
    (show ContinuousOn (fun r => |⟪r,d⟫|) A by fun_prop)
  let M := |⟪a,d⟫|
  have hM : 0 ≤ M := abs_nonneg _
  let ε := η/(M+1)
  have hε : 0 < ε := div_pos hη (by linarith)
  have hsmall : ε*M < η := by
    change η/(M+1)*M < η
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0<M+1)]
    nlinarith
  have hg (b : E) (hb : b ∈ A) : 0 < gap v (z+ε • d) b := by
    have hex : gap v (z+ε • d) b = gap v z b + ε*⟪b,d⟫ := by
      unfold gap
      rw [inner_add_right,real_inner_smul_right]
      ring
    rw [hex]
    by_cases hC : b ∈ C
    · have hm : |⟪b,d⟫| ≤ M := hMax hb
      have hl := (neg_abs_le (⟪b,d⟫)).trans' (neg_le_neg hm)
      linarith [hηB b hC,mul_le_mul_of_nonneg_left hl hε.le]
    · have hpos : 0 < ⟪b,d⟫ := by
        have hh : ¬⟪b,d⟫ ≤ ‖d‖^2/2 := fun h => hC ⟨hb,h⟩
        linarith [sq_nonneg ‖d‖,lt_of_not_ge hh]
      linarith [hf b hb,mul_pos hε hpos]
  obtain ⟨c,hc,hcf⟩ := beyond_of_strict hx hg
  exact hmax c hc (z+ε • d) hcf
def ellipse (K : Set E) (x v z : E) : Prop :=
  x+z ∈ K ∧ ∀ t : ℝ, x+(2*t/(1+t^2)) • v+(t^2/(1+t^2)) • z ∈ K

theorem eval_ellipse_point (x v z a : E) (t : ℝ) :
    1+⟪a,x+(2*t/(1+t^2)) • v+(t^2/(1+t^2)) • z-x⟫ =
      (1+2*t*⟪a,v⟫+t^2*(1+⟪a,z⟫))/(1+t^2) := by
  rw [show x+(2*t/(1+t^2)) • v+(t^2/(1+t^2)) • z-x =
      (2*t/(1+t^2)) • v+(t^2/(1+t^2)) • z by abel,
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
  field_simp
  ring

theorem feasible_iff_ellipse (K : Set E) (hK : IsCompact K) (hCv : Convex ℝ K)
    (x v z : E) (hx : x ∈ interior K) :
    feasible K x v z ↔ ellipse K x v z := by
  have hsep := K_eq_normDual_halfspaces K hK hCv x hx
  constructor
  · intro h
    refine ⟨(hsep _).mpr ?_,fun t => (hsep _).mpr ?_⟩
    · intro a ha
      have hh := h a ha
      unfold gap at hh
      rw [add_sub_cancel_left]
      nlinarith [sq_nonneg ⟪a,v⟫]
    · intro a ha
      rw [eval_ellipse_point]
      refine div_nonneg ?_ (by positivity)
      have hh := h a ha
      unfold gap at hh
      nlinarith [sq_nonneg (1+t*⟪a,v⟫),mul_nonneg hh (sq_nonneg t)]
  · rintro ⟨hz,he⟩ a ha
    let c := ⟪a,v⟫
    let b := 1+⟪a,z⟫
    change 0 ≤ b-c^2
    have hb : 0 ≤ b := by
      have h := ha (x+z) hz
      simpa [b,add_sub_cancel_left] using h
    by_cases hc : c=0
    · simpa [hc] using hb
    · have hall (t : ℝ) : 0 ≤ 1+2*t*c+t^2*b := by
        have hh := ha _ (he t)
        rw [eval_ellipse_point] at hh
        have hpos : 0 < 1+t^2 := by positivity
        have hh' := (le_div_iff₀ hpos).mp hh
        rw [zero_mul] at hh'
        exact hh'
      have hh := hall (-c⁻¹)
      have hj : 1+2*(-c⁻¹)*c+(-c⁻¹)^2*b = (b-c^2)/c^2 := by
        field_simp
        ring
      rw [hj] at hh
      simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_ne_zero hc)).mp hh

structure Measurement (K : Set E) (x : E) (n : ℕ) where
  mass : Fin n → ℝ
  dir : Fin n → E
  mass_pos : ∀ i, 0 < mass i
  dir_mem : ∀ i, dir i ∈ normDual K x
  sum_mass : ∑ i, mass i = 1
  sum_dir : ∑ i, mass i • dir i = 0

def fisher {K : Set E} {x : E} {n : ℕ} (m : Measurement K x n) (v : E) : ℝ :=
  ∑ i, m.mass i * ⟪m.dir i,v⟫^2

theorem fisher_upper {K : Set E} {x v z : E} {n : ℕ} (m : Measurement K x n)
    (hf : feasible K x v z) : fisher m v ≤ 1 := by
  calc
    _ ≤ ∑ i, m.mass i * (1+⟪m.dir i,z⟫) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hf _ (m.dir_mem i))) (m.mass_pos i).le
    _ = 1 := by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,← real_inner_smul_left,← sum_inner,
        m.sum_mass,m.sum_dir,inner_zero_left,add_zero]

theorem attained_at_unit {K : Set E} {x v z : E} (hx : x ∈ interior K)
    (hf : feasible K x v z) (hmax : ∀ c : ℝ, 1 < c → ∀ z', ¬ feasible K x (c • v) z') :
    ∃ n, ∃ m : Measurement K x n, fisher m v = 1 := by
  classical
  obtain ⟨ι,hι,a,w,ha,_,hw,hs,hd⟩ :=
    eq_pos_convex_span_of_mem_convexHull (contact_in_hull hx hf hmax)
  letI : Fintype ι := hι
  let e := Fintype.equivFin ι
  let m : Measurement K x (Fintype.card ι) :=
    ⟨w ∘ e.symm,a ∘ e.symm,fun i => hw _,
      fun i => (ha ⟨e.symm i,rfl⟩).1,
      (Fintype.sum_equiv e _ _ (fun i => by simp)).symm.trans hs,
      (Fintype.sum_equiv e _ _ (fun i => by simp)).symm.trans hd⟩
  refine ⟨_,m,?_⟩
  have ht (i : Fin (Fintype.card ι)) : ⟪m.dir i,v⟫^2 = 1+⟪m.dir i,z⟫ :=
    (sub_eq_zero.mp ((ha ⟨e.symm i,rfl⟩).2)).symm
  simp only [fisher,ht,mul_add,mul_one,Finset.sum_add_distrib,← real_inner_smul_left,← sum_inner,
    m.sum_mass,m.sum_dir,inner_zero_left,add_zero]
theorem fisher_smul {K : Set E} {x v : E} {n : ℕ} (m : Measurement K x n) (c : ℝ) :
    fisher m (c • v) = c^2*fisher m v := by
  unfold fisher
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right]
  ring

theorem baran_Fisher_attains_and_bounds_normalized
    (K : Set E) (hK : IsCompact K) (hCv : Convex ℝ K) (x : E) (hx : x ∈ interior K)
    (δ : E → ℝ) (hδ : ∀ v, 0 ≤ δ v)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ v, δ (c • v) = c*δ v)
    (hBLMR : ∀ v, δ v ≤ 1 ↔ ∃ z, ellipse K x v z) (v : E) :
    (∀ n (m : Measurement K x n), fisher m v ≤ (δ v)^2) ∧
      ∃ n, ∃ m : Measurement K x n, fisher m v = (δ v)^2 := by
  classical
  have hEll (w : E) : δ w ≤ 1 ↔ ∃ z, feasible K x w z := by
    rw [hBLMR]
    exact exists_congr fun z => (feasible_iff_ellipse K hK hCv x w z hx).symm
  rcases eq_or_lt_of_le (hδ v) with hd|hd
  · have hz : δ v = 0 := hd.symm
    have hUpper (n : ℕ) (m : Measurement K x n) : fisher m v ≤ (δ v)^2 := by
      rw [hz,zero_pow (by norm_num : 2 ≠ (0:ℕ))]
      by_contra! hm
      let c := 1+1/Real.sqrt (fisher m v)
      have hc : 0 < c := by
        have hh := Real.sqrt_pos.2 hm
        positivity
      have hdc : δ (c • v) ≤ 1 := by rw [hhom c hc.le,hz,mul_zero]; norm_num
      obtain ⟨z,hz⟩ := (hEll _).mp hdc
      have hmB := fisher_upper m hz
      rw [fisher_smul] at hmB
      have hS := Real.sq_sqrt hm.le
      have hSpos := Real.sqrt_pos.2 hm
      have hC : c*Real.sqrt (fisher m v) = Real.sqrt (fisher m v)+1 := by
        unfold c
        field_simp [hSpos.ne']
      have hC2 := congrArg (· ^ (2:ℕ)) hC
      change (c*Real.sqrt (fisher m v))^2 = (Real.sqrt (fisher m v)+1)^2 at hC2
      rw [mul_pow,hS] at hC2
      nlinarith
    refine ⟨hUpper,1,⟨fun _ => 1,fun _ => 0,fun _ => one_pos,
      fun _ => by simp [normDual],by simp,by simp⟩,?_⟩
    simp [fisher,hz]
  · let u := (δ v)⁻¹ • v
    have hu : δ u = 1 := by
      dsimp [u]
      rw [hhom _ (inv_nonneg.mpr hd.le),inv_mul_cancel₀ hd.ne']
    have hv : (δ v) • u = v := by
      dsimp [u]
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    obtain ⟨z,hz⟩ := (hEll _).mp hu.le
    have hMax (c : ℝ) (hc : 1 < c) (z' : E) : ¬ feasible K x (c • u) z' := by
      intro hh
      have h := (hEll _).mpr ⟨z',hh⟩
      rw [hhom c (by linarith),hu,mul_one] at h
      linarith
    refine ⟨fun n m => ?_,?_⟩
    · have hm := fisher_upper m hz
      rw [← congrArg (fisher m) hv,fisher_smul]
      simpa using mul_le_mul_of_nonneg_left hm (sq_nonneg (δ v))
    · obtain ⟨n,m,hm⟩ := attained_at_unit hx hz hMax
      exact ⟨n,m,by rw [← congrArg (fisher m) hv,fisher_smul,hm,mul_one]⟩
structure AffineMeasurement (K : Set E) (x : E) (n : ℕ) where
  value : Fin n → ℝ
  gradient : Fin n → E
  nonzero : ∀ i, value i ≠ 0 ∨ gradient i ≠ 0
  nonneg : ∀ i y, y ∈ K → 0 ≤ value i+⟪gradient i,y-x⟫
  total : ∀ y ∈ K, ∑ i, (value i+⟪gradient i,y-x⟫) = 1

def actualFisher {K : Set E} {x : E} {n : ℕ} (m : AffineMeasurement K x n) (v : E) : ℝ :=
  ∑ i, ⟪m.gradient i,v⟫^2/m.value i

theorem interior_gradient_zero {K : Set E} {x : E} (hx : x ∈ interior K) (a : E)
    (h : ∀ y ∈ K, 0 ≤ ⟪a,y-x⟫) : a = 0 := by
  by_contra hn
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr hn
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let y := x+(-(r/2)/‖a‖) • a
  have hy : y ∈ K := hB (by
    change dist (x+(-(r/2)/‖a‖) • a) x < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos (by linarith : 0 < r/2),abs_of_pos hA,div_mul_cancel₀ _ hA.ne']
    linarith)
  have hh := h y hy
  change 0 ≤ ⟪a,x+(-(r/2)/‖a‖) • a - x⟫ at hh
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hA) (sq_pos_of_pos hA))

theorem affine_val_pos {K : Set E} {x : E} (hx : x ∈ interior K) {n : ℕ}
    (m : AffineMeasurement K x n) (i : Fin n) : 0 < m.value i := by
  have h := m.nonneg i x (interior_subset hx)
  rw [sub_self,inner_zero_right,add_zero] at h
  refine h.lt_of_ne ?_
  intro hh
  have hzero : m.gradient i = 0 := interior_gradient_zero hx _ (fun y hy => by
    have H := m.nonneg i y hy
    rwa [← hh,zero_add] at H)
  exact (m.nonzero i).elim (fun H => H hh.symm) (fun H => H hzero)

def normalizeMeasurement {K : Set E} {x : E} (hx : x ∈ interior K) {n : ℕ}
    (m : AffineMeasurement K x n) : Measurement K x n := by
  have hMass := m.total x (interior_subset hx)
  simp only [sub_self,inner_zero_right,add_zero] at hMass
  have hGrad : (∑ i, m.gradient i) = 0 := by
    apply interior_gradient_zero hx
    intro y hy
    have h := m.total y hy
    rw [Finset.sum_add_distrib,hMass,← sum_inner] at h
    linarith
  refine ⟨m.value,fun i => (m.value i)⁻¹ • m.gradient i, affine_val_pos hx m, ?_,hMass,?_⟩
  · intro i y hy
    have h := m.nonneg i y hy
    have hi := affine_val_pos hx m i
    change 0 ≤ 1+⟪(m.value i)⁻¹ • m.gradient i,y-x⟫
    rw [real_inner_smul_left]
    calc
      _ ≤ (m.value i)⁻¹ * (m.value i+⟪m.gradient i,y-x⟫) :=
        mul_nonneg (inv_nonneg.2 hi.le) h
      _ = _ := by rw [mul_add,inv_mul_cancel₀ hi.ne']
  · convert hGrad using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,mul_inv_cancel₀ (affine_val_pos hx m i).ne',one_smul]

def affineFromNormalized {K : Set E} {x : E} {n : ℕ} (m : Measurement K x n) :
    AffineMeasurement K x n := by
  refine ⟨m.mass,fun i => m.mass i • m.dir i,fun i => Or.inl (m.mass_pos i).ne',?_,?_⟩
  · intro i y hy
    rw [real_inner_smul_left,← mul_one_add]
    exact mul_nonneg (m.mass_pos i).le (m.dir_mem i y hy)
  · intro y hy
    simp only [Finset.sum_add_distrib,← sum_inner,m.sum_mass,m.sum_dir,inner_zero_left,add_zero]

theorem raw_normalized_fisher {K : Set E} {x : E} (hx : x ∈ interior K) {n : ℕ}
    (m : AffineMeasurement K x n) (v : E) :
    fisher (normalizeMeasurement hx m) v = actualFisher m v := by
  unfold fisher actualFisher
  apply Finset.sum_congr rfl
  intro i _
  change m.value i*⟪(m.value i)⁻¹ • m.gradient i,v⟫^2 = ⟪m.gradient i,v⟫^2/m.value i
  rw [real_inner_smul_left]
  field_simp [(affine_val_pos hx m i).ne']

theorem normalized_raw_fisher {K : Set E} {x : E} {n : ℕ}
    (m : Measurement K x n) (v : E) : actualFisher (affineFromNormalized m) v = fisher m v := by
  unfold fisher actualFisher
  apply Finset.sum_congr rfl
  intro i _
  change ⟪m.mass i • m.dir i,v⟫^2/m.mass i = m.mass i*⟪m.dir i,v⟫^2
  rw [real_inner_smul_left]
  field_simp [(m.mass_pos i).ne']

/-- First assertion of the classification theorem, with the classical
inscribed-ellipse identification of the Baran norm as the named input. -/
theorem maximum_affine_Fisher_eq_baran_sq
    (K : Set E) (hK : IsCompact K) (hCv : Convex ℝ K) (x : E) (hx : x ∈ interior K)
    (δ : E → ℝ) (hδ : ∀ v, 0 ≤ δ v)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ v, δ (c • v) = c*δ v)
    (hBLMR : ∀ v, δ v ≤ 1 ↔ ∃ z, ellipse K x v z) (v : E) :
    (∀ n (m : AffineMeasurement K x n), actualFisher m v ≤ (δ v)^2) ∧
      ∃ n, ∃ m : AffineMeasurement K x n, actualFisher m v = (δ v)^2 := by
  obtain ⟨hb,⟨n,m,hm⟩⟩ := baran_Fisher_attains_and_bounds_normalized K hK hCv x hx δ hδ hhom hBLMR v
  refine ⟨fun n q => ?_, n, affineFromNormalized m,?_⟩
  · rw [← raw_normalized_fisher hx q v]
    exact hb n _
  · rwa [normalized_raw_fisher]
def conditionEffects (K : Set E) {n : ℕ} (l : Fin n → E →ᵃ[ℝ] ℝ) : Prop :=
  (∀ i, l i ≠ 0) ∧ (∀ i y, y ∈ K → 0 ≤ l i y) ∧ ∀ y ∈ K, ∑ i, l i y = 1

def effectFisher {n : ℕ} (l : Fin n → E →ᵃ[ℝ] ℝ) (x v : E) : ℝ :=
  ∑ i, ((l i).linear v)^2/(l i x)

theorem represent_affine_effect (l : E →ᵃ[ℝ] ℝ) (x : E) :
    ∃ a : E, (∀ v, l.linear v = ⟪a,v⟫) ∧ ∀ y, l y = l x+⟪a,y-x⟫ := by
  let g := LinearMap.toContinuousLinearMap l.linear
  let a := (InnerProductSpace.toDual ℝ E).symm g
  have hg (v : E) : l.linear v = ⟪a,v⟫ :=
    (InnerProductSpace.toDual_symm_apply (x := v) (y := g)).symm
  refine ⟨a,hg,?_⟩
  intro y
  have h := l.map_vadd x (y-x)
  change l (y-x+x) = l.linear (y-x)+l x at h
  rwa [sub_add_cancel,hg,add_comm] at h

theorem effectFisher_to_coordinate {K : Set E} {n : ℕ}
    (l : Fin n → E →ᵃ[ℝ] ℝ) (x : E) (hs : conditionEffects K l) :
    ∃ m : AffineMeasurement K x n, ∀ v, effectFisher l x v = actualFisher m v := by
  classical
  choose a ha₁ ha₂ using fun i : Fin n => represent_affine_effect (l i) x
  let m : AffineMeasurement K x n :=
    ⟨fun i => l i x,a,fun i => by
      by_contra! h
      apply hs.1 i
      ext y
      change l i y = 0
      rw [ha₂,h.1,h.2,inner_zero_left,zero_add],
      fun i y hy => by rw [← ha₂]; exact hs.2.1 i y hy,
      fun y hy => by simp only [← ha₂]; exact hs.2.2 y hy⟩
  refine ⟨m,?_⟩
  intro v
  unfold effectFisher actualFisher
  apply Finset.sum_congr rfl
  intro i _
  change ((l i).linear v)^2/l i x = ⟪a i,v⟫^2/l i x
  rw [ha₁]

def affineEffect (c : ℝ) (a x : E) : E →ᵃ[ℝ] ℝ where
  toFun y := c+⟪a,y-x⟫
  linear := (innerSL ℝ a).toLinearMap
  map_vadd' y v := by
    change c+⟪a,v+y-x⟫ = ⟪a,v⟫+(c+⟪a,y-x⟫)
    rw [show v+y-x = v+(y-x) by abel,inner_add_right]
    ring

theorem coordinate_Fisher_to_effect {K : Set E} {x : E} {n : ℕ} (m : AffineMeasurement K x n) :
    ∃ l : Fin n → E →ᵃ[ℝ] ℝ, conditionEffects K l ∧
      ∀ v, effectFisher l x v = actualFisher m v := by
  classical
  let l : Fin n → E →ᵃ[ℝ] ℝ := fun i => affineEffect (m.value i) (m.gradient i) x
  refine ⟨l,⟨?_,m.nonneg,m.total⟩,?_⟩
  · intro i hi
    have hval := congrArg (fun g : E →ᵃ[ℝ] ℝ => g x) hi
    change m.value i+⟪m.gradient i,x-x⟫ = 0 at hval
    rw [sub_self,inner_zero_right,add_zero] at hval
    have hgrad := congrArg (fun g : E →ᵃ[ℝ] ℝ => g.linear (m.gradient i)) hi
    change ⟪m.gradient i,m.gradient i⟫ = 0 at hgrad
    rw [real_inner_self_eq_norm_sq] at hgrad
    have hz : m.gradient i = 0 := norm_eq_zero.mp (pow_eq_zero hgrad)
    exact (m.nonzero i).elim (fun h => h hval) (fun h => h hz)
  · intro v
    unfold effectFisher actualFisher
    apply Finset.sum_congr rfl
    intro i _
    change ⟪m.gradient i,v⟫^2/(m.value i+⟪m.gradient i,x-x⟫) =
      ⟪m.gradient i,v⟫^2/m.value i
    rw [sub_self,inner_zero_right,add_zero]

/-- All finite measurements by nonzero ordinary affine effects are allowed.
The geometric ellipse criterion is the classical BLMR input of the paper. -/
theorem full_affine_measurement_maximum
    (K : Set E) (hK : IsCompact K) (hCv : Convex ℝ K) (x : E) (hx : x ∈ interior K)
    (δ : E → ℝ) (hδ : ∀ v, 0 ≤ δ v)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ v, δ (c • v) = c*δ v)
    (hBLMR : ∀ v, δ v ≤ 1 ↔ ∃ z, ellipse K x v z) (v : E) :
    (∀ n (l : Fin n → E →ᵃ[ℝ] ℝ), conditionEffects K l → effectFisher l x v ≤ (δ v)^2) ∧
      ∃ n, ∃ l : Fin n → E →ᵃ[ℝ] ℝ, conditionEffects K l ∧ effectFisher l x v = (δ v)^2 := by
  obtain ⟨hb,⟨n,m,hm⟩⟩ := maximum_affine_Fisher_eq_baran_sq K hK hCv x hx δ hδ hhom hBLMR v
  obtain ⟨l,hl,hFl⟩ := coordinate_Fisher_to_effect m
  refine ⟨?_, n,l,hl,(hFl v).trans hm⟩
  intro n l hl
  obtain ⟨q,hq⟩ := effectFisher_to_coordinate l x hl
  exact (hq v).le.trans (hb n q)
theorem ellipse_circle_iff (K : Set E) (x v z : E) :
    ellipse K x v z ↔ ∀ c s : ℝ, c^2+s^2=1 → x+s • v+((1-c)/2) • z ∈ K := by
  constructor
  · rintro ⟨hz,ht⟩ c s hs
    by_cases hc : c = -1
    · have hsz : s = 0 := by rw [hc] at hs; nlinarith
      simpa [hc,hsz] using hz
    · let t := s/(1+c)
      have hn : 1+c ≠ 0 := by intro h; apply hc; linarith
      have hp : 1+t^2 ≠ 0 := by positivity
      have hD : (1+c)^2+s^2 = 2*(1+c) := by nlinarith
      have hs1 : 2*t/(1+t^2) = s := by
        apply (div_eq_iff hp).mpr
        change 2*(s/(1+c)) = s*(1+(s/(1+c))^2)
        field_simp [hn]
        linear_combination -s*hs
      have hc1 : t^2/(1+t^2) = (1-c)/2 := by
        apply (div_eq_iff hp).mpr
        change (s/(1+c))^2 = (1-c)/2*(1+(s/(1+c))^2)
        field_simp [hn]
        linear_combination (1+c)*hs
      simpa only [hs1,hc1] using ht t
  · intro h
    refine ⟨?_,?_⟩
    · simpa using h (-1) 0 (by norm_num)
    · intro t
      let c := (1-t^2)/(1+t^2)
      let s := 2*t/(1+t^2)
      have hp : 1+t^2 ≠ 0 := by positivity
      have hs : c^2+s^2=1 := by
        unfold c s
        field_simp [hp]
        ring
      have hp1 : (1-c)/2=t^2/(1+t^2) := by unfold c; field_simp [hp]; ring
      rw [← hp1]
      exact h c s hs

theorem unit_circle_angle (c s : ℝ) (h : c^2+s^2=1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  let w : ℂ := ⟨c,s⟩
  have hw : ‖w‖=1 := by
    rw [Complex.norm_def]
    change Real.sqrt (c*c+s*s) = 1
    rw [← pow_two,← pow_two,h]
    simp
  have hn : w ≠ 0 := by intro hh; rw [hh,norm_zero] at hw; norm_num at hw
  exact ⟨Complex.arg w,by simpa [hw,w] using Complex.cos_arg hn,
    by simpa [hw,w] using Complex.sin_arg w⟩

theorem full_ellipse_eq_angular (K : Set E) (x v z : E) :
    ellipse K x v z ↔ ∀ θ : ℝ,
      (Real.cos (θ/2))^2 • x+Real.sin θ • v+(Real.sin (θ/2))^2 • (x+z) ∈ K := by
  rw [ellipse_circle_iff]
  have he (θ : ℝ) : x+Real.sin θ • v+((1-Real.cos θ)/2) • z =
      (Real.cos (θ/2))^2 • x+Real.sin θ • v+(Real.sin (θ/2))^2 • (x+z) := by
    have h : (1-Real.cos θ)/2 = (Real.sin (θ/2))^2 := by
      have h0 := Real.cos_two_mul (θ/2)
      rw [show 2*(θ/2)=θ by ring] at h0
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
    rw [h,smul_add]
    have hp : (Real.cos (θ/2))^2 • x+(Real.sin (θ/2))^2 • x = x := by
      rw [← add_smul,show (Real.cos (θ/2))^2+(Real.sin (θ/2))^2=1 by
        linarith [Real.sin_sq_add_cos_sq (θ/2)],one_smul]
    calc
      _ = ((Real.cos (θ/2))^2 • x+(Real.sin (θ/2))^2 • x)+
        Real.sin θ • v+(Real.sin (θ/2))^2 • z := by rw [hp]
      _ = _ := by abel
  constructor
  · intro h θ
    rw [← he]
    exact h _ _ (by linarith [Real.sin_sq_add_cos_sq θ])
  · intro h c s hs
    obtain ⟨θ,hc,hS⟩ := unit_circle_angle c s hs
    rw [← hc,← hS,he]
    exact h θ

/-- Eq. (1) of the classification paper, with its exact angular
    BLMR criterion (3) as the stated classical input. -/
theorem Fisher_maximum_eq_baran_with_angular_BLMR
    (K : Set E) (hK : IsCompact K) (hCv : Convex ℝ K) (x : E) (hx : x ∈ interior K)
    (δ : E → ℝ) (hδ : ∀ v, 0 ≤ δ v)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ v, δ (c • v) = c*δ v)
    (hBLMR : ∀ v, δ v ≤ 1 ↔ ∃ q ∈ K, ∀ θ : ℝ,
      (Real.cos (θ/2))^2 • x+Real.sin θ • v+(Real.sin (θ/2))^2 • q ∈ K) (v : E) :
    (∀ n (l : Fin n → E →ᵃ[ℝ] ℝ), conditionEffects K l → effectFisher l x v ≤ (δ v)^2) ∧
      ∃ n, ∃ l : Fin n → E →ᵃ[ℝ] ℝ, conditionEffects K l ∧ effectFisher l x v = (δ v)^2 := by
  apply full_affine_measurement_maximum K hK hCv x hx δ hδ hhom ?_ v
  intro w
  rw [hBLMR]
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨q-x,(full_ellipse_eq_angular K x w (q-x)).mpr ?_⟩
    simpa [add_comm x,sub_add_cancel] using h
  · rintro ⟨z,h⟩
    exact ⟨x+z,h.1,(full_ellipse_eq_angular K x w z).mp h⟩
theorem Fisher_supremum_eq_baran_with_angular_BLMR
    (K : Set E) (hK : IsCompact K) (hCv : Convex ℝ K) (x : E) (hx : x ∈ interior K)
    (δ : E → ℝ) (hδ : ∀ v, 0 ≤ δ v)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ v, δ (c • v) = c*δ v)
    (hBLMR : ∀ v, δ v ≤ 1 ↔ ∃ q ∈ K, ∀ θ : ℝ,
      (Real.cos (θ/2))^2 • x+Real.sin θ • v+(Real.sin (θ/2))^2 • q ∈ K) (v : E) :
    sSup {s : ℝ | ∃ n, ∃ l : Fin n → E →ᵃ[ℝ] ℝ,
      conditionEffects K l ∧ effectFisher l x v = s} = (δ v)^2 := by
  obtain ⟨hb,⟨n,l,hl,hm⟩⟩ := Fisher_maximum_eq_baran_with_angular_BLMR K hK hCv x hx δ hδ hhom hBLMR v
  let S := {s : ℝ | ∃ n, ∃ l : Fin n → E →ᵃ[ℝ] ℝ,
      conditionEffects K l ∧ effectFisher l x v = s}
  change sSup S = (δ v)^2
  have hs : (δ v)^2 ∈ S := ⟨n,l,hl,hm⟩
  have hup : (δ v)^2 ∈ upperBounds S := by
    rintro _ ⟨n,l,hl,rfl⟩
    exact hb n l hl
  exact le_antisymm (csSup_le ⟨_,hs⟩ hup) (le_csSup ⟨_,hup⟩ hs)
end BaranFisher








