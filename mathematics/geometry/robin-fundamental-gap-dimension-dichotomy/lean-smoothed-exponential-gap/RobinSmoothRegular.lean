import RobinSmoothThin
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter Topology
open scoped BigOperators

noncomputable section
namespace RobinSmoothing

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directional_expWalls (W : WallFamily ι E) (p : ℝ) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => expWalls W p (x+s • v))
      (∑ j, Real.exp (p*wall W j (x+t • v))* (p*W.linear j v)) t := by
  have h (j : ι) : HasDerivAt (fun s : ℝ => Real.exp (p * wall W j (x+s • v)))
      (Real.exp (p*wall W j (x+t • v))*(p*W.linear j v)) t := by
    have hh : HasDerivAt
        (fun s : ℝ => p*(W.linear j x+s*W.linear j v-W.offset j)) (p*W.linear j v) t := by
      convert (((hasDerivAt_id t).mul_const (W.linear j v)).const_add (W.linear j x)
        |>.sub_const (W.offset j)).const_mul p using 1
      ring
    simpa only [wall,map_add,map_smul,smul_eq_mul] using hh.exp
  convert HasDerivAt.sum (u := Finset.univ) (fun j _ => h j) using 1
  funext s
  simp only [Finset.sum_apply,expWalls]

theorem directional_second_positive (W : WallFamily ι E) {p : ℝ} (hp : 0<p)
    (x v : E) (hv : v≠0) (t : ℝ) :
    0 < ∑ j, Real.exp (p*wall W j (x+t • v)) * (p*W.linear j v)^2 := by
  classical
  obtain ⟨j,hj⟩ := W.separates v 0 hv
  have hj' : W.linear j v ≠ 0 := by simpa using hj
  have hterm : 0 < Real.exp (p*wall W j (x+t • v)) * (p*W.linear j v)^2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (mul_ne_zero hp.ne' hj'))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun l : ι => Real.exp (p*wall W l (x+t • v))*(p*W.linear l v)^2)
    (fun i hi => by positivity) (Finset.mem_univ j))

theorem directional_second_expWalls (W : WallFamily ι E) (p : ℝ) (x v : E) (t : ℝ) :
    HasDerivAt (fun s => deriv (fun r : ℝ => expWalls W p (x+r • v)) s)
      (∑ j, Real.exp (p*wall W j (x+t • v)) * (p*W.linear j v)^2) t := by
  simp_rw [(directional_expWalls W p x v _).deriv]
  have h (j : ι) : HasDerivAt
      (fun s : ℝ => Real.exp (p*wall W j (x+s • v))*(p*W.linear j v))
      (Real.exp (p*wall W j (x+t • v))*(p*W.linear j v)^2) t := by
    have hh : HasDerivAt
        (fun s : ℝ => p*(W.linear j x+s*W.linear j v-W.offset j)) (p*W.linear j v) t := by
      convert (((hasDerivAt_id t).mul_const (W.linear j v)).const_add (W.linear j x)
        |>.sub_const (W.offset j)).const_mul p using 1
      ring
    convert hh.exp.mul_const (p*W.linear j v) using 1
    · simp only [wall,map_add,map_smul,smul_eq_mul]
    · simp only [wall,map_add,map_smul,smul_eq_mul]
      ring
  convert HasDerivAt.sum (u := Finset.univ) (fun j _ => h j) using 1
  funext s
  simp only [Finset.sum_apply]

theorem radial_derivative_positive_at_regular_boundary (W : WallFamily ι E) {p : ℝ}
    (hp : 0<p) (h0 : expWalls W p 0<1) (x : E) (hx : expWalls W p x=1) :
    0 < deriv (fun t : ℝ => expWalls W p (t • x)) 1 := by
  have hc : ConvexOn ℝ univ (fun t : ℝ => expWalls W p (t • x)) := by
    refine ⟨convex_univ,?_⟩
    intro a _ b _ s t hs ht hab
    change expWalls W p ((s*a+t*b) • x) ≤ s*expWalls W p (a • x)+t*expWalls W p (b • x)
    rw [add_smul, mul_smul, mul_smul]
    exact (expWalls_strictConvex W hp).convexOn.2 (mem_univ _) (mem_univ _) hs ht hab
  have hd : HasDerivAt (fun t : ℝ => expWalls W p (t • x))
      (deriv (fun t : ℝ => expWalls W p (t • x)) 1) 1 := by
    apply DifferentiableAt.hasDerivAt
    exact ((smooth_expWalls W p).differentiable (by simp)).differentiableAt.comp 1
      (by fun_prop)
  have ht := hc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simp only [slope_def_field,one_smul,zero_smul,hx,sub_zero,div_one] at ht
  linarith

open RobinThin

def shrink (n : ℕ) : ℝ := 1-((n:ℝ)+2)⁻¹

def steepness (k : ℕ) (D ε : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+2)^2 * (Real.log (Fintype.card (Face k) : ℝ)+1) / min (D/2) ε

theorem steepness_bounds (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    0<steepness k D ε n ∧
    Real.log (Fintype.card (Face k) : ℝ) <
    steepness k D ε n*(1-shrink n)*min (D/2) ε := by
  have hcard : (1:ℝ)≤Fintype.card (Face k) := by exact_mod_cast Fintype.card_pos (α:=Face k)
  have hl := Real.log_nonneg hcard
  have hδ : 0<min (D/2) ε := lt_min (by positivity) hε
  have hn : 0<(n:ℝ)+2 := by positivity
  have hs : 1-shrink n = ((n:ℝ)+2)⁻¹ := by unfold shrink; ring
  refine ⟨by unfold steepness; positivity,?_⟩
  rw [hs,steepness]
  have hcomp : ((n:ℝ)+2)^2 * (Real.log (Fintype.card (Face k) : ℝ)+1) / min (D/2) ε *
      ((n:ℝ)+2)⁻¹ * min (D/2) ε =
      ((n:ℝ)+2)*(Real.log (Fintype.card (Face k) : ℝ)+1) := by field_simp [hδ.ne',hn.ne']
  rw [hcomp]
  nlinarith [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) hl]

theorem shrink_range (n : ℕ) : 0<shrink n ∧ shrink n<1 := by
  unfold shrink
  have hn : 0<(n:ℝ)+2 := by positivity
  have hp := inv_pos.mpr hn
  have hq := (inv_lt_one₀ hn).mpr (by linarith : 1<(n:ℝ)+2)
  exact ⟨by linarith,by linarith⟩

theorem shrink_tendsto : Tendsto shrink atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ) ≤ (n:ℝ)+2 from fun _ => by linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [shrink] using (tendsto_const_nhds (x := (1:ℝ))).sub h.inv_tendsto_atTop

def approximant (k : ℕ) (D ε : ℝ) (n : ℕ) : Set (ThinPoint k) :=
  expBody (thinWallFamily k D ε) (steepness k D ε n)

theorem approximant_sandwich (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    ((fun z : ThinPoint k => shrink n • z) '' thinCutCube k D ε) ⊆ approximant k D ε n ∧
    approximant k D ε n ⊆ thinCutCube k D ε := by
  rw [←thin_real_polytope k hD hε]
  have hp := steepness_bounds k hD hε n
  have ht := shrink_range n
  exact ⟨scaled_polytope_sub_expBody _ hp.1 ht.1.le ht.2 (lt_min (by positivity) hε)
    (thin_wall_margin k hD hε) hp.2,expBody_sub_polytope _ hp.1⟩

theorem approximant_at_origin (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    0 ∈ approximant k D ε n := by
  apply (approximant_sandwich k hD hε n).1
  exact ⟨0,thinCutCube_origin k hD hε,smul_zero _⟩

end RobinSmoothing
