import PushyBetheActualConsumptionGeometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open scoped BigOperators

namespace PushyBethe

variable {V : Type*} {b k : ℕ} (G : Geometry V b k)

def Geometry.abstractNear (X : Finset (List ℕ)) : Finset G.Edge := by
  classical
  exact X.biUnion G.fiber

theorem Geometry.mem_abstractNear {X : Finset (List ℕ)} {e : G.Edge} :
    e ∈ G.abstractNear X ↔ ∃ x ∈ X, e ∈ G.fiber x := by
  classical
  unfold Geometry.abstractNear
  exact Finset.mem_biUnion

def Geometry.routedCurrent (I : G.Edge → ℝ) (x : List ℕ) : ℝ :=
  ∑ e ∈ G.fiber x,I e

theorem Geometry.routed_zero_if_not_walkable (I : G.Edge → ℝ) {x : List ℕ}
    (hx : x ∉ G.walkable) : G.routedCurrent I x = 0 := by
  unfold Geometry.routedCurrent
  apply Finset.sum_eq_zero
  intro e he
  exact (hx (G.route_inside_walkable (G.mem_fiber.mp he)).1).elim

theorem Geometry.routed_zero_at_root (I : G.Edge → ℝ) : G.routedCurrent I [] = 0 := by
  unfold Geometry.routedCurrent
  apply Finset.sum_eq_zero
  intro e he
  exact ((G.route_is_real_child_edge (G.mem_fiber.mp he)).1 rfl).elim

theorem Geometry.edge_current_bound (I : G.Edge → ℝ) (x : List ℕ) :
    (G.routedCurrent I x)^2 ≤ (((k+1)*b^(k+1) : ℕ) : ℝ) *
      ∑ e ∈ G.fiber x,(I e)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (G.fiber x) (fun _ => (1 : ℝ)) I
  have hm : (G.routedCurrent I x)^2 ≤ ((G.fiber x).card : ℝ) * ∑ e ∈ G.fiber x,(I e)^2 := by
    simpa [Geometry.routedCurrent,nsmul_eq_mul] using h
  have hcard : ((G.fiber x).card : ℝ) ≤ (((k+1)*b^(k+1) : ℕ) : ℝ) := by
    exact_mod_cast G.card_fiber x
  exact hm.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

private theorem route_sum_fubini (I : G.Edge → ℝ) (X : Finset (List ℕ)) :
    (∑ x ∈ X,∑ e ∈ G.fiber x,(I e)^2) =
      ∑ e ∈ G.abstractNear X,∑ x ∈ X,if x ∈ G.route e then (I e)^2 else 0 := by
  classical
  let F := G.abstractNear X
  change (∑ x ∈ X,∑ e ∈ G.fiber x,(I e)^2) =
    ∑ e ∈ F,∑ x ∈ X,if x ∈ G.route e then (I e)^2 else 0
  calc
    _ = ∑ x ∈ X,∑ e ∈ F,if x ∈ G.route e then (I e)^2 else 0 := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      calc
        _ = ∑ e ∈ G.fiber x,if x ∈ G.route e then (I e)^2 else 0 := by
          exact Finset.sum_congr rfl (fun e he => (if_pos (G.mem_fiber.mp he)).symm)
        _ = _ := by
          refine Finset.sum_subset (fun e he => G.mem_abstractNear.mpr ⟨x,hx,he⟩) ?_
          intro e he hnx
          exact if_neg (fun ht => hnx (G.mem_fiber.mpr ht))
    _ = _ := Finset.sum_comm

private theorem route_sum_along_one (I : G.Edge → ℝ) (X : Finset (List ℕ)) (e : G.Edge) :
    (∑ x ∈ X,if x ∈ G.route e then (I e)^2 else 0) ≤ ((k+1 : ℕ) : ℝ)*(I e)^2 := by
  classical
  have hs : X.filter (fun x => x ∈ G.route e) ⊆ G.route e :=
    fun x h => (Finset.mem_filter.mp h).2
  have hc : (X.filter (fun x => x ∈ G.route e)).card ≤ k+1 :=
    (Finset.card_le_card hs).trans (G.route_path_length e)
  calc
    _ = ∑ _x ∈ X.filter (fun x => x ∈ G.route e),(I e)^2 := by rw [Finset.sum_filter]
    _ = ((X.filter (fun x => x ∈ G.route e)).card : ℝ)*(I e)^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

private theorem route_energy_partial (I : G.Edge → ℝ)
    (hI : Summable (fun e => (I e)^2)) (X : Finset (List ℕ)) :
    (∑ x ∈ X,(G.routedCurrent I x)^2) ≤
      (((k+1)^2*b^(k+1) : ℕ) : ℝ)*(∑' e, (I e)^2) := by
  classical
  let M : ℝ := (((k+1)*b^(k+1) : ℕ) : ℝ)
  let d : ℝ := ((k+1 : ℕ) : ℝ)
  let F := G.abstractNear X
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMd : 0 ≤ M*d := mul_nonneg hM (by dsimp [d]; positivity)
  have hJ : (∑ e ∈ F,(I e)^2) ≤ ∑' e,(I e)^2 :=
    hI.sum_le_tsum F (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ x ∈ X, M*(∑ e ∈ G.fiber x,(I e)^2) :=
      Finset.sum_le_sum (fun x _ => G.edge_current_bound I x)
    _ = M*(∑ x ∈ X,∑ e ∈ G.fiber x,(I e)^2) := by simp only [Finset.mul_sum]
    _ = M*(∑ e ∈ F,∑ x ∈ X, if x ∈ G.route e then (I e)^2 else 0) :=
      congrArg (fun w : ℝ => M*w) (route_sum_fubini G I X)
    _ ≤ M*(∑ e ∈ F,d*(I e)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun e _ => route_sum_along_one G I X e)) hM
    _ = (M*d)*(∑ e ∈ F,(I e)^2) := by simp only [Finset.mul_sum,mul_assoc]
    _ ≤ (M*d)*(∑' e,(I e)^2) := mul_le_mul_of_nonneg_left hJ hMd
    _ = _ := by
      dsimp only [M,d]
      push_cast
      ring

/-- The actual infinite physical wire has square-summable current.
The factor is exactly the path length k+1 times the congestion (k+1)D. -/
theorem Geometry.routed_infinite_energy (I : G.Edge → ℝ)
    (hI : Summable (fun e => (I e)^2)) :
    Summable (fun x => (G.routedCurrent I x)^2) ∧
      (∑' x,(G.routedCurrent I x)^2) ≤
        (((k+1)^2*b^(k+1) : ℕ) : ℝ)*(∑' e,(I e)^2) := by
  have h := route_energy_partial G I hI
  have hJ : Summable (fun x => (G.routedCurrent I x)^2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) h
  exact ⟨hJ,hJ.tsum_le_of_sum_le h⟩

end PushyBethe
