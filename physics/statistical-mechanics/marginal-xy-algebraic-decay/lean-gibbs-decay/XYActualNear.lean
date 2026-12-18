import XYActualGeom
open Finset
noncomputable section
namespace MarginalXY

def shellL {n : ℕ} (G : Geometry n) (x : Fin n) (p : Fin n × Fin n) :=
  dyadic (radial G x (oriented G x p).1)
def shellR {n : ℕ} (G : Geometry n) (x : Fin n) (p : Fin n × Fin n) :=
  dyadic (radial G x (oriented G x p).2)
def distRing {n : ℕ} (G : Geometry n) (p : Fin n × Fin n) := dyadic (G.d p.1 p.2)

def nearBonds {n : ℕ} (G : Geometry n) (x : Fin n) :=
  (bonds n).filter fun p => shellR G x p ≤ shellL G x p+1

lemma radial_ge_one {n : ℕ} (G : Geometry n) (x y : Fin n) : 1 ≤ radial G x y := by
  unfold radial
  linarith [G.nonneg x y]

lemma radial_diff_dist {n : ℕ} (G : Geometry n) (x y z : Fin n) :
    |radial G x y-radial G x z| ≤ G.d y z := by
  unfold radial
  have h := G.triangle x y z
  have h' := G.triangle x z y
  rw [G.symm z y] at h'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem near_cost_actual {n : ℕ} (G : Geometry n) (x : Fin n) (m : ℕ)
    (ε B : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hB : 0 ≤ B)
    (g F : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    (hg0 : ∀ i, m ≤ i → g i=0) (hF : ∀ l, 0 ≤ F l)
    (K W : Fin n → Fin n → ℝ)
    (hK : ∀ p ∈ bonds n, 0 ≤ K p.1 p.2 ∧ K p.1 p.2 ≤ B/(1+G.d p.1 p.2)^4)
    (hW : ∀ p ∈ bonds n, 0 ≤ W p.1 p.2 ∧ W p.1 p.2 ≤ F (distRing G p)) :
    (∑ p ∈ nearBonds G x, K p.1 p.2 *
      (Real.cosh (radialShift ε m g (radial G x p.1)-radialShift ε m g (radial G x p.2))-1) *
      W p.1 p.2) ≤
      (2500*Real.exp 1*ε^2*B) * ∑ i ∈ range m, g i^2*profileCost F i := by
  classical
  let P := nearBonds G x
  let jT := shellL G x
  let dT := distRing G
  let N := m+1+∑ p ∈ P, jT p
  let D := 1+∑ p ∈ P, dT p
  let a := fun u => radialShift ε m g (radial G x u)
  let w := fun p : Fin n × Fin n => K p.1 p.2*(Real.cosh (a p.1-a p.2)-1)*W p.1 p.2
  let C := 625*(2*Real.exp 1)*ε^2*B
  have hP : P ⊆ bonds n := filter_subset _ _
  have ht : ∀ p ∈ P, jT p < N ∧ dT p < D ∧ dT p ≤ jT p+2 := by
    intro p hp
    have hj := single_le_sum (f:=jT) (fun _ _ => Nat.zero_le _) hp
    have hd := single_le_sum (f:=dT) (fun _ _ => Nat.zero_le _) hp
    refine ⟨by dsimp [N]; omega, by dsimp [D]; omega, ?_⟩
    let u := (oriented G x p).1
    let v := (oriented G x p).2
    have hh : G.d u v ≤ radial G x u+radial G x v := by
      have t := G.triangle u x v
      rw [G.symm u x] at t
      unfold radial
      linarith
    have t := dyadic_near_displacement (radial_ge_one G x u) (radial_ge_one G x v)
      (mem_filter.mp hp).2 (show 1 ≤ G.d u v by
        change 1 ≤ G.d (oriented G x p).1 (oriented G x p).2
        rw [oriented_dist]; exact G.ge_one _ _ (ne_of_lt (mem_filter.mp (hP hp)).2))
      hh
    dsimp [u,v] at t
    rw [oriented_dist] at t
    exact t
  have hc := comparable_aggregate_cost P jT dT N D m (by dsimp [N]; omega)
    C (by unfold C; positivity) F g hF hg0 w ht
  have hcell : ∀ j ∈ range N, ∀ l ∈ range D,
       (∑ p ∈ P.filter (fun p => jT p=j ∧ dT p=l), w p) ≤ C*(g j^2+g (j+1)^2)*F l := by
    intro j hj l hl
    let S := P.filter (fun p => jT p=j ∧ dT p=l)
    let Q := S.image (oriented G x)
    have hS : S ⊆ bonds n := (filter_subset _ _).trans hP
    have hQ : Q.card = S.card := card_image_of_injOn ((oriented_injOn G x).mono fun _ hp => hS hp)
    have hcount : Q.card ≤ (2*(2^(j+1):ℕ)+1)^2*(2*(2^(l+1):ℕ)+1)^2 := by
      rw [hQ]
      apply oriented_pair_count G x S hS
      intro p hp
      have ht' := (mem_filter.mp hp).2
      have hr := (dyadic_contains (radial_ge_one G x (oriented G x p).1)).2
      have hd := (dyadic_contains (G.ge_one _ _ (ne_of_lt (mem_filter.mp (hS hp)).2))).2
      change _ < (2:ℝ)^(jT p+1) at hr
      change _ < (2:ℝ)^(dT p+1) at hd
      rw [ht'.1] at hr
      rw [ht'.2] at hd
      rw [oriented_dist]
      push_cast
      exact ⟨by unfold radial at hr; linarith,hd.le⟩
    have hh := comparable_cell_cost Q (radial G x) G.d (pairSym K) (pairSym W)
      ε B (F l) he he' hB (hF l) m j l g hg hg' hcount
      (fun q hq => by
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        have ht' := (mem_filter.mp hp).2
        have hℓ := dyadic_contains (radial_ge_one G x (oriented G x p).1)
        have hr := dyadic_contains (radial_ge_one G x (oriented G x p).2)
        change (2:ℝ)^jT p ≤ radial G x (oriented G x p).1 ∧
          radial G x (oriented G x p).1 < (2:ℝ)^(jT p+1) at hℓ
        rw [ht'.1] at hℓ
        have hkr : jT p ≤ shellR G x p := dyadic_mono (oriented_radial_le G x p)
        have hkn : shellR G x p ≤ jT p+1 := (mem_filter.mp (mem_filter.mp hp).1).2
        rw [ht'.1] at hkr hkn
        have hk := hK p (hS hp)
        have hw := hW p (hS hp)
        have hd := (dyadic_contains (G.ge_one _ _ (ne_of_lt (mem_filter.mp (hS hp)).2))).1
        change (2:ℝ)^dT p ≤ _ at hd
        rw [ht'.2] at hd
        change 0 ≤ W p.1 p.2 ∧ W p.1 p.2 ≤ F (dT p) at hw
        rw [ht'.2] at hw
        rw [pairSym_oriented G x K p (hS hp),pairSym_oriented G x W p (hS hp), oriented_dist]
        exact ⟨hℓ.1,hℓ.2.le,⟨shellR G x p,hkr,hkn,hr.1,hr.2.le⟩,
          by simpa only [oriented_dist] using radial_diff_dist G x (oriented G x p).1 (oriented G x p).2,
          hd,hk.1,hk.2,hw.1,hw.2⟩)
    rw [sum_image] at hh
    · have hw' : (∑ p ∈ S, pairSym K (oriented G x p).1 (oriented G x p).2 *
          (Real.cosh (a (oriented G x p).1-a (oriented G x p).2)-1) *
          pairSym W (oriented G x p).1 (oriented G x p).2) = ∑ p ∈ S, w p := by
        apply sum_congr rfl
        intro p hp
        rw [pairSym_oriented G x K p (hS hp),pairSym_oriented G x W p (hS hp),oriented_cosh]
      rw [hw'] at hh
      convert hh using 1 <;> unfold C <;> ring
    · exact (oriented_injOn G x).mono fun _ hp => hS hp
  convert hc hcell using 1 <;> unfold C <;> ring

#print axioms near_cost_actual
end MarginalXY
