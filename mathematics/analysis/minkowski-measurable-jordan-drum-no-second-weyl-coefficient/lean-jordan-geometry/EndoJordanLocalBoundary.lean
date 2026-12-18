import EndoJordanBoundarySet
noncomputable section
namespace EndoJordan
open Set Filter Metric
open scoped Topology

def terminalPoint (D : ℝ) (q : ℕ) : Plane := ((∑' n, (boxX D q n+interGap D q n)),0)
def finiteBody (D : ℝ) (q : ℕ) (A : ℕ→Bool) (N : ℕ) : Set Plane :=
  ⋃ n : Fin N, assembledBlock D q n (A n)

theorem off_tip_body_stabilizes {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (x : Plane)
    (hx : x ≠ terminalPoint D q) :
    ∃ N : ℕ, ∃ r>0, ∀ M≥N, assembledClosed D q A ∩ ball x r =
      finiteBody D q A M ∩ ball x r := by
  let p := terminalPoint D q
  let r := dist x p/2
  have hr : 0<r := half_pos (dist_pos.mpr hx)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (assembled_tails_in_ball hD hD₂ q hq A r hr)
  refine ⟨N,r,hr,?_⟩
  intro M hM
  ext z
  constructor
  · rintro ⟨hz,hzr⟩
    rcases hz with hz | hz
    · have e : z=p := hz
      subst z
      have H := mem_ball.mp hzr
      rw [dist_comm] at H
      dsimp [r,p,terminalPoint] at H hr
      linarith
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      have hnm : n<M := by
        by_contra! e
        have H : dist z p<r := mem_ball.mp (hN n (hM.trans e) hn)
        have H' := mem_ball.mp hzr
        have tri := dist_triangle x z p
        rw [dist_comm x z] at tri
        dsimp [r] at H H'
        linarith
      exact ⟨mem_iUnion.mpr ⟨⟨n,hnm⟩,hn⟩,hzr⟩
  · rintro ⟨hz,hzr⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact ⟨Or.inr (mem_iUnion.mpr ⟨n.val,hn⟩),hzr⟩

theorem eventuallyEq_interior_at {X : Type*} [TopologicalSpace X] {x : X} {S T : Set X}
    (h : S =ᶠ[𝓝 x] T) : x∈interior S ↔ x∈interior T := by
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  change (∀ᶠ y in 𝓝 x, y∈S) ↔ (∀ᶠ y in 𝓝 x, y∈T)
  exact ⟨fun hs => by filter_upwards [hs,h] with y hy he; exact (Iff.of_eq he).mp hy,
    fun ht => by filter_upwards [ht,h] with y hy he; exact (Iff.of_eq he).mpr hy⟩

theorem off_tip_boundary_stabilizes {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (x : Plane)
    (hx : x ≠ terminalPoint D q) :
    ∃ N : ℕ, ∀ M≥N, x∈frontier (assembledDomain D q A) ↔ x∈frontier (finiteBody D q A M) := by
  obtain ⟨N,r,hr,hN⟩ := off_tip_body_stabilizes hD hD₂ q hq A x hx
  refine ⟨N,?_⟩
  intro M hM
  have K := hN M hM
  have O : IsClosed (finiteBody D q A M) :=
    isClosed_iUnion_of_finite (fun n : Fin M => assembledBlock_isClosed D q n.val (A n.val))
  rw [actual_boundary_eq_removed_interior hD hD₂ q hq A,frontier,O.closure_eq]
  have B : assembledClosed D q A =ᶠ[𝓝 x] finiteBody D q A M := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    change (y∈assembledClosed D q A) = (y∈finiteBody D q A M)
    have H := Set.ext_iff.mp K y
    simp only [mem_inter_iff,hy,and_true] at H
    exact propext H
  change x∈assembledClosed D q A ∧ x∉interior (assembledClosed D q A) ↔
    x∈finiteBody D q A M ∧ x∉interior (finiteBody D q A M)
  exact and_congr (Iff.of_eq B.eq_of_nhds) (not_congr (eventuallyEq_interior_at B))

#print axioms off_tip_boundary_stabilizes
end EndoJordan
