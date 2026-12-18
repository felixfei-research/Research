import WiredProjection
open Set Filter Topology Submodule
open scoped ENNReal InnerProductSpace
namespace WiredTransfer
variable {V E : Type*} [DecidableEq V]

theorem weak_inverse_unique (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (y : L2 E) {z : L2 V×L2 E} (hz : z∈graph N)
    (he : ∀ w : L2 V×L2 E, w∈graph N →
      ε*⟪z.1,w.1⟫_ℝ+⟪z.2,w.2⟫_ℝ=⟪y,w.2⟫_ℝ) :
    z=(regularizedPotential N ε y,regularized N ε y) := by
  let p := (regularizedPotential N ε y,regularized N ε y)
  let w := z-p
  have hw : w∈graph N := (graph N).sub_mem hz (actual_regularized_pair N ε y)
  have h1 := he w hw
  have h2 := true_weak_shifted_inverse N hε y w hw
  have hW : ε*⟪w.1,w.1⟫_ℝ+⟪w.2,w.2⟫_ℝ=0 := by
    change ε*⟪z.1-p.1,w.1⟫_ℝ+⟪z.2-p.2,w.2⟫_ℝ=0
    simp only [inner_sub_left]
    linarith
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hW
  have hw1 : w.1=0 := by
    by_contra hne
    have H := mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hne))
    nlinarith [sq_nonneg ‖w.2‖]
  have hw2 : w.2=0 := by simpa [hw1,norm_eq_zero] using hW
  have hw0 : w=0 := Prod.ext hw1 hw2
  exact sub_eq_zero.mp hw0

theorem regularized_in_range (N : Network V E) (ε : ℝ) (y : L2 E) :
    regularized N ε y ∈ gradientRange N :=
  ⟨(regularizedPotential N ε y,regularized N ε y),actual_regularized_pair N ε y,rfl⟩

theorem wired_error_pythagoras (N : Network V E) (y k : L2 E) (hk : k∈wiredSpace N) :
    ‖y-k‖^2 = ‖y-wiredProjection N y‖^2+‖wiredProjection N y-k‖^2 := by
  let p := wiredProjection N y
  have hp : p∈wiredSpace N := (wiredSpace N).starProjection_apply_mem y
  have hi : ⟪y-p,p-k⟫_ℝ=0 := (wiredSpace N).starProjection_inner_eq_zero y _
    ((wiredSpace N).sub_mem hp hk)
  rw [show y-k=(y-p)+(p-k) by abel, norm_add_sq_real,hi,mul_zero,add_zero]

theorem wired_transfer_strong_limit (N : Network V E) (y : L2 E) :
    Tendsto (fun ε=>regularized N ε y) (𝓝[>] 0) (𝓝 (wiredProjection N y)) := by
  let p := wiredProjection N y
  have hp : p∈wiredSpace N := (wiredSpace N).starProjection_apply_mem y
  rw [Metric.tendsto_nhds]
  intro η hη
  have hm : p∈closure (gradientRange N : Set (L2 E)) := hp
  obtain ⟨g,hg,hNear⟩ := (Metric.mem_closure_iff.mp hm) (η/2) (by positivity)
  obtain ⟨z,hz,hgz⟩ := hg
  change z.2=g at hgz
  have hDist : ‖p-z.2‖ < η/2 := by
    rw [hgz,←dist_eq_norm]
    exact hNear
  have hg2 : ‖p-z.2‖^2 < η^2/4 := by nlinarith [norm_nonneg (p-z.2)]
  have hRoom : 0<η^2/2 := by positivity
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] 0,ε*‖z.1‖^2 < η^2/2 := by
    have ht : Tendsto (fun ε : ℝ => ε*‖z.1‖^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.continuousAt (x:=(0:ℝ))).tendsto.mul_const (‖z.1‖^2)
        |>.mono_left nhdsWithin_le_nhds
    exact ht.eventually_lt_const hRoom
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),hE] with ε hε hE'
  have hreg := lifted_error_bound N hε y z hz
  have hkm : regularized N ε y∈wiredSpace N := le_topologicalClosure _ (regularized_in_range N ε y)
  rw [wired_error_pythagoras N y _ hkm,wired_error_pythagoras N y z.2
    (le_topologicalClosure _ ⟨z,hz,rfl⟩)] at hreg
  change ‖y-p‖^2 + ‖p-regularized N ε y‖^2 ≤
      ε*‖z.1‖^2 + (‖y-p‖^2+‖p-z.2‖^2) at hreg
  rw [dist_eq_norm,norm_sub_rev]
  by_contra hn
  have hN : η ≤ ‖p-regularized N ε y‖ := le_of_not_gt hn
  nlinarith [pow_le_pow_left₀ hη.le hN 2]

end WiredTransfer
