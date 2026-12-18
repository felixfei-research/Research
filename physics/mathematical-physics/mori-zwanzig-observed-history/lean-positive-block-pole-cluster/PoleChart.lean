import PoleMatrix
import PoleRank

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem divisor_count_single {f : ℂ→ℂ} {z : ℂ} {R : ℝ} (hR : 0<R)
    (ha : AnalyticOnNhd ℂ f (closedBall z R))
    (hzero : ∀ w∈closedBall z R, w≠z → f w≠0) (m : ℕ)
    (hm : analyticOrderAt f z=(m:ℕ∞)) :
    zeroCount f z R = m := by
  classical
  unfold zeroCount
  let D := MeromorphicOn.divisor f (closedBall z R)
  have DS := D.finiteSupport (isCompact_closedBall z R)
  let s := DS.toFinset
  change ∑ x∈s,(D x).toNat = m
  have hD : D z = m := by
    unfold D
    rw [MeromorphicOn.divisor_apply ha.meromorphicOn (mem_closedBall_self hR.le),
      (ha z (mem_closedBall_self hR.le)).meromorphicOrderAt_eq,hm]
    change (((m:ℤ):WithTop ℤ).untop₀) = _
    exact WithTop.untop₀_coe (m:ℤ)
  have H x (hx : x∈s) : x=z := by
    have hs : x∈D.support := DS.mem_toFinset.mp hx
    have hb := D.supportWithinDomain hs
    by_contra hn
    have Z := (ha x hb).analyticOrderAt_eq_zero.mpr (hzero x hb hn)
    apply hs
    unfold D
    rw [MeromorphicOn.divisor_apply ha.meromorphicOn hb,(ha x hb).meromorphicOrderAt_eq,Z]
    simp
  by_cases hm0 : m=0
  · rw [hm0]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp [H x hx,hD,hm0]
  · have hz : z∈s := DS.mem_toFinset.mpr (by rw [Function.mem_support,hD]; exact_mod_cast hm0)
    rw [Finset.sum_eq_single_of_mem z hz (fun x hx hn => (hn (H x hx)).elim),hD]
    simp

theorem matrix_analyticOnNhd_from_entries {F : ℂ→Matrix I I ℂ} {S : Set ℂ}
    (H : ∀ z∈S,∀ i j, AnalyticAt ℂ (fun w => F w i j) z) :
    AnalyticOnNhd ℂ F S := by
  intro z hz
  have E : F = fun w => ∑ i : I, ∑ j : I, F w i j • Matrix.single i j (1:ℂ) := by
    funext w
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F w)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [Matrix.smul_single]
  rw [E]
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (H z hz i j).smul analyticAt_const

theorem matrix_analytic_entry {F : ℂ→Matrix I I ℂ} {z : ℂ}
    (h : AnalyticAt ℂ F z) (i j : I) : AnalyticAt ℂ (fun w => F w i j) z := by
  exact ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp h

theorem local_inverse_bounded {F B : ℂ→Matrix I I ℂ} {z : ℂ}
    (hB : ContinuousAt B z)
    (hP : ∀ᶠ w in 𝓝[≠] z, B w=(w-z) • (F w)⁻¹) :
    ∃ K>0, ∃ δ>0, ∀ w, 0<‖w-z‖ → ‖w-z‖≤δ → ‖(F w)⁻¹‖≤K/‖w-z‖ := by
  let K := ‖B z‖+1
  have hK : 0<K := by dsimp [K]; positivity
  have HK : ‖B z‖ < K := by dsimp [K]; linarith
  have A : ∀ᶠ w in 𝓝 z, ‖B w‖<K := hB.norm (gt_mem_nhds HK)
  have H := hP.and (A.filter_mono nhdsWithin_le_nhds)
  change {w | B w=(w-z) • (F w)⁻¹ ∧ ‖B w‖<K} ∈ 𝓝[≠] z at H
  rw [Metric.mem_nhdsWithin_iff] at H
  obtain ⟨ε,hε,HR⟩ := H
  refine ⟨K,hK,ε/2,by positivity,?_⟩
  intro w hw hwr
  have H' : B w=(w-z) • (F w)⁻¹ ∧ ‖B w‖<K := HR ⟨by rw [mem_ball,dist_eq_norm]; linarith,
      fun he => by simpa [Set.mem_singleton_iff.mp he] using hw⟩
  have HB := H'.2
  rw [H'.1,norm_smul] at HB
  exact (le_div_iff₀ hw).mpr (by nlinarith)

#print axioms divisor_count_single
#print axioms local_inverse_bounded
end MZPoleCluster
