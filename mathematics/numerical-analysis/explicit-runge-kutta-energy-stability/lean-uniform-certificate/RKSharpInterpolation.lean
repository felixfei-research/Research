import RKUniform
import Mathlib.Order.Zorn
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

open scoped InnerProductSpace BigOperators
open Finset
namespace RKExactExtension

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem centered_variance (w : I → ℝ) (v : I → E)
    (hw : (∑ i,w i) = 1) (hv : (∑ i,w i • v i) = 0) :
    (∑ i,w i * ‖v i‖^2) = (∑ i,∑ j,w i * w j * ‖v i-v j‖^2)/2 := by
  have h₁ i : (∑ j,w i * w j * ‖v i‖^2) = w i * ‖v i‖^2 := by
    calc
      _ = (w i * ‖v i‖^2) * ∑ j,w j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by simp [hw]
  have h₂ j : (∑ i,w i * w j * ‖v j‖^2) = w j * ‖v j‖^2 := by
    calc
      _ = (w j * ‖v j‖^2) * ∑ i,w i := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by simp [hw]
  have h₀ i : (∑ j,w i * w j * (2*⟪v i,v j⟫_ℝ)) = 0 := by
    calc
      _ = (2*w i) * ⟪v i, ∑ j,w j • v j⟫_ℝ := by
        rw [inner_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right]
        ring
      _ = _ := by simp [hv]
  simp_rw [norm_sub_sq_real]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have he : (∑ i,∑ j,w i * w j * ‖v j‖^2) = ∑ i,w i * ‖v i‖^2 := by rw [Finset.sum_comm]; simp_rw [h₂]
  rw [he]
  simp_rw [h₁,h₀]
  simp

theorem centered_sum (w : I → ℝ) (v : I → E) (hw : (∑ i,w i)=1) :
    (∑ i, w i • (v i - ∑ j,w j • v j)) = 0 := by
  simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,one_smul,sub_self]

theorem variance_decomp (w : I → ℝ) (v : I → E) (x : E) (hw : (∑ i,w i)=1) :
    (∑ i,w i * ‖v i - x‖^2) =
      (∑ i,∑ j,w i*w j*‖v i-v j‖^2)/2 + ‖(∑ j,w j • v j) - x‖^2 := by
  let z := ∑ j,w j • v j
  have h := centered_variance w (fun i => v i-z) hw (centered_sum w v hw)
  simp_rw [sub_sub_sub_cancel_right] at h
  have hin i : ⟪v i-z,z-x⟫_ℝ = ⟪v i-x,z-x⟫_ℝ - ⟪z-x,z-x⟫_ℝ := by
    rw [← inner_sub_left,sub_sub_sub_cancel_right]
  calc
    _ = (∑ i,w i * ‖v i-z‖^2) + ‖z-x‖^2 := by
      have hh (i : I) : ‖v i-x‖^2 = ‖v i-z‖^2+2*⟪v i-z,z-x⟫_ℝ + ‖z-x‖^2 := by
        rw [← norm_add_sq_real,sub_add_sub_cancel]
      simp_rw [hh,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul]
      have hzero : (∑ i,w i * (2*⟪v i-z,z-x⟫_ℝ)) = 0 := by
        rw [show (∑ i,w i * (2*⟪v i-z,z-x⟫_ℝ)) = 2 * ⟪∑ i,w i • (v i-z),z-x⟫_ℝ by
          rw [sum_inner,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_smul_left]
          ring]
        simp [z,centered_sum w v hw]
      rw [hzero]; ring
    _ = _ := by rw [h]

open Set Filter Metric
open scoped Topology

theorem exists_barycentric_minimax [Nonempty I]
    (v : I → E) (r : I → ℝ) :
    ∃ z : E, ∃ t : ℝ, z ∈ convexHull ℝ {p | ∃ i, ‖z-v i‖^2-r i = t ∧ v i=p} ∧
      ∀ i, ‖z-v i‖^2-r i ≤ t := by
  classical
  let q (i : I) (z : E) : ℝ := ‖z-v i‖^2-r i
  let F (z : E) := univ.sup' univ_nonempty (fun i => q i z)
  let K := convexHull ℝ (Set.range v)
  have hc (i : I) : Continuous (q i) := by dsimp [q]; fun_prop
  have hF : Continuous F :=
    Continuous.finset_sup'_apply univ_nonempty (fun i _ => hc i)
  have hK : IsCompact K := (Set.finite_range v).isCompact_convexHull
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ((Set.range_nonempty _).mono (subset_convexHull ℝ _)) hF.continuousOn
  have hle (i : I) : q i z ≤ F z := Finset.le_sup' (f := fun i => q i z) (Finset.mem_univ i)
  let A : Set E := {p | ∃ i, q i z = F z ∧ v i=p}
  let H := convexHull ℝ A
  refine ⟨z,F z,?_,hle⟩
  change z ∈ H
  by_contra hn
  have ha : A.Nonempty := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty : (univ : Finset I).Nonempty) (fun i => q i z)
    exact ⟨v i,i,hi.symm,rfl⟩
  have han : A ⊆ Set.range v := by rintro _ ⟨i,_,rfl⟩; exact Set.mem_range_self _
  have hH : IsCompact H := ((Set.finite_range v).subset han).isCompact_convexHull
  have hHK : H ⊆ K := convexHull_mono han
  obtain ⟨p,hp,hproj⟩ := exists_norm_eq_iInf_of_complete_convex
    (ha.mono (subset_convexHull ℝ A)) hH.isComplete (convex_convexHull ℝ A) z
  have hpineq := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ A) hp).mp hproj
  have hneq : z-p ≠ 0 := sub_ne_zero.mpr (fun h => hn (h.symm ▸ hp))
  let move (s : ℝ) := z + s • (p-z)
  have hcont : Continuous move := by dsimp [move]; fun_prop
  have heach (i : I) : ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0), q i (move s) < F z := by
    by_cases hi : q i z = F z
    · have hmem : v i ∈ H := subset_convexHull ℝ A ⟨i,hi,rfl⟩
      have hb := hpineq (v i) hmem
      have hzq : ⟪z-v i,p-z⟫_ℝ ≤ -‖p-z‖^2 := by
        have hswap : ⟪z-v i,p-z⟫_ℝ =
            -‖p-z‖^2+⟪z-p,v i-p⟫_ℝ := by
          rw [show z-v i = (z-p)-(v i-p) by abel,
            show p-z = -(z-p) by abel, inner_neg_right,inner_sub_left,
            real_inner_self_eq_norm_sq, real_inner_comm (v i-p) (z-p),norm_neg]
          ring
        linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs hsl
      have hs0 : (0:ℝ) < s := hs
      have hs1 : s < (1:ℝ) := hsl
      have hnorm : ‖p-z‖^2 > 0 := sq_pos_of_ne_zero (ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp hneq).symm)))
      have hcal : q i (move s) = q i z + 2*s*⟪z-v i,p-z⟫_ℝ + s^2 * ‖p-z‖^2 := by
        dsimp [q,move]
        rw [show z+s • (p-z)-v i = (z-v i)+s • (p-z) by abel,
          norm_add_sq_real,real_inner_smul_right, norm_smul, mul_pow,Real.norm_eq_abs,sq_abs]
        ring
      rw [hcal,hi]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs0) (sub_nonpos.mpr hzq),
        mul_pos hs0 (mul_pos (by linarith : 0 < 2-s) hnorm)]
    · have hi' : q i (move 0) < F z := by
        simpa [move] using lt_of_le_of_ne (hle i) hi
      exact mem_nhdsWithin_of_mem_nhds ((hc i).comp hcont |>.continuousAt.preimage_mem_nhds (Iio_mem_nhds hi'))
  have all : ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0), ∀ i, q i (move s) < F z :=
    Filter.eventually_all.mpr heach
  have pack : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s ∈ Set.Ioi 0 ∧ s ∈ Set.Iio 1 ∧
      ∀ i, q i (move s) < F z := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),all] with s hs hl h
    exact ⟨hs,hl,h⟩
  obtain ⟨s,hs,hslt,hall⟩ := pack.exists
  have hs0 : (0:ℝ) < s := hs
  have hs1 : s < (1:ℝ) := hslt
  have hmK : move s ∈ K := by
    have hconv := (convex_convexHull ℝ (Set.range v)) hz (hHK hp)
      (by linarith : 0 ≤ 1-s) (le_of_lt hs0) (by ring : 1-s+s=1)
    convert hconv using 1
    dsimp [move]
    module
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' (univ_nonempty : (univ : Finset I).Nonempty) (fun i => q i (move s))
  exact (not_lt_of_ge (hmin hmK)) (he.trans_lt (hall i))


theorem finite_one_point_extension
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : I → V) (v : I → E) (x : V) (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ i j, ‖v i-v j‖ ≤ L*‖u i-u j‖) :
    ∃ y : E, ∀ i, ‖y-v i‖ ≤ L*‖x-u i‖ := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hi => exact ⟨0,fun i => isEmptyElim i⟩
  | inr hi =>
    obtain ⟨z,t,hz,hle⟩ := exists_barycentric_minimax v (fun i => L^2*‖u i-x‖^2)
    rw [mem_convexHull_iff_exists_fintype] at hz
    obtain ⟨κ,hκ,w,p,hn,hw,hps,hwp⟩ := hz
    letI := hκ
    choose j hj hp using hps
    have he : (∑ i,w i * (‖p i-z‖^2 - L^2 * ‖u (j i)-x‖^2)) = t := by
      have hterm (i : κ) : ‖p i-z‖^2-L^2*‖u (j i)-x‖^2 = t := by
        rw [← hp i,norm_sub_rev]
        exact hj i
      simp_rw [hterm]
      rw [← Finset.sum_mul,hw,one_mul]
    have hvar := variance_decomp w p z hw
    rw [hwp,sub_self,norm_zero] at hvar
    norm_num at hvar
    have hvarx := variance_decomp w (u ∘ j) x hw
    have hpair : (∑ i, ∑ l, w i*w l*‖p i-p l‖^2) ≤
        L^2 * (∑ i,∑ l,w i*w l*‖u (j i)-u (j l)‖^2) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro l _
      have hh : ‖p i-p l‖^2 ≤ L^2*‖u (j i)-u (j l)‖^2 := by
        rw [← hp i,← hp l,← mul_pow]
        gcongr
        exact hlip (j i) (j l)
      calc
        _ ≤ (w i*w l)*(L^2*‖u (j i)-u (j l)‖^2) :=
          mul_le_mul_of_nonneg_left hh (mul_nonneg (hn i) (hn l))
        _ = _ := by ring
    have htn : t ≤ 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,Function.comp_apply] at he hvarx
      have heq : (∑ i,w i*(L^2*‖u (j i)-x‖^2)) =
          L^2*(∑ i,w i*‖u (j i)-x‖^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [heq,hvar,hvarx] at he
      nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg ‖(∑ j_1,w j_1 • u (j j_1))-x‖)]
    refine ⟨z,fun i => ?_⟩
    have hsq := (hle i).trans htn
    rw [norm_sub_rev x]
    rw [← mul_pow] at hsq
    nlinarith [norm_nonneg (z-v i), mul_nonneg hL (norm_nonneg (u i-x))]

section Global
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace E]

def ContractiveGraph (G : Set (V × E)) (L : ℝ) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, ‖p.2-q.2‖ ≤ L * ‖p.1-q.1‖

theorem graph_one_point (G : Set (V × E)) (L : ℝ) (hL : 0 ≤ L)
    (hG : ContractiveGraph G L) (x : V) :
    ∃ y : E, ∀ p ∈ G, ‖y-p.2‖ ≤ L*‖x-p.1‖ := by
  classical
  by_cases hne : G.Nonempty
  · obtain ⟨p₀,h₀⟩ := hne
    let B (s : Finset G) : Set E :=
      closedBall p₀.2 (L * ‖x-p₀.1‖) ∩ ⋂ p : {p // p ∈ s},
        closedBall p.val.val.2 (L * ‖x-p.val.val.1‖)
    have bd : Directed (· ⊇ ·) B := by
      intro s t
      refine ⟨s∪t, ?_, ?_⟩ <;> intro y hy <;> refine ⟨hy.1, mem_iInter.mpr (fun p => ?_)⟩
      · exact (mem_iInter.mp hy.2) ⟨p.val,Finset.mem_union_left _ p.property⟩
      · exact (mem_iInter.mp hy.2) ⟨p.val,Finset.mem_union_right _ p.property⟩
    have bcl (s : Finset G) : IsClosed (B s) := isClosed_closedBall.inter (isClosed_iInter (fun _ => isClosed_closedBall))
    have bc (s : Finset G) : IsCompact (B s) :=
      (isCompact_closedBall _ _).inter_right (isClosed_iInter (fun _ => isClosed_closedBall))
    have bn (s : Finset G) : (B s).Nonempty := by
      let q : Option {p : G // p ∈ s} → V × E := fun o => o.elim p₀ (fun p => p.val.val)
      have hq (i : Option {p : G // p ∈ s}) : q i ∈ G := by
        cases i with | none => exact h₀ | some p => exact p.val.property
      obtain ⟨y,hy⟩ := finite_one_point_extension (fun i => (q i).1) (fun i => (q i).2)
        x L hL (fun i j => hG _ (hq i) _ (hq j))
      refine ⟨y, ?_, ?_⟩
      · simpa [Metric.mem_closedBall,dist_eq_norm,q] using hy none
      · apply mem_iInter.mpr
        intro p
        simpa [Metric.mem_closedBall,dist_eq_norm,q] using hy (some p)
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B bd bn bc bcl
    refine ⟨y,fun p hp => ?_⟩
    have h := ((mem_iInter.mp hy) ({⟨p,hp⟩} : Finset G)).2
    have hh := mem_iInter.mp h ⟨⟨p,hp⟩,Finset.mem_singleton_self _⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using hh
  · exact ⟨0,fun p hp => False.elim (hne ⟨p,hp⟩)⟩

theorem kirszbraun_on_hilbert_proper (s : Set V) (f : V → E) (L : NNReal)
    (hf : LipschitzOnWith L f s) :
    ∃ g : V → E, LipschitzWith L g ∧ Set.EqOn g f s := by
  classical
  let A := { p : V × E | p.1 ∈ s ∧ f p.1 = p.2 }
  let P := { G : Set (V × E) | A ⊆ G ∧ ContractiveGraph G L }
  have hA : A ∈ P := by
    refine ⟨Set.Subset.rfl,?_⟩
    intro p hp q hq
    rw [← hp.2,← hq.2,← dist_eq_norm,← dist_eq_norm]
    exact hf.dist_le_mul p.1 hp.1 q.1 hq.1
  have hub : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ g ∈ c, g ⊆ ub := by
    intro c hc hchain hcn
    refine ⟨⋃₀ c, ⟨?_,?_⟩, fun _ h => Set.subset_sUnion_of_mem h⟩
    · obtain ⟨g,hg⟩ := hcn
      exact (hc hg).1.trans (Set.subset_sUnion_of_mem hg)
    · intro p hp q hq
      obtain ⟨G,hG,hp⟩ := Set.mem_sUnion.mp hp
      obtain ⟨H,hH,hq⟩ := Set.mem_sUnion.mp hq
      rcases hchain.total hG hH with h | h
      · exact (hc hH).2 p (h hp) q hq
      · exact (hc hG).2 p hp q (h hq)

  obtain ⟨G,hAG,hmax⟩ := zorn_subset_nonempty P hub A hA
  have hG := hmax.prop.2
  have hall (x : V) : ∃ y : E, (x,y) ∈ G := by
    obtain ⟨y,hy⟩ := graph_one_point G L (show 0 ≤ (L:ℝ) from L.2) hG x
    have hins : insert (x,y) G ∈ P := by
      refine ⟨fun p hp => Or.inr (hAG hp),?_⟩
      intro p hp q hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · simp
      · exact hy q hq
      · simpa [norm_sub_rev p.2 y,norm_sub_rev p.1 x] using hy p hp
      · exact hG p hp q hq
    have hback := hmax.le_of_ge hins (Set.subset_insert _ _)
    exact ⟨y, hback (Set.mem_insert _ _)⟩
  choose g hg using hall
  refine ⟨g,LipschitzWith.of_dist_le_mul (fun p q => ?_),fun p hp => ?_⟩
  · simpa only [dist_eq_norm] using hG (p,g p) (hg p) (q,g q) (hg q)
  · have hp' : (p,f p) ∈ G := hAG ⟨hp,rfl⟩
    have hh := hG (p,g p) (hg p) (p,f p) hp'
    change ‖g p - f p‖ ≤ (L:ℝ) * ‖p-p‖ at hh
    simp only [sub_self,norm_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))


end Global
#print axioms kirszbraun_on_hilbert_proper
#print axioms variance_decomp
#print axioms exists_barycentric_minimax
#print axioms finite_one_point_extension
end RKExactExtension
open scoped Convolution ContDiff NNReal
open MeasureTheory ContinuousLinearMap Metric Filter
namespace RKExactExtension
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_lipschitz_approx (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → E) (L : ℝ≥0) (hf : LipschitzWith L f)
    (ε : ℝ) (hε : 0 < ε) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    ∃ g : V → E, ContDiff ℝ ∞ g ∧ LipschitzWith L g ∧
      (∀ x, dist (g x) (f x) ≤ (L:ℝ)*ε) ∧ (∀ x, ‖g x‖ ≤ B) := by
  let φ : ContDiffBump (0 : V) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  let g : V → E := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hcont := hf.continuous
  have hloc : LocallyIntegrable f μ := hcont.locallyIntegrable
  have hcs : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have hi (x : V) : Integrable (fun t => φ.normed μ t • f (x-t)) μ :=
    (hcs.continuous.smul (hcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right
  have hg (x : V) : g x = ∫ t, φ.normed μ t • f (x-t) ∂μ := rfl
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hloc,?_ ,?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,hg,hg,← integral_sub (hi x) (hi y)]
    calc
      _ ≤ ∫ t, φ.normed μ t * ((L:ℝ)*dist x y) ∂μ := by
        apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        apply Eventually.of_forall
        intro t
        rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed t)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        rw [← dist_eq_norm,← dist_sub_right x y t]
        exact hf.dist_le_mul _ _
      _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]
  · intro x
    apply φ.dist_normed_convolution_le hcont.aestronglyMeasurable
    intro y hy
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_of_lt hy) L.2)
  · intro x
    rw [hg]
    calc
      _ ≤ ∫ t, φ.normed μ t * B ∂μ := by
        apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        apply Eventually.of_forall
        intro t
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hB _) (φ.nonneg_normed t)
      _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]
#print axioms smooth_lipschitz_approx
end RKExactExtension
open scoped InnerProductSpace NNReal
open Set Metric
namespace RKExactExtension
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

theorem exists_bounded_nonexpansive_retraction (R : ℝ) (hR : 0 ≤ R) :
    ∃ p : E → E, LipschitzWith 1 p ∧ (∀ x, ‖p x‖ ≤ R) ∧
      ∀ x : E, ‖x‖ ≤ R → p x = x := by
  let K : Set E := closedBall 0 R
  have hK : Convex ℝ K := convex_closedBall _ _
  have hKn : K.Nonempty := ⟨0, mem_closedBall_self hR⟩
  have hKc : IsComplete K := (isCompact_closedBall _ _).isComplete
  have H (x : E) : ∃ y ∈ K, ‖x-y‖ = ⨅ w : K, ‖x-(w:E)‖ :=
    exists_norm_eq_iInf_of_complete_convex hKn hKc hK x
  choose p hp hpi using H
  have hf (x : E) := (norm_eq_iInf_iff_real_inner_le_zero hK (hp x)).mp (hpi x)
  refine ⟨p, ?_, fun x => ?_, fun x hx => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    let d := p x-p y
    have hx := hf x (p y) (hp y)
    have hy := hf y (p x) (hp x)
    have h₁ : 0 ≤ ⟪x-p x,d⟫_ℝ := by
      rw [show p y-p x = -d by dsimp [d]; abel,inner_neg_right] at hx
      linarith
    have h₂ : ⟪y-p y,d⟫_ℝ ≤ 0 := hy
    have hsum : ⟪x-y,d⟫_ℝ = ⟪x-p x,d⟫_ℝ - ⟪y-p y,d⟫_ℝ+‖d‖^2 := by
      rw [show x-y = (x-p x)-(y-p y)+d by dsimp [d]; abel,inner_add_left, inner_sub_left,
        real_inner_self_eq_norm_sq]
    have hc : ⟪x-y,d⟫_ℝ ≤ ‖x-y‖*‖d‖ := real_inner_le_norm _ _
    change ‖d‖ ≤ ‖x-y‖
    by_cases hz : d=0
    · simp [hz]
    · have hn : 0 < ‖d‖ := norm_pos_iff.mpr hz
      have hs : ‖d‖*‖d‖ ≤ ‖x-y‖*‖d‖ := by nlinarith
      exact le_of_mul_le_mul_right hs hn
  · simpa [K,mem_closedBall,dist_eq_norm] using hp x
  · have hh : x ∈ K := by simpa [K,mem_closedBall,dist_eq_norm] using hx
    have hz := hf x x hh
    rw [real_inner_self_eq_norm_sq] at hz
    have : ‖x-p x‖ = 0 := by nlinarith [norm_nonneg (x-p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
#print axioms exists_bounded_nonexpansive_retraction
end RKExactExtension
open scoped InnerProductSpace ContDiff NNReal Topology
open Set Metric ContinuousLinearMap
namespace RKExactExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_contDiff_lipschitz (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  have hd : Continuous (fun x => ‖fderiv ℝ f x‖₊) :=
    (hf.continuous_fderiv (by simp)).nnnorm
  obtain ⟨K,hK⟩ := ((show IsCompact (tsupport f) from hk).image hd).bddAbove
  refine ⟨K,lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) (fun x => ?_)⟩
  by_cases hx : x ∈ tsupport f
  · exact hK ⟨x,hx,rfl⟩
  · rw [fderiv_of_notMem_tsupport ℝ hx,nnnorm_zero]
    exact zero_le _

section Radial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
noncomputable section

def sampleProjection (u : H) (x : H) : H →L[ℝ] H :=
  let φ : ContDiffBump u := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let ψ : ContDiffBump (0:H) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  φ x • (ContinuousLinearMap.id ℝ H -
    (‖x‖^2 + ψ x)⁻¹ • ((innerSL ℝ x).smulRight x))

theorem sampleProjection_structure (u : H) (hu : ‖u‖ = 1) :
    ContDiff ℝ ∞ (sampleProjection u) ∧ HasCompactSupport (sampleProjection u) ∧
      (∀ x, ‖sampleProjection u x‖ ≤ 1) ∧
      (∀ x q, ⟪x,sampleProjection u x q⟫_ℝ = 0) ∧
      (∀ x, dist x u ≤ 1/4 → ∀ q,
        sampleProjection u x q = q-(⟪x,q⟫_ℝ/‖x‖^2) • x) := by
  let φ : ContDiffBump u := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let ψ : ContDiffBump (0:H) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let d (x : H) := ‖x‖^2 + ψ x
  have hd (x : H) : 0 < d x := by
    by_cases hx : x = 0
    · subst x
      have he := ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [d,he]
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt (norm_pos_iff.mpr hx))) ψ.nonneg
  have hf (x : H) : sampleProjection u x = φ x • (ContinuousLinearMap.id ℝ H -
      (d x)⁻¹ • ((innerSL ℝ x).smulRight x)) := rfl
  have hψ (x : H) (hh : dist x u < 1/2) : ψ x = 0 := by
    apply ψ.zero_of_le_dist
    have hc := dist_triangle u x (0:H)
    rw [dist_zero_right,hu,dist_comm u x] at hc
    change (1:ℝ)/4 ≤ dist x 0
    linarith
  have hφ (x : H) (hh : ¬dist x u < 1/2) : φ x = 0 :=
    φ.zero_of_le_dist (le_of_not_gt hh)
  have ha (x : H) (hh : dist x u < 1/2) (q : H) :
      sampleProjection u x q = φ x • (q-(⟪x,q⟫_ℝ/‖x‖^2) • x) := by
    rw [hf]
    simp [d,hψ x hh,div_eq_inv_mul,smul_smul]
  have horth (x q : H) (hx : x≠0) :
      ⟪x,q - (⟪x,q⟫_ℝ/‖x‖^2) • x⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt (norm_pos_iff.mpr hx)]
    ring
  have hxnonzero (x : H) (hh : dist x u < 1/2) : x≠0 := by
    rintro rfl
    norm_num [dist_comm (0:H) u,hu] at hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hdC : ContDiff ℝ ∞ d := (contDiff_norm_sq ℝ).add ψ.contDiff
    have hm : ContDiff ℝ ∞ (fun x : H => (innerSL ℝ x).smulRight x) := by
      change ContDiff ℝ ∞ (fun x : H => smulRightL ℝ H H (innerSL ℝ x) x)
      exact (smulRightL ℝ H H).isBoundedBilinearMap.contDiff.comp
        (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).contDiff).prodMk contDiff_id)
    have he : sampleProjection u = (fun x => φ x • (ContinuousLinearMap.id ℝ H -
      (d x)⁻¹ • ((innerSL ℝ x).smulRight x))) := funext hf
    rw [he]
    exact φ.contDiff.smul (contDiff_const.sub ((hdC.inv (fun x => ne_of_gt (hd x))).smul hm))
  · have he : sampleProjection u = (fun x => φ x • (ContinuousLinearMap.id ℝ H -
      (d x)⁻¹ • ((innerSL ℝ x).smulRight x))) := funext hf
    rw [he]
    exact φ.hasCompactSupport.smul_right
  · intro x
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    by_cases hh : dist x u < 1/2
    · rw [ha x hh q,norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg,one_mul]
      have hde := horth x q (hxnonzero x hh)
      let w := q-(⟪x,q⟫_ℝ/‖x‖^2) • x
      have hdec : q = w + (⟪x,q⟫_ℝ/‖x‖^2) • x := by simp [w]
      have ho : ⟪w,(⟪x,q⟫_ℝ/‖x‖^2) • x⟫_ℝ = 0 := by
        rw [real_inner_smul_right,real_inner_comm x w]
        exact mul_eq_zero.mpr (Or.inr hde)
      have hsq : ‖q‖^2 = ‖w‖^2 + ‖(⟪x,q⟫_ℝ/‖x‖^2) • x‖^2 := by
        conv_lhs => rw [hdec]
        rw [norm_add_sq_real,ho]; ring
      have hle : ‖w‖ ≤ ‖q‖ := by nlinarith [norm_nonneg w,norm_nonneg q]
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg w)).trans (by simpa using hle)
    · rw [hf,hφ x hh,zero_smul]; simp
  · intro x q
    by_cases hh : dist x u < 1/2
    · rw [ha x hh q,real_inner_smul_right,horth x q (hxnonzero x hh),mul_zero]
    · rw [hf,hφ x hh,zero_smul]; simp
  · intro x hx q
    rw [ha x (by linarith : dist x u < 1/2) q,
      φ.one_of_mem_closedBall hx,one_smul]

#print axioms compact_contDiff_lipschitz
#print axioms sampleProjection_structure
end
end Radial
end RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff NNReal Topology
open Set Metric
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
noncomputable section

theorem radial_bump_lipschitz (χ : H → ℝ) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hs : ∀ x, χ x ≠ 0 → ‖x‖ ≤ R)
    (hlip : ∀ x y, |χ x-χ y| ≤ C*‖x-y‖) (x y : H) :
    ‖χ x • x-χ y • y‖ ≤ (1+R*C)*‖x-y‖ := by
  have help (a b : H) (ha : χ a ≠ 0) :
      ‖χ a • a-χ b • b‖ ≤ (1+R*C)*‖a-b‖ := by
    calc
      _ = ‖(χ a-χ b) • a + χ b • (a-b)‖ := by
        congr 1
        rw [sub_smul,smul_sub]
        abel
      _ ≤ ‖(χ a-χ b) • a‖ + ‖χ b • (a-b)‖ := norm_add_le _ _
      _ = |χ a-χ b| *‖a‖ + χ b * ‖a-b‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h0 b)]
      _ ≤ C*‖a-b‖*R + 1*‖a-b‖ := add_le_add
        (mul_le_mul (hlip a b) (hs a ha) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (h1 b) (norm_nonneg _))
      _ = _ := by ring
  by_cases hx : χ x = 0
  · by_cases hy : χ y = 0
    · simp [hx,hy]
      positivity
    · simpa only [norm_sub_rev (χ y • y) (χ x • x), norm_sub_rev y x] using help y x hy
  · exact help x y hx

def bumpAtScale (ψ : ContDiffBump (0 : H)) (r : ℝ) (p x : H) :=
  ψ (r⁻¹ • (x-p))

theorem scaled_radial_data
    {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → H) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ψ : ContDiffBump (0 : H)) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R)
    (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j)) :
    ∃ b : H → H, ContDiff ℝ ∞ b ∧ (∀ x, ⟪x,b x⟫_ℝ ≤ 0) ∧
      (∀ i, b (p i) = -(a i • p i)) ∧
      ∀ x y, ‖b x-b y‖ ≤ ((∑ i,a i)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  let χ (i : I) := bumpAtScale ψ r (p i)
  have h0 (i : I) (x : H) : 0 ≤ χ i x := ψ.nonneg
  have h1 (i : I) (x : H) : χ i x ≤ 1 := ψ.le_one
  have hC : 0 ≤ (K:ℝ)/r := div_nonneg K.2 (le_of_lt hr)
  have hb (i : I) (x : H) (hx : χ i x ≠ 0) : ‖x‖ ≤ R := by
    have he : ‖r⁻¹ • (x-p i)‖ < 1 := by
      have hsu : r⁻¹ • (x-p i) ∈ Function.support ψ := hx
      rwa [ψ.support_eq,hOut,mem_ball,dist_zero_right] at hsu
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at he
    have hn : ‖x-p i‖ < r := by
      rw [← div_eq_inv_mul,div_lt_iff₀ hr,one_mul] at he
      exact he
    have ht := norm_add_le (x-p i) (p i)
    rw [sub_add_cancel] at ht
    linarith [hball i]
  have hl (i : I) (x y : H) : |χ i x-χ i y| ≤ (K:ℝ)/r*‖x-y‖ := by
    have hh := hψ.dist_le_mul (r⁻¹ • (x-p i)) (r⁻¹ • (y-p i))
    change |χ i x-χ i y| ≤ _ 
    rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hh
    calc
      _ ≤ (K:ℝ)*(r⁻¹*‖x-y‖) := hh
      _ = _ := by ring
  let b (x : H) := -(∑ i, (a i * χ i x) • x)
  refine ⟨b,?_, ?_, ?_, ?_⟩
  · have hs (i : I) : ContDiff ℝ ∞ (χ i) :=
      ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
    exact (ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
      (contDiff_const.mul (hs i)).smul contDiff_id)).neg
  · intro x
    dsimp [b]
    rw [inner_neg_right,inner_sum,neg_nonpos]
    apply Finset.sum_nonneg
    intro i _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (ha i) (h0 i x)) (sq_nonneg _)
  · intro i
    dsimp [b]
    congr 1
    rw [Finset.sum_eq_single i]
    · have hh : χ i (p i) = 1 := by
        dsimp [χ,bumpAtScale]
        rw [sub_self,smul_zero]
        exact ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [hh]
    · intro j _ hji
      have hh : χ j (p i) = 0 := by
        apply ψ.zero_of_le_dist
        rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          ← div_eq_inv_mul,le_div_iff₀ hr,one_mul,← dist_eq_norm]
        exact hsep i j hji.symm
      simp [hh]
    · simp
  · intro x y
    have he : b x-b y = -(∑ i, a i • (χ i x • x-χ i y • y)) := by
      dsimp [b]
      simp_rw [smul_sub,Finset.sum_sub_distrib,← mul_smul]
      abel
    rw [he,norm_neg]
    calc
      _ ≤ ∑ i, ‖a i • (χ i x • x - χ i y • y)‖ := norm_sum_le _ _
      _ ≤ ∑ i, a i*((1+R*((K:ℝ)/r))*‖x-y‖) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)]
        exact mul_le_mul_of_nonneg_left (radial_bump_lipschitz _ _ _ hC hR (h0 i) (h1 i) (hb i) (hl i) x y) (ha i)
      _ = _ := by rw [← Finset.sum_mul]; ring
#print axioms scaled_radial_data
end
end RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
noncomputable section

theorem smooth_semibounded_slice
    {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (C : ℝ≥0) (hC : LipschitzWith C (sampleProjection u))
    (p q : I → H) (L : ℝ≥0) (B r R ε : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i, ‖g (p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ x y, ‖g x-g y‖ ≤
        ((L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  classical
  let T := sampleProjection u
  obtain ⟨hTc,_,hTnorm,hTorth,hTsample⟩ := sampleProjection_structure u hu
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hn
    have hh := hsep i j hn
    rw [hij, dist_self] at hh
    linarith
  let s := Set.range p
  let f (x : H) := if h : x ∈ s then q (Classical.choose h) else 0
  have hfi (i : I) : f (p i) = q i := by
    have hm : p i ∈ s := mem_range_self _
    change (if h : p i ∈ s then q (Classical.choose h) else 0) = q i
    rw [dif_pos hm]
    congr 1
    exact hp (Classical.choose_spec hm)
  have fL : LipschitzOnWith L f s :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      simpa only [hfi] using hpair i j)
  obtain ⟨v,hv,hve⟩ := kirszbraun_on_hilbert_proper s f L fL
  obtain ⟨cl,hcl, hclnorm, hcle⟩ := exists_bounded_nonexpansive_retraction (E:=H) B hB
  let w := cl ∘ v
  have hw : LipschitzWith L w := by simpa [w,one_mul] using hcl.comp hv
  have hwi (i : I) : w (p i) = q i := by
    have hvi := hve (mem_range_self i)
    rw [hfi] at hvi
    simp [w,hvi,hcle _ (hqnorm i)]
  obtain ⟨a,has,hal,hae,han⟩ := smooth_lipschitz_approx μ w L hw ε hε B (fun x => hclnorm _)
  let d (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have hdn (i : I) : 0 ≤ d i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  obtain ⟨b,hbs,hbo,hbe,hbl⟩ :=
    scaled_radial_data p d hdn ψ hOut K hψ r R hr hR hball hsep
  let g (x : H) := T x (a x) + b x
  refine ⟨g,hTc.clm_apply has |>.add hbs,?_,?_,?_⟩
  · intro x
    simp only [g,inner_add_right,T,hTorth,zero_add]
    exact hbo x
  · intro i
    have heq : T (p i) (q i) + b (p i) = q i := by
      rw [hTsample _ (hnear i),hbe i]
      simp only [d,neg_div,neg_smul]
      abel
    have hde : g (p i)-q i = T (p i) (a (p i)-q i) := by
      rw [map_sub]
      calc
        _ = T (p i) (a (p i)) + b (p i) - (T (p i) (q i) + b (p i)) := by rw [heq]
        _ = _ := by abel
    have he := hae (p i)
    rw [hwi i,dist_eq_norm] at he
    rw [hde]
    exact ((T (p i)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hTnorm _) (norm_nonneg _)).trans (by simpa using he))
  · intro x y
    have hh : g x-g y = T x (a x-a y) + (T x-T y) (a y) + (b x-b y) := by
      dsimp [g]
      simp only [map_sub,ContinuousLinearMap.sub_apply]
      abel
    have e₁ : ‖T x (a x-a y)‖ ≤ (L:ℝ)*‖x-y‖ := by
      refine ((T x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg _)).trans ?_)
      simpa [dist_eq_norm] using hal.dist_le_mul x y
    have e₂ : ‖(T x-T y) (a y)‖ ≤ (C:ℝ)*B*‖x-y‖ := by
      have ht : ‖T x-T y‖ ≤ (C:ℝ)*‖x-y‖ := by simpa [T,dist_eq_norm] using hC.dist_le_mul x y
      exact ((T x-T y).le_opNorm _).trans
        ((mul_le_mul ht (han y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    rw [hh]
    calc
      _ ≤ ‖T x (a x-a y)‖ + ‖(T x-T y) (a y)‖ + ‖b x-b y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := by nlinarith [hbl x y]
#print axioms smooth_semibounded_slice
end
end RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff
open Set Metric
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_separation_radius {I X : Type*} [Fintype I] [MetricSpace X]
    (p : I → X) (hp : Function.Injective p) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 2*r ≤ dist (p i) (p j) := by
  classical
  let S : Finset ℝ := ((Finset.univ : Finset (I×I)).filter (fun e => e.1≠e.2)).image
    (fun e => dist (p e.1) (p e.2))
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hm : 0 < m := by
      have hn := S.min'_mem hs
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hn
      change 0 < S.min' hs
      rw [← heq]
      exact dist_pos.mpr (hp.ne ((Finset.mem_filter.mp he).2))
    refine ⟨m/2,by positivity,fun i j hij => ?_⟩
    have hi : dist (p i) (p j) ∈ S :=
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩
    linarith [S.min'_le _ hi]
  · refine ⟨1,zero_lt_one,fun i j hij => ?_⟩
    exact (hs ⟨dist (p i) (p j),
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩⟩).elim

theorem smooth_time_gluing {I : Type*} [Fintype I] (τ : I → ℝ) (ht : Function.Injective τ)
    (v : I → H → H) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ i x y, ‖v i x - v i y‖ ≤ L*‖x-y‖)
    (hsem : ∀ i x, ⟪x,v i x⟫_ℝ ≤ 0) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧
      (∀ i x, f (τ i,x) = v i x) ∧
      (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧
      ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ L*‖x-y‖ := by
  classical
  obtain ⟨r,hr,hsep⟩ := exists_separation_radius τ ht
  let ψ (i : I) : ContDiffBump (τ i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (z : ℝ × H) := ∑ i, ψ i z.1 • v i z.2
  have hh (s : ℝ) (i j : I) (hi : ψ i s ≠ 0) (hj : ψ j s ≠ 0) : i=j := by
    by_contra hn
    have h1 : dist s (τ i) < r := by
      have hh : s ∈ Function.support (ψ i) := hi
      rwa [(ψ i).support_eq,mem_ball] at hh
    have h2 : dist s (τ j) < r := by
      have hh : s ∈ Function.support (ψ j) := hj
      rwa [(ψ j).support_eq,mem_ball] at hh
    have htr := dist_triangle (τ i) s (τ j)
    rw [dist_comm (τ i) s] at htr
    linarith [hsep i j hn]
  refine ⟨f,ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
    ((ψ i).contDiff.comp contDiff_fst).smul ((hv i).comp contDiff_snd)),?_,?_,?_⟩
  · intro i x
    have hone : ψ i (τ i) = 1 :=
      (ψ i).one_of_mem_closedBall (mem_closedBall_self ((ψ i).rIn_pos.le))
    dsimp [f]
    rw [Finset.sum_eq_single i]
    · simp [hone]
    · intro j _ hji
      have hz : ψ j (τ i) = 0 := not_not.mp fun h =>
        hji (hh _ _ _ h (by rw [hone]; norm_num))
      simp [hz]
    · simp
  · intro t x
    dsimp [f]
    rw [inner_sum]
    apply Finset.sum_nonpos
    intro i _
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (ψ i).nonneg (hsem i x)
  · intro t x y
    by_cases h : ∃ i, ψ i t ≠ 0
    · obtain ⟨i,hi⟩ := h
      have hv1 (z : H) : f (t,z) = ψ i t • v i z := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hz : ψ j t = 0 := not_not.mp (fun h => hji (hh _ _ _ h hi))
          simp [hz]
        · simp
      rw [hv1 x,hv1 y,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ψ i).nonneg]
      exact (mul_le_mul_of_nonneg_left (hlip i x y) (ψ i).nonneg).trans
        (by simpa using mul_le_mul_of_nonneg_right (ψ i).le_one (mul_nonneg hL (norm_nonneg _)))
    · have hz (i : I) : ψ i t = 0 := by by_contra hi; exact h ⟨i,hi⟩
      simp [f,hz]
      positivity
#print axioms smooth_time_gluing
end RKExactExtension
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKExactExtension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
noncomputable section

theorem smooth_semibounded_time_samples
    {I : Type*} [Fintype I] (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (C : ℝ≥0) (hC : LipschitzWith C (sampleProjection u))
    (τ : I → ℝ) (p q : I → H) (L : ℝ≥0) (B r R ε Λ : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, τ i=τ j → i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, τ i=τ j → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧ (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧
      (∀ i, ‖f (τ i,p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ Λ*‖x-y‖ := by
  classical
  let T := Set.range τ
  letI : Fintype T := (Set.finite_range τ).fintype
  let cl (v : T) := {i : I // τ i=(v:ℝ)}
  let D (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have Dpos (i : I) : 0 ≤ D i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  have hfactor : 0 ≤ 1+R*(K:ℝ)/r := by positivity
  have hΛ0 : 0 ≤ Λ := (add_nonneg (add_nonneg L.2 (mul_nonneg C.2 hB))
    (mul_nonneg (Finset.sum_nonneg (fun i _ => Dpos i)) hfactor)).trans hΛ
  have each (v : T) : ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i : cl v, ‖g (p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ x y, ‖g x-g y‖ ≤ Λ*‖x-y‖ := by
    obtain ⟨g,hgc,hgo,hga,hgl⟩ := smooth_semibounded_slice μ u hu C hC
      (fun i : cl v => p i) (fun i : cl v => q i) L B r R ε hB hr hR hε
      (fun i => hnear i) (fun i => hball i)
      (fun i j hij => hsep i j (i.property.trans j.property.symm) (fun he => hij (Subtype.ext he)))
      (fun i => hqnorm i) (fun i => hsem i)
      (fun i j => hpair i j (i.property.trans j.property.symm)) ψ hOut K hψ
    refine ⟨g,hgc,hgo,hga,fun x y => (hgl x y).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ hΛ
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ hfactor
    change (∑ i : {i : I // τ i=(v:ℝ)}, D i) ≤ ∑ i : I,D i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => τ i=(v:ℝ)) D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Dpos i)
  choose v hv hlo hdata hvL using each
  obtain ⟨g,hg,hgmatch,hgo,hgl⟩ := smooth_time_gluing (fun t : T => t.val) Subtype.val_injective v hv Λ hΛ0 hvL hlo
  refine ⟨g,hg,hgo,fun i => ?_,hgl⟩
  let t : T := ⟨τ i,Set.mem_range_self i⟩
  rw [hgmatch t]
  exact hdata t ⟨i,rfl⟩
#print axioms smooth_semibounded_time_samples
end
end RKExactExtension
namespace RKUniform
open scoped BigOperators InnerProductSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable section

def sensitivity (A : Tableau n) (h L : ℝ) (i : Fin n) : ℝ :=
  1 + L * |h| * ∑ j : Fin n, if _hj : j.val < i.val then |A.a i j| * sensitivity A h L j else 0
termination_by i.val

theorem sensitivity_nonneg (A : Tableau n) (h L : ℝ) (hL : 0 ≤ L) (i : Fin n) :
    0 ≤ sensitivity A h L i := by
  rw [sensitivity]
  apply add_nonneg zero_le_one
  refine mul_nonneg (mul_nonneg hL (abs_nonneg _)) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs with hj
  · exact mul_nonneg (abs_nonneg _) (sensitivity_nonneg A h L hL j)
  · exact le_rfl
termination_by i.val

theorem sensitivity_full (A : Tableau n) (h L : ℝ) (i : Fin n) :
    sensitivity A h L i = 1 + L * |h| * ∑ j, |A.a i j| * sensitivity A h L j := by
  conv_lhs => rw [sensitivity]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [A.explicit i j (Nat.le_of_not_gt hj),abs_zero,zero_mul]

theorem exact_stage_difference (A : Tableau n) (t h : ℝ) (u : E) (f g : ℝ → E → E) (i : Fin n) :
    stage A t h u g i-stage A t h u f i =
      h • ∑ j, A.a i j • (slope A t h u g j-slope A t h u f j) := by
  simp_rw [stage_full,smul_sub,Finset.sum_sub_distrib]
  rw [smul_sub]
  abel

theorem stage_response_norm (A : Tableau n) (t h : ℝ) (u : E) (f g : ℝ → E → E) (i : Fin n) :
    ‖stage A t h u g i-stage A t h u f i‖ ≤
      |h| * ∑ j, |A.a i j| * ‖slope A t h u g j-slope A t h u f j‖ := by
  rw [exact_stage_difference,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [norm_smul,Real.norm_eq_abs] using
    (norm_sum_le (Finset.univ : Finset (Fin n))
      (fun j => A.a i j • (slope A t h u g j-slope A t h u f j)))

theorem slope_perturbation (A : Tableau n) (t h L ε : ℝ) (u : E) (f g : ℝ → E → E)
    (hL : 0 ≤ L)
    (hlip : ∀ s (x y : E), ‖g s x-g s y‖ ≤ L*‖x-y‖)
    (hsample : ∀ i, ‖g (t+A.c i*h) (stage A t h u f i) - slope A t h u f i‖ ≤ ε)
    (i : Fin n) :
    ‖slope A t h u g i-slope A t h u f i‖ ≤ ε*sensitivity A h L i := by
  let s := t + A.c i*h
  let X := stage A t h u g i
  let Y := stage A t h u f i
  have hrestrict : ‖X-Y‖ ≤ |h| * (∑ j, |A.a i j| * (ε*sensitivity A h L j)) := by
    refine (stage_response_norm A t h u f g i).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j.val < i.val
    · exact mul_le_mul_of_nonneg_left (slope_perturbation A t h L ε u f g hL hlip hsample j) (abs_nonneg _)
    · rw [A.explicit i j (Nat.le_of_not_gt hj),abs_zero,zero_mul,zero_mul]
  calc
    _ = ‖g s X - g s Y + (g s Y - slope A t h u f i)‖ := by
      congr 1
      change g s X - slope A t h u f i = _
      abel
    _ ≤ ‖g s X - g s Y‖ + ‖g s Y - slope A t h u f i‖ := norm_add_le _ _
    _ ≤ L*‖X-Y‖ + ε := add_le_add (hlip s X Y) (hsample i)
    _ ≤ L*(|h| *(∑ j, |A.a i j| *(ε*sensitivity A h L j))) + ε :=
      add_le_add_right (mul_le_mul_of_nonneg_left hrestrict hL) _
    _ = _ := by
      rw [sensitivity_full]
      have he : (∑ j, |A.a i j| *(ε*sensitivity A h L j)) =
          ε * ∑ j, |A.a i j| *sensitivity A h L j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [he]
      ring
termination_by i.val

theorem step_perturbation (A : Tableau n) (t h L ε : ℝ) (u : E) (f g : ℝ → E → E)
    (hL : 0 ≤ L)
    (hlip : ∀ s (x y : E), ‖g s x-g s y‖ ≤ L*‖x-y‖)
    (hsample : ∀ i, ‖g (t+A.c i*h) (stage A t h u f i) - slope A t h u f i‖ ≤ ε) :
    ‖step A t h u g-step A t h u f‖ ≤ ε * (|h| * ∑ i, |A.b i| *sensitivity A h L i) := by
  have he : step A t h u g-step A t h u f =
      h • ∑ i, A.b i • (slope A t h u g i-slope A t h u f i) := by
    simp_rw [step,smul_sub,Finset.sum_sub_distrib]
    rw [smul_sub]
    abel
  rw [he,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |h| * ∑ i,|A.b i| *‖slope A t h u g i-slope A t h u f i‖ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [norm_smul,Real.norm_eq_abs] using (norm_sum_le Finset.univ
        (fun i => A.b i • (slope A t h u g i-slope A t h u f i)))
    _ ≤ |h| * ∑ i, |A.b i| *(ε*sensitivity A h L i) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (slope_perturbation A t h L ε u f g hL hlip hsample i) (abs_nonneg _)
    _ = _ := by
      have he : (∑ i, |A.b i| *(ε*sensitivity A h L i)) =
          ε * ∑ i, |A.b i| *sensitivity A h L i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [he]
      ring

theorem strict_growth_robust (A : Tableau n) (t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hL : 0 ≤ L) (hgrowth : ‖u‖ < ‖step A t h u f‖) :
    ∃ ε > 0, ∀ (g : ℝ → E → E),
      (∀ s (x y : E), ‖g s x-g s y‖ ≤ L*‖x-y‖) →
      (∀ i, ‖g (t+A.c i*h) (stage A t h u f i) - slope A t h u f i‖ ≤ ε) →
      ‖u‖ < ‖step A t h u g‖ := by
  let C : ℝ := |h| * ∑ i, |A.b i| *sensitivity A h L i
  have hC : 0 ≤ C :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sensitivity_nonneg A h L hL i))
  let gap := ‖step A t h u f‖-‖u‖
  have hp : 0 < gap := sub_pos.mpr hgrowth
  let ε := gap/(2*(1+C))
  have he : 0 < ε := div_pos hp (by linarith)
  have her : ε*C < gap := by
    have hh : ε*(2*(1+C)) = gap := by dsimp [ε]; field_simp
    nlinarith
  refine ⟨ε,he,fun g hlip hsample => ?_⟩
  have hb : ‖step A t h u g-step A t h u f‖ ≤ ε*C :=
    step_perturbation A t h L ε u f g hL hlip hsample
  have hn := norm_sub_rev (step A t h u g) (step A t h u f)
  have ht := norm_add_le (step A t h u f-step A t h u g) (step A t h u g)
  rw [sub_add_cancel,← hn] at ht
  dsimp [gap] at her
  linarith
#print axioms slope_perturbation
#print axioms strict_growth_robust
end
end RKUniform
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKUniform
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
noncomputable section

theorem slope_of_identified_samples
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H) (f : ℝ → H → H)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hf : ∀ i, f (t+A.c i*h) (p i)=q i) (i : Fin n) :
    slope A t h u f i = q i := by
  unfold slope
  have hsi : stage A t h u f i = p i := by
    rw [stage_full,hstage i]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val
    · rw [slope_of_identified_samples A t h u p q f hstage hf j]
    · rw [A.explicit i j (Nat.le_of_not_gt hj),zero_smul,zero_smul]
  rw [hsi,hf]
termination_by i.val

theorem actual_witness_from_samples
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H)
    (r : ℝ) (hr : 0 < r)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hsep : ∀ i j, t+A.c i*h=t+A.c j*h → i≠j → r ≤ dist (p i) (p j)) :
    ∃ f : ℝ → H → H, (∀ i, slope A t h u f i = q i) ∧
      (∀ i, stage A t h u f i = p i) ∧ step A t h u f = u+h • ∑ j,A.b j • q j := by
  classical
  let τ (i : Fin n) := t+A.c i*h
  let f s x := if he : ∃ i, τ i=s ∧ p i=x then q (Classical.choose he) else 0
  have hf (i : Fin n) : f (τ i) (p i) = q i := by
    have he : ∃ j, τ j=τ i ∧ p j=p i := ⟨i,rfl,rfl⟩
    change (if he' : ∃ j, τ j=τ i ∧ p j=p i then q (Classical.choose he') else 0) = q i
    rw [dif_pos he]
    congr 1
    by_contra hn
    have h := hsep (Classical.choose he) i (Classical.choose_spec he).1 hn
    rw [(Classical.choose_spec he).2,dist_self] at h
    linarith
  have all := slope_of_identified_samples A t h u p q f hstage hf
  refine ⟨f,all,fun i => ?_,?_⟩
  · rw [stage_full,hstage i]
    simp_rw [all]
  · simp [step,all]

theorem smooth_fixed_step_growth_from_finite_samples
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H) (hu : ‖u‖ = 1)
    (C : ℝ≥0) (hC : LipschitzWith C (RKExactExtension.sampleProjection u))
    (L : ℝ≥0) (B r R Λ : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 ≤ R)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, t+A.c i*h=t+A.c j*h → i≠j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, t+A.c i*h=t+A.c j*h → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hgrowth : ‖u‖ < ‖u+h • ∑ j,A.b j • q j‖) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧ (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
       (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ Λ*‖x-y‖) ∧
       ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  obtain ⟨f,hf,hY,hstep⟩ := actual_witness_from_samples A t h u p q r hr hstage hsep
  have hΛ0 : 0 ≤ Λ := by
    refine le_trans ?_ hΛ
    apply add_nonneg (by positivity)
    apply mul_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun i _ => div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _))
  have hgf : ‖u‖ < ‖step A t h u f‖ := hstep.symm ▸ hgrowth
  obtain ⟨ε₀,hε₀,hrobust⟩ := strict_growth_robust A t h Λ u f hΛ0 hgf
  let ε := ε₀/(1+(L:ℝ))
  have hε : 0 < ε := div_pos hε₀ (by positivity)
  have hεle : (L:ℝ)*ε ≤ ε₀ := by
    have he : ε * (1+(L:ℝ)) = ε₀ := by dsimp [ε]; field_simp
    nlinarith
  obtain ⟨g,hgs,hgo,hdata,hgl⟩ :=
    RKExactExtension.smooth_semibounded_time_samples μ u hu C hC (fun i => t+A.c i*h)
      p q L B r R ε Λ hB hr hR hε hnear hball hsep hqnorm hsem hpair ψ hOut K hψ hΛ
  refine ⟨g,hgs,hgo,hgl,hrobust (fun s x => g (s,x)) hgl (fun i => ?_)⟩
  rw [hY i,hf i]
  exact (hdata i).trans hεle
#print axioms smooth_fixed_step_growth_from_finite_samples
end
end RKUniform