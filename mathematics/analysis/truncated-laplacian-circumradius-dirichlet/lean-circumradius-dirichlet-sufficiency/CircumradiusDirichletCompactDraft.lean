import CircumradiusDirichletExhaustionDraft
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Ultrafilter

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem bounded_pointwise_cluster (U : ℕ→E→ℝ) (hU : ∀ n x, U n x∈Icc (0:ℝ) 1) :
    ∃ (L : Filter ℕ) (u : E→ℝ), L.NeBot ∧ L≤atTop ∧ (∀ x,u x∈Icc (0:ℝ) 1) ∧
      ∀ x, Tendsto (fun n=>U n x) L (𝓝 (u x)) := by
  let K : Set (E→ℝ) := {u | ∀ x,u x∈Icc (0:ℝ) 1}
  have hK : IsCompact K := isCompact_pi_infinite (fun _=>isCompact_Icc)
  have hmap : Filter.map U atTop ≤ 𝓟 K := le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hU))
  obtain ⟨u,hu,hcl⟩ := hK.exists_clusterPt hmap
  obtain ⟨L,hLT,hT⟩ := mapClusterPt_iff_ultrafilter.mp (show MapClusterPt u atTop U from hcl)
  exact ⟨L,u,inferInstance,hLT,hu,tendsto_pi_nhds.mp hT⟩

set_option maxHeartbeats 1100000 in
theorem uniform_compact_limit_of_eventual_local_lipschitz {ι : Type*} (L : Filter ι) [L.NeBot]
    (Ω : Set E) (U : ι→E→ℝ) (u : E→ℝ)
    (hlim : ∀ x∈Ω, Tendsto (fun i=>U i x) L (𝓝 (u x)))
    (hloc : ∀ x∈Ω, ∃ r : ℝ, ∃ C : ℝ≥0, 0<r ∧ ball x r⊆Ω ∧
      ∀ᶠ i in L, LipschitzOnWith C (U i) (ball x r)) :
    ContinuousOn u Ω ∧ ∀ K : Set E, IsCompact K → K⊆Ω → TendstoUniformlyOn U u L K := by
  classical
  have hLip (x : E) (hx : x∈Ω) : ∃ r : ℝ, ∃ C : ℝ≥0, 0<r ∧ ball x r⊆Ω ∧
      LipschitzOnWith C u (ball x r) ∧ (∀ᶠ i in L, LipschitzOnWith C (U i) (ball x r)) := by
    obtain ⟨r,C,hr,hsub,hLp⟩ := hloc x hx
    refine ⟨r,C,hr,hsub,LipschitzOnWith.of_dist_le_mul (fun y hy z hz=>?_ ),hLp⟩
    exact le_of_tendsto ((hlim y (hsub hy)).dist (hlim z (hsub hz))) (hLp.mono fun i hi=>hi.dist_le_mul y hy z hz)
  refine ⟨?_ ,?_⟩
  · intro x hx
    obtain ⟨r,C,hr,hsub,hl,hE⟩ := hLip x hx
    exact (hl.continuousOn x (mem_ball_self hr)).continuousAt (ball_mem_nhds x hr) |>.continuousWithinAt
  · intro K hK hKΩ
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    choose r C hr hsub hLu hLU using (fun x : K=>hLip x (hKΩ x.2))
    let s := fun x : K=>min (r x) (ε/(4*((C x:ℝ)+1)))
    have hs (x : K) : 0<s x := lt_min (hr x) (by positivity)
    have hsR (x : K) : s x≤r x := min_le_left _ _
    have hsB (x : K) : (C x:ℝ)*s x≤ε/4 := by
      have hc : 0≤(C x:ℝ) := (C x).coe_nonneg
      calc
        _ ≤ (C x:ℝ)*(ε/(4*((C x:ℝ)+1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc
        _ ≤ _ := by
          apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
          field_simp [show (C x:ℝ)+1≠0 by positivity]
          nlinarith only [hε]
    have hCov : K⊆⋃ x : K,ball (x:E) (s x) := fun x hx=>
      mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hs ⟨x,hx⟩)⟩
    obtain ⟨T,hT⟩ := hK.elim_finite_subcover (fun x : K=>ball (x:E) (s x)) (fun _=>isOpen_ball) hCov
    have heach (x : K) : ∀ᶠ i in L, LipschitzOnWith (C x) (U i) (ball (x:E) (r x)) ∧
        dist (U i x) (u x)<ε/4 := (hLU x).and (Metric.tendsto_nhds.mp (hlim x (hKΩ x.2)) (ε/4) (by positivity))
    have hfin : ∀ᶠ i in L, ∀ x∈T, LipschitzOnWith (C x) (U i) (ball (x:E) (r x)) ∧
        dist (U i x) (u x)<ε/4 := by
      classical
      clear hT
      induction T using Finset.induction_on with
      | empty => exact .of_forall (by simp)
      | insert y S hy ih =>
        filter_upwards [heach y,ih] with i hY hS
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hY
        · exact hS t ht
    filter_upwards [hfin] with i hi
    intro x hx
    obtain ⟨y,hyT,hyx⟩ := mem_iUnion₂.mp (hT hx)
    have hyx' : x∈ball (y:E) (r y) := ball_subset_ball (hsR y) hyx
    have hyy : (y:E)∈ball (y:E) (r y) := mem_ball_self (hr y)
    have h1 := (hi y hyT).1.dist_le_mul x hyx' y hyy
    have h2 := (hi y hyT).2
    have h3 := (hLu y).dist_le_mul x hyx' y hyy
    have h4 : (C y:ℝ)*dist x y≤ε/4 :=
      (mul_le_mul_of_nonneg_left (show dist x y≤s y from hyx.le) (C y).coe_nonneg).trans (hsB y)
    have h5 := (dist_triangle (u x) (u y) (U i x)).trans
      (add_le_add_left (dist_triangle (u y) (U i y) (U i x)) _)
    rw [dist_comm (u y) (U i y),dist_comm (U i y) (U i x)] at h5
    linarith only [h1,h2,h3,h4,h5,hε]

theorem eventual_local_lipschitz_from_concavity (Ω : Set E) (hΩ : IsOpen Ω)
    (D : ℕ→Set E) (U : ℕ→E→ℝ) (hU : ∀ n x, U n x∈Icc (0:ℝ) 1)
    (hC : ∀ n, ConcaveOn ℝ (D n) (U n))
    (hD : ∀ K : Set E, IsCompact K → K⊆Ω → ∀ᶠ n in atTop,K⊆D n) :
    ∀ x∈Ω, ∃ r : ℝ, ∃ C : ℝ≥0, 0<r ∧ ball x r⊆Ω ∧
      ∀ᶠ n in atTop,LipschitzOnWith C (U n) (ball x r) := by
  intro x hx
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  let s := r/3
  have hs : 0<s := by dsimp [s]; positivity
  have hsR : closedBall x (2*s)⊆Ω := (closedBall_subset_ball (by dsimp [s]; linarith)).trans hrSub
  refine ⟨s,(2/s).toNNReal,hs,(ball_subset_ball (by dsimp [s]; linarith)).trans hrSub,?_⟩
  filter_upwards [hD (closedBall x (2*s)) (isCompact_closedBall _ _) hsR] with n hn
  have h := ((hC n).subset (ball_subset_closedBall.trans hn) (convex_ball _ _)).lipschitzOnWith_of_abs_le
    (M:=1) hs (fun y _=>abs_le.mpr ⟨(by linarith [(hU n y).1]),(hU n y).2⟩)
  simpa only [show 2*s-s=s by ring,mul_one] using h

#print axioms bounded_pointwise_cluster
#print axioms uniform_compact_limit_of_eventual_local_lipschitz
#print axioms eventual_local_lipschitz_from_concavity
end
end Circumradius
