import RobinLocalizedIntervalExtraction
import RobinLocalUniformCompact
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
theorem localized_local_compact (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (hJ:IsOpen J) (hConv:Convex ℝ J)
    (hS:∀ a b,a∈J→b∈J→∃ A:ℝ,4≤A ∧ ∀ᶠ n in atTop,Icc a b⊆localizedSublevel (K n) (β n) (hβ n) A) :
    ∃ (φ:ℕ→ℕ) (Q R F:ℝ→ℝ),StrictMono φ ∧
      (∀ a b,a∈J→b∈J→
        TendstoUniformlyOn (fun n=>localizedPotential (K (φ n)) (β (φ n)) (hβ (φ n))) Q atTop (Icc a b) ∧
        TendstoUniformlyOn (fun n=>localizedRoof (K (φ n)) (β (φ n)) (hβ (φ n))) R atTop (Icc a b) ∧
        TendstoUniformlyOn (fun n=>localizedFloor (K (φ n)) (β (φ n)) (hβ (φ n))) F atTop (Icc a b)) := by
  let f (n:ℕ):Fin 3→ℝ→ℝ:=
    ![localizedPotential (K n) (β n) (hβ n),localizedRoof (K n) (β n) (hβ n),localizedFloor (K n) (β n) (hβ n)]
  have hL (i:Fin 3) (a b:ℝ) (ha:a∈J) (hb:b∈J):∃ C:NNReal,∀ᶠ n in atTop,LipschitzOnWith C (f n i) (Icc a b) := by
    by_cases h:a≤b
    · obtain ⟨δ₁,hδ₁,hA⟩:=Metric.mem_nhds_iff.mp (hJ.mem_nhds ha)
      obtain ⟨δ₂,hδ₂,hB⟩:=Metric.mem_nhds_iff.mp (hJ.mem_nhds hb)
      let δ:=min δ₁ δ₂/2
      have hδ:0<δ:=by dsimp [δ];positivity
      have h1:a-δ∈J:=hA (by
        rw [mem_ball,Real.dist_eq,show a-δ-a= -δ by ring,abs_neg,abs_of_pos hδ]
        have H:=min_le_left δ₁ δ₂;dsimp [δ];linarith)
      have h2:b+δ∈J:=hB (by
        rw [mem_ball,Real.dist_eq,show b+δ-b=δ by ring,abs_of_pos hδ]
        have H:=min_le_right δ₁ δ₂;dsimp [δ];linarith)
      obtain ⟨A,hA4,hEv⟩:=hS (a-δ) (b+δ) h1 h2
      have hInterval:a-δ<b+δ:=by linarith
      have hEq:Icc (a-δ+δ) (b+δ-δ)=Icc a b:=by congr 1 <;> ring
      fin_cases i
      · refine ⟨(A/δ).toNNReal,hEv.mono fun n hn=>?_⟩
        have hSub:Icc (a-δ) (b+δ)⊆localizedProjection (K n) (β n) (hβ n):=fun x hx=>(hn hx).1
        have hp:ConvexOn ℝ (Icc (a-δ) (b+δ)) (localizedPotential (K n) (β n) (hβ n)):=
          (localized_potential_convex (K n) (hβ n)).subset hSub (convex_Icc _ _)
        have H:=convex_bounded_interval_trim hInterval hδ (by linarith : 0≤A) hp (fun t ht=>⟨
          mul_nonneg (sq_nonneg _) (aligned_potential_nonneg (K n) (hβ n) (hn ht).1),(hn ht).2⟩)
        rw [hEq] at H
        exact H
      · refine ⟨(1/δ).toNNReal,hEv.mono fun n hn=>?_⟩
        have H:=(localized_graph_trim_lip (K n) (hβ n) hInterval hδ (fun s hs=>(hn hs).1)).1
        rw [hEq] at H
        exact H
      · refine ⟨(1/δ).toNNReal,hEv.mono fun n hn=>?_⟩
        have H:=(localized_graph_trim_lip (K n) (hβ n) hInterval hδ (fun s hs=>(hn hs).1)).2
        rw [hEq] at H
        exact H
    · refine ⟨0,Eventually.of_forall fun n=>?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact False.elim (h (hx.1.trans hx.2))
  have hBound (i:Fin 3) (x:ℝ) (hx:x∈J):∃ C:ℝ,∀ᶠ n in atTop,|f n i x|≤C := by
    obtain ⟨A,hA,hEv⟩:=hS x x hx hx
    have hh:x∈Icc x x:=by simp
    fin_cases i
    · refine ⟨A,hEv.mono fun n hn=>?_⟩
      change |localizedPotential (K n) (β n) (hβ n) x|≤A
      have hp:0≤localizedPotential (K n) (β n) (hβ n) x:=mul_nonneg (sq_nonneg _) (aligned_potential_nonneg (K n) (hβ n) (hn hh).1)
      rw [abs_of_nonneg hp]
      exact (hn hh).2
    · refine ⟨1,hEv.mono fun n hn=>?_⟩
      have H:=(localized_graphs_on_interval (K n) (hβ n) (a:=x) (b:=x) (fun t ht=>(hn ht).1)).2.2 x hh
      change |localizedRoof (K n) (β n) (hβ n) x|≤1
      rw [abs_of_nonneg H.1];exact H.2.1
    · refine ⟨1,hEv.mono fun n hn=>?_⟩
      have H:=(localized_graphs_on_interval (K n) (hβ n) (a:=x) (b:=x) (fun t ht=>(hn ht).1)).2.2 x hh
      change |localizedFloor (K n) (β n) (hβ n) x|≤1
      rw [abs_of_nonpos H.2.2.2];linarith [H.2.2.1]
  obtain ⟨φ,F,hφ,hF,hU⟩:=local_uniform_compact hJ hConv f hL hBound
  exact ⟨φ,F 0,F 1,F 2,hφ,fun a b ha hb=>⟨hU 0 a b ha hb,hU 1 a b ha hb,hU 2 a b ha hb⟩⟩
#print axioms localized_local_compact
end RobinFull
