import RobinUniformApproxCompact
import RobinAmbientApproximationGap
import RobinAmbientCutStrong
import RobinMollifyWeakStrong
import RobinPhysicalRellich
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000
theorem variable_mass_cauchy (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hball : ∀ n,ball c r⊆(D n).carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator D₀ z)))
    (u : ∀ n,H1 (D n)) (M : ℝ) (hM : ∀ n,‖u n‖≤M)
    (v : BulkL2 A.carrier) (hv : ‖v‖≤M)
    (hw : ∀ L : BulkL2 A.carrier→L[ℝ]ℝ,
      Tendsto (fun n=>L (ambientEmbed (D n) A (massMap (D n).carrier (u n).val))) atTop (𝓝 (L v))) :
    CauchySeq (fun n=>ambientEmbed (D n) A (massMap (D n).carrier (u n).val)) := by
  let w : ℕ→BulkL2 A.carrier := fun n=>ambientEmbed (D n) A (massMap (D n).carrier (u n).val)
  have hM0 := (norm_nonneg _).trans hv
  have hW (n : ℕ) : ‖w n‖≤M :=
    (ambient_embed_norm_le (D n) A _).trans ((graph_mass_le (D n) (u n)).trans (hM n))
  have hcA : c∈A.carrier := hDA 0 (hball 0 (mem_ball_self hr))
  let C := (R+1)*Real.sqrt ((2:ℝ)^dim)
  have hC : 0<C := by dsimp [C]; positivity
  apply cauchy_of_uniform_convergent_approx
  intro η hη
  let δ := min (1/4:ℝ) (η/(C*(M+1)))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ≤1/4 := min_le_left _ _
  have hδM : C*(M+1)*δ≤η := by
    have H := (le_div_iff₀ (show 0<C*(M+1) by positivity)).mp (min_le_right (1/4:ℝ) (η/(C*(M+1))))
    change δ*(C*(M+1))≤η at H
    rwa [mul_comm] at H
  let s := 1-δ
  have hs : 1/2≤s := by dsimp [s];linarith
  have hs0 : 0<s := by linarith
  have hs1 : s<1 := by dsimp [s];linarith
  let ε := min δ ((1-s)*r/2)
  have hε : 0<ε := lt_min hδ (div_pos (mul_pos (sub_pos.mpr hs1) hr) (by norm_num))
  have hεr : ε≤(1-s)*r/2 := min_le_right _ _
  have hεs : ε≤1-s := by dsimp [s,ε]; apply (min_le_left _ _).trans; ring_nf; exact le_refl _
  let T := dilationOp A hcA hs0 hs1
  let Q := robinMollOp A ε hε
  have H := robin_mollOp_weak_strong A ε hε w v M hW hv hw
  have HT : Tendsto (fun n=>T (Q (w n))) atTop (𝓝 (T (Q v))) :=
    T.continuous.continuousAt.tendsto.comp H
  have HC := ambient_cut_strong A D D₀ hD (fun n=>T (Q (w n))) (T (Q v)) HT
  refine ⟨fun n=>ambientCut (D n) A (T (Q (w n))),ambientCut D₀ A (T (Q v)),HC,?_⟩
  intro n
  have Hn:=ambient_approximation_gap (D n) A (hDA n) hr hR (hball n) (hRadius n) hs hs1 hε hεr hεs (u n) M (hM n)
  change dist (w n) (ambientCut (D n) A (T (Q (w n))))≤C*(1-s)*M at Hn
  apply Hn.trans
  have he : 1-s=δ := by dsimp [s];ring
  rw [he]
  nlinarith [mul_nonneg hC.le hδ.le]
#print axioms variable_mass_cauchy
end RobinFull
