import RobinSolidBodyExtraction
import RobinWeakGradientConstant
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
theorem no_degenerate_mean_zero_sequence (A : Region dim) (D : ℕ→Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier)
    (hRadiusA : ∀ z∈A.carrier,‖z-c‖≤R)
    (u : ∀ n,H1 (D n)) (hm : ∀ n,‖H1Mass (D n) (u n)‖=1)
    (hmean : ∀ n,⟪constantBulk (D n),H1Mass (D n) (u n)⟫_ℝ=0)
    (t : ℕ→ℝ) (ht : Tendsto t atTop (𝓝 0)) (ht1 : ∀ n,t n≤1)
    (hg : ∀ n,(∑ i : Fin dim,‖partialMap (D n).carrier i (u n).val‖^2)≤t n) : False := by
  obtain ⟨K,hb₀,hKA,φ,hφ,hK⟩:=solid_body_subsequence A D hDA hr hb
  let D' := D ∘ φ
  let u' (n : ℕ) : H1 (D' n) := u (φ n)
  have hDA' (n : ℕ) : (D' n).carrier⊆A.carrier := hDA (φ n)
  have hRadius' (n : ℕ) (z : Point dim) (hz : z∈(D' n).carrier) : ‖z-c‖≤R := hRadiusA z (hDA' n hz)
  have hD := region_hausdorff_indicator A D' K hK
  have hM (n : ℕ) : ‖u' n‖≤2 := by
    have H := bulk_graph_norm_sq (D' n).carrier (u' n).val
    have Hm : ‖massMap (D' n).carrier (u' n).val‖=1 := hm (φ n)
    rw [Hm] at H
    change ‖u' n‖^2=_ at H
    have Hg := (hg (φ n)).trans (ht1 (φ n))
    change (∑ i : Fin dim,‖partialMap (D' n).carrier i (u' n).val‖^2)≤1 at Hg
    nlinarith [norm_nonneg (u' n)]
  obtain ⟨v,ψ,hψ,hv,hw,hMass⟩ := variable_graph_compact A D' K hDA' hr hR (fun n=>hb (φ n)) hRadius' hD u' 2 hM
  let D'' := D' ∘ ψ
  let u'' (n : ℕ) : H1 (D'' n) := u' (ψ n)
  have hDA'' (n : ℕ) : (D'' n).carrier⊆A.carrier := hDA' (ψ n)
  have hK' : Tendsto (fun n=>hausdorffDist (closure (D'' n).carrier) (closure K.carrier)) atTop (𝓝 0) :=
    hK.comp hψ.tendsto_atTop
  have hD'' := region_hausdorff_indicator A D'' K hK'
  have hV : ambientRestrictGraph K A hKA v∈H1 K :=
    variable_graph_limit_H1 A D'' K hDA'' hKA (region_hausdorff_compact_inside D'' K hK') u'' v hw
  let w : H1 K := ⟨ambientRestrictGraph K A hKA v,hV⟩
  have hMassEq : ambientEmbed K A (H1Mass K w)=massMap A.carrier v :=
    ambient_restrict_mass_exact A D'' K hKA hD'' u'' v hMass
  have hnorm : ‖H1Mass K w‖=1 := by
    have H := hMass.norm
    have he (n : ℕ) : ‖massMap A.carrier (ambientGraph (D' (ψ n)) A (u' (ψ n)))‖=1 := by
      rw [ambient_graph_mass,ambient_embed_norm _ _ (hDA' (ψ n))]
      exact hm (φ (ψ n))
    simp_rw [he] at H
    have H' := tendsto_nhds_unique H tendsto_const_nhds
    rw [←hMassEq,ambient_embed_norm _ _ hKA] at H'
    exact H'
  have hG := variable_energy_lower A D'' K hDA'' hKA u'' v hw
    ((ht.comp (hφ.comp hψ).tendsto_atTop).neg) (E:=0) (Eventually.of_forall (fun n=>by
      have H := hg (φ (ψ n))
      change (∑ i : Fin dim,‖partialMap (D'' n).carrier i (u'' n).val‖^2)≤_ at H
      change (∑ i : Fin dim,‖partialMap (D'' n).carrier i (u'' n).val‖^2)+(-t (φ (ψ n)))≤0
      linarith))
  simp only [neg_zero,add_zero] at hG
  have hg0 (i : Fin dim) : partialMap K.carrier i w.val=0 := by
    have H := Finset.single_le_sum
      (fun j (_:j∈(Finset.univ : Finset (Fin dim)))=>sq_nonneg ‖partialMap K.carrier j w.val‖)
      (Finset.mem_univ i)
    change (∑ i : Fin dim,‖partialMap K.carrier i w.val‖^2)≤0 at hG
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (partialMap K.carrier i w.val)]
  have hConst := H1_zero_gradient_constant K w hg0
  have hf : ContDiff ℝ 1 (fun _ : Point dim=>(1:ℝ)) := contDiff_const
  have Hc := ambient_smooth_mass_converges A D'' K hDA'' hKA hD'' hf
  have Hi := Hc.inner (𝕜:=ℝ) hMass
  have he (n : ℕ) : ⟪ambientEmbed (D'' n) A (massMap (D'' n).carrier
      (H1SmoothValue (D'' n) (fun _=>1) hf).val),massMap A.carrier (ambientGraph (D' (ψ n)) A (u' (ψ n)))⟫_ℝ=0 := by
    rw [ambient_graph_mass]
    change ⟪ambientEmbed (D'' n) A _,ambientEmbed (D'' n) A _⟫_ℝ=0
    rw [ambient_embed_inner _ _ (hDA'' n)]
    exact hmean (φ (ψ n))
  simp_rw [he] at Hi
  have H0 := tendsto_nhds_unique Hi tendsto_const_nhds
  rw [←hMassEq,ambient_embed_inner _ _ hKA] at H0
  change ⟪constantBulk K,H1Mass K w⟫_ℝ=0 at H0
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hConst
  have H : ⟪H1Mass K w,H1Mass K w⟫_ℝ=0 := by
    calc
      _=⟪a•constantBulk K,H1Mass K w⟫_ℝ := congrArg (fun z=>⟪z,H1Mass K w⟫_ℝ) ha.symm
      _=0 := by rw [real_inner_smul_left,H0,mul_zero]
  rw [real_inner_self_eq_norm_sq,hnorm] at H
  norm_num at H
#print axioms no_degenerate_mean_zero_sequence
end RobinFull
