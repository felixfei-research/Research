import RobinAmbientMassDifference
import RobinSmoothFormConvergence
import RobinSmoothGraphFacts
noncomputable section
open Filter Set MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
theorem hausdorff_trace_norm_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (u : ∀ n,H1 (D n)) (v : H1 K) {M : ℝ} (hM : ∀ n,‖u n‖≤M)
    (hu : Tendsto (fun n=>ambientEmbed (D n) A (massMap (D n).carrier (u n).val)) atTop
      (𝓝 (ambientEmbed K A (massMap K.carrier v.val)))) :
    Tendsto (fun n=>‖H1Trace (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (u n)‖) atTop
      (𝓝 ‖H1Trace (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) v‖) := by
  let C (n : ℕ) : CenteredRegion dim := ⟨D n,c,hb n (mem_ball_self hr)⟩
  let C₀ : CenteredRegion dim := ⟨K,c,hb₀ (mem_ball_self hr)⟩
  change Tendsto (fun n=>‖H1Trace (C n) (u n)‖) atTop (𝓝 ‖H1Trace C₀ v‖)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hmod⟩ := trace_uniform_modulus (dim:=dim) (M:=M+‖v‖+2) hr hR (show 0<ε/3 by positivity)
  obtain ⟨f,hf,hfconv⟩ := H1_smooth_dense_sequence K v
  have hnorm := hfconv.norm
  have hmass : Tendsto (fun j=>‖massMap K.carrier (v-H1SmoothValue K (f j) (hf j)).val‖) atTop (𝓝 0) := by
    have H' : Tendsto (fun j=>massMap K.carrier (v-H1SmoothValue K (f j) (hf j)).val) atTop (𝓝 (massMap K.carrier (v-v).val)) :=
      ((massMap K.carrier).continuous.comp continuous_subtype_val).continuousAt.tendsto.comp (tendsto_const_nhds.sub hfconv)
    simpa using H'.norm
  have htrace : Tendsto (fun j=>‖H1Trace C₀ (H1SmoothValue K (f j) (hf j))‖) atTop (𝓝 ‖H1Trace C₀ v‖) :=
    ((H1Trace C₀).continuous.continuousAt.tendsto.comp hfconv).norm
  have E1 := (Metric.tendsto_nhds.mp hnorm) 1 zero_lt_one
  have E2 := (Metric.tendsto_nhds.mp hmass) η hη
  have E3 := (Metric.tendsto_nhds.mp htrace) (ε/3) (by positivity)
  obtain ⟨j,hj1,hj2,hj3⟩ := (E1.and (E2.and E3)).exists
  have hfj : ‖H1SmoothValue K (f j) (hf j)‖<‖v‖+1 := by
    rw [Real.dist_eq] at hj1
    linarith [(abs_lt.mp hj1).2]
  have hmj : ‖massMap K.carrier (v-H1SmoothValue K (f j) (hf j)).val‖<η := by simpa [Real.dist_eq] using hj2
  have Hmass := ambient_mass_difference_converges A D K hDA hKA hD u v hu (hf j)
  have Hnorm := ambient_smooth_H1_norm_converges A D K hDA hKA hD (hf j)
  have HtraceSq := hausdorff_smooth_trace_norm D K hr hR hb hb₀ hRadius hRadius₀ h (hf j)
  have Htrace := Real.continuous_sqrt.continuousAt.tendsto.comp HtraceSq
  have Htrace' : Tendsto (fun n=>‖H1Trace (C n) (H1SmoothValue (D n) (f j) (hf j))‖) atTop
      (𝓝 ‖H1Trace C₀ (H1SmoothValue K (f j) (hf j))‖) := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm] using Htrace
  have Enorm := (Metric.tendsto_nhds.mp Hnorm) 1 zero_lt_one
  have Emass := (Metric.tendsto_nhds.mp Hmass) (η-_) (sub_pos.mpr hmj)
  have Etrace := (Metric.tendsto_nhds.mp Htrace') (ε/3) (by positivity)
  filter_upwards [Enorm,Emass,Etrace] with n hn hm ht
  have hh : ‖u n-H1SmoothValue (D n) (f j) (hf j)‖≤M+‖v‖+2 := by
    rw [Real.dist_eq] at hn
    have H := norm_sub_le (u n) (H1SmoothValue (D n) (f j) (hf j))
    linarith [(abs_lt.mp hn).2,hM n]
  have hm' : ‖massMap (D n).carrier (u n-H1SmoothValue (D n) (f j) (hf j)).val‖<η := by
    rw [Real.dist_eq] at hm
    linarith [(abs_lt.mp hm).2]
  have hd := hmod (C n) (hb n) (hRadius n) _ hh hm'
  rw [map_sub] at hd
  have H1 := abs_norm_sub_norm_le (H1Trace (C n) (u n)) (H1Trace (C n) (H1SmoothValue (D n) (f j) (hf j)))
  rw [Real.dist_eq] at hj3 ht ⊢
  have h1 := abs_lt.mp (H1.trans_lt hd)
  have h2 := abs_lt.mp ht
  have h3 := abs_lt.mp hj3
  exact abs_lt.mpr ⟨by linarith [h1.1,h2.1,h3.1],by linarith [h1.2,h2.2,h3.2]⟩
#print axioms hausdorff_trace_norm_converges
end RobinFull
