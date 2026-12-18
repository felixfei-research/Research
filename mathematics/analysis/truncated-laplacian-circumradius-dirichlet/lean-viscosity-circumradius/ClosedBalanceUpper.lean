import SineRay
import Concavity
import Mathlib.Analysis.Convex.Continuous
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem upper_on_closed_balanced_segments {Ω K : Set V} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKΩ : K ⊆ Ω)
    {μ b : ℝ} (hb : 0 < b) {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω)
    (hp : ∀ z ∈ Ω, 0 < u z) (hv : LargestHessianSupersolution Ω μ u)
    {S : Set V} {x : V} (hx : x ∈ K)
    (he : ∀ e ∈ S, ‖e‖ = 1) (hz : (0:V) ∈ closure (convexHull ℝ S))
    (hseg : ∀ e ∈ S, ∀ t ∈ Icc 0 b, x+t • e ∈ K) :
    μ ≤ (Real.pi/(2*b))^2 := by
  by_contra! hn
  let q := Real.pi/(2*b)
  have hq : 0 < q := div_pos Real.pi_pos (by positivity)
  have hμ : 0 < μ := (sq_nonneg q).trans_lt hn
  obtain ⟨k,hk,hkmin⟩ := exists_between
    (lt_min (by linarith : q < 2*q) ((Real.lt_sqrt hq.le).2 hn))
  have hk0 := hq.trans hk
  have hqeq : q*b = Real.pi/2 := by dsimp [q]; field_simp
  have hα : Real.pi/2 < k*b := by rw [← hqeq]; exact mul_lt_mul_of_pos_right hk hb
  have hπ : k*b < Real.pi := by
    have h := mul_lt_mul_of_pos_right (hkmin.trans_le (min_le_left _ _)) hb
    nlinarith
  have hm : k^2 < μ := (Real.lt_sqrt hk0.le).1 (hkmin.trans_le (min_le_right _ _))
  have hconc := positive_supersolution_concave ho hc hμ hu hp hv
  have hcu := hconc.continuousOn ho
  obtain ⟨p,hpK,hmin⟩ := lsc_attains_min_of_bounded_below hK hK.isClosed ⟨x,hx⟩
    ((hcu.mono hKΩ).lowerSemicontinuousOn) (l:=0) (fun z hz => (hp _ (hKΩ hz)).le)
  let B := u p
  have hB : 0 < B := hp _ (hKΩ hpK)
  have hevent := sine_chord_strict_right (hp _ (hKΩ hx)) hB hb hk0 hα hπ
  have htb : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)
  have h0t : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,htb,ht0⟩ := (hevent.and (htb.and h0t)).exists
  let L := sineChord (u x) B k b t
  let U := {z ∈ K | L ≤ u z}
  have hUclosed : IsClosed U := hK.isClosed.isClosed_le continuousOn_const (hcu.mono hKΩ)
  have hUconv : Convex ℝ U := by
    intro a ha b hb r s hr hs hrs
    have hmK := hKc ha.1 hb.1 hr hs hrs
    refine ⟨hmK,?_⟩
    have H := hconc.2 (hKΩ ha.1) (hKΩ hb.1) hr hs hrs
    change r*u a+s*u b ≤ u (r • a+s • b) at H
    have H' := add_le_add (mul_le_mul_of_nonneg_left ha.2 hr) (mul_le_mul_of_nonneg_left hb.2 hs)
    linarith [show r*L+s*L=L by rw [← add_mul,hrs,one_mul]]
  let M := {e : V | x+t • e ∈ U}
  have hMc : Convex ℝ M := by
    intro e1 he1 e2 he2 r s hr hs hrs
    change x+t • (r • e1+s • e2) ∈ U
    have h := hUconv he1 he2 hr hs hrs
    change r • (x+t • e1)+s • (x+t • e2) ∈ U at h
    convert h using 1
    simp only [smul_add,smul_smul]
    rw [mul_comm t r,mul_comm t s]
    rw [show r • x + (r*t) • e1 + (s • x + (s*t) • e2) =
      (r+s) • x + ((r*t) • e1 + (s*t) • e2) by rw [add_smul]; abel,hrs,one_smul]
  have hMclosed : IsClosed M := hUclosed.preimage (by
    show Continuous (fun e : V => x+t • e); fun_prop)
  have hMS : S ⊆ M := by
    intro e hse
    refine ⟨hseg e hse t ⟨ht0.le,htb.le⟩,?_⟩
    exact ray_sine_comparison ho hμ.le hu hp hv (he _ hse) hb hk0 hm hα hπ
      (fun s hs => hKΩ (hseg e hse s hs)) hB (hmin _ (hseg e hse _ ⟨hb.le,le_rfl⟩))
        t ⟨ht0.le,htb.le⟩
  have hmem : (0:V) ∈ M := closure_minimal (convexHull_min hMS hMc) hMclosed hz
  have H : L ≤ u (x+t • (0:V)) := hmem.2
  simp at H
  exact (not_le_of_gt ht) H
end
end TruncatedCircumradius
