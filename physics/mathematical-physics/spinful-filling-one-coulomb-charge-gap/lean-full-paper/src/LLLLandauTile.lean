import LLLLandauWholeKernel
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology BigOperators
set_option maxHeartbeats 800000

def landauTileTerm (L : ℝ) (g : ℝ × ℝ → ℂ) (n : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (-I*((n.1:ℝ)*L:ℝ)*(p.2:ℂ))*g (p.1-(n.1:ℝ)*L,p.2-(n.2:ℝ)*L)

def landauTile (L : ℝ) (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ × ℤ, landauTileTerm L g n p

def landauInterior (L : ℝ) : Set (ℝ × ℝ) := Ioo 0 L ×ˢ Ioo 0 L

theorem landau_tileTerm_smooth {L : ℝ} {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) (n : ℤ × ℤ) :
    ContDiff ℝ 2 (landauTileTerm L g n) := by
  unfold landauTileTerm
  have hP : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1-(n.1:ℝ)*L,p.2-(n.2:ℝ)*L)) := by fun_prop
  have hQ : ContDiff ℝ 2 (fun p : ℝ × ℝ => -I*((n.1:ℝ)*L:ℝ)*(p.2:ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  exact (hQ.cexp).mul (hg.comp hP)

theorem landau_tileTerm_support {L : ℝ} {g : ℝ × ℝ → ℂ}
    (hs : Function.support g ⊆ landauInterior L) {n : ℤ × ℤ} {p : ℝ × ℝ}
    (hn : landauTileTerm L g n p ≠ 0) :
    0<p.1-(n.1:ℝ)*L ∧ p.1-(n.1:ℝ)*L<L ∧
    0<p.2-(n.2:ℝ)*L ∧ p.2-(n.2:ℝ)*L<L := by
  have H : (p.1-(n.1:ℝ)*L,p.2-(n.2:ℝ)*L)∈Function.support g := by
    intro h
    exact hn (by simp [landauTileTerm,h])
  have E := hs H
  exact ⟨E.1.1,E.1.2,E.2.1,E.2.2⟩

theorem landau_tile_local_finite {L : ℝ} (hL : 0<L) {g : ℝ × ℝ → ℂ}
    (hs : Function.support g ⊆ landauInterior L) (p : ℝ × ℝ) :
    ∃ S : Finset (ℤ × ℤ), ∀ᶠ q in 𝓝 p, ∀ n∉S, landauTileTerm L g n q=0 := by
  let B := (‖p‖+1+L)/L
  obtain ⟨K,hK⟩ := exists_int_gt B
  let S := (Finset.Icc (-K) K).product (Finset.Icc (-K) K)
  refine ⟨S,?_⟩
  filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0:ℝ)<1)] with q hq n hn
  by_contra hne
  obtain ⟨h1,h2,h3,h4⟩ := landau_tileTerm_support hs hne
  have hd : ‖q-p‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hq
  have hA : |q.1|≤‖p‖+1 := by
    have h := norm_fst_le (q-p)
    have h' := norm_fst_le p
    change |q.1-p.1|≤‖q-p‖ at h
    change |p.1|≤‖p‖ at h'
    have := abs_sub_le q.1 p.1 0
    simp only [sub_zero] at this
    linarith
  have hB : |q.2|≤‖p‖+1 := by
    have h := norm_snd_le (q-p)
    have h' := norm_snd_le p
    change |q.2-p.2|≤‖q-p‖ at h
    change |p.2|≤‖p‖ at h'
    have := abs_sub_le q.2 p.2 0
    simp only [sub_zero] at this
    linarith
  have hK' : ‖p‖+1+L < (K:ℝ)*L := (div_lt_iff₀ hL).mp hK
  have hn1 : |(n.1:ℝ)| * L≤‖p‖+1+L := by
    rw [show |(n.1:ℝ)| * L = |(n.1:ℝ)*L| by rw [abs_mul,abs_of_pos hL]]
    have E := abs_sub_le ((n.1:ℝ)*L) q.1 0
    simp only [sub_zero,abs_sub_comm ((n.1:ℝ)*L) q.1] at E
    have F := abs_of_pos h1
    linarith
  have hn2 : |(n.2:ℝ)| * L≤‖p‖+1+L := by
    rw [show |(n.2:ℝ)| * L = |(n.2:ℝ)*L| by rw [abs_mul,abs_of_pos hL]]
    have E := abs_sub_le ((n.2:ℝ)*L) q.2 0
    simp only [sub_zero,abs_sub_comm ((n.2:ℝ)*L) q.2] at E
    have F := abs_of_pos h3
    linarith
  have K1 : |(n.1:ℝ)| < (K:ℝ) := lt_of_mul_lt_mul_right (hn1.trans_lt hK') hL.le
  have K2 : |(n.2:ℝ)| < (K:ℝ) := lt_of_mul_lt_mul_right (hn2.trans_lt hK') hL.le
  rw [abs_lt] at K1 K2
  apply hn
  change n ∈ (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K)
  rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast K1.1.le,by exact_mod_cast K1.2.le⟩,
    ⟨by exact_mod_cast K2.1.le,by exact_mod_cast K2.2.le⟩⟩

theorem landau_tile_smooth {L : ℝ} (hL : 0<L) {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ 2 g) (hs : Function.support g ⊆ landauInterior L) :
    ContDiff ℝ 2 (landauTile L g) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨S,hS⟩ := landau_tile_local_finite hL hs p
  have H : ContDiff ℝ 2 (fun q => ∑ n ∈ S, landauTileTerm L g n q) :=
    ContDiff.sum fun n _=>landau_tileTerm_smooth hg n
  apply H.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hS] with q hq
  unfold landauTile
  exact tsum_eq_sum hq

#print axioms landau_tile_smooth
end
end LLLCharge
