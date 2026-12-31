import EndoRectMassCompact
import EndoHilbertWeakSubsequence
import EndoWindowMinmax
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

def endoH1Mass (a b : ℝ) : endoRectH1 a b →L[ℝ] EndoRectL2 a b :=
  (endoRectMassMap a b).comp (endoRectH1 a b).subtypeL
def endoH1Trace (a b : ℝ) : endoRectH1 a b →L[ℝ] EndoBoundaryL2 a b :=
  (endoRectTraceMap a b).comp (endoRectH1 a b).subtypeL

theorem endo_rect_trace_strong_of_mass {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (u : ℕ→endoRectH1 a b) (v : endoRectH1 a b)
    (M : ℝ) (hM : ∀ n,‖u n‖≤M) (hv : ‖v‖≤M)
    (h : Tendsto (fun n=>endoH1Mass a b (u n)) atTop (𝓝 (endoH1Mass a b v))) :
    Tendsto (fun n=>endoH1Trace a b (u n)) atTop (𝓝 (endoH1Trace a b v)) := by
  have hM0 : 0≤M := (norm_nonneg _).trans hv
  apply Metric.tendsto_atTop.mpr
  intro η hη
  let ε := η^2/(32*(M^2+1))
  have hε : 0<ε := by dsimp [ε];positivity
  let C := 2*a⁻¹+2*b⁻¹+4*ε⁻¹
  have hC : 0<C := by dsimp [C];positivity
  let δ := η/(2*Real.sqrt C)
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδeq : C*δ^2=η^2/4 := by dsimp [δ];rw [div_pow,mul_pow,Real.sq_sqrt hC.le];field_simp [hC.ne']; ring
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h δ hδ
  refine ⟨N,fun n hn=>?_⟩
  let w := u n-v
  have hw : ‖w‖≤2*M := (norm_sub_le _ _).trans (by linarith [hM n,hv])
  have H := endo_rect_H1_trace_estimate ha hb hε w
  have Hg := endo_rect_graph_norm_identity a b w.val
  have hw2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  change ‖w.val‖^2≤(2*M)^2 at hw2
  have hG : ‖endoRectDxMap a b w.val‖^2+‖endoRectDyMap a b w.val‖^2≤4*M^2 := by
    nlinarith [sq_nonneg ‖endoRectMassMap a b w.val‖,sq_nonneg ‖endoRectTraceMap a b w.val‖]
  have hA := hN n hn
  rw [dist_eq_norm] at hA
  have HM : ‖endoRectMassMap a b w.val‖<δ := by
    change ‖endoH1Mass a b w‖<δ
    dsimp [w]
    rw [map_sub]
    exact hA
  have HM2 := pow_lt_pow_left₀ HM (norm_nonneg _) (by decide : (2:ℕ)≠0)
  have H1 : C*‖endoRectMassMap a b w.val‖^2<η^2/4 := by
    rw [←hδeq]
    exact mul_lt_mul_of_pos_left HM2 hC
  have H2 : 2*ε*(‖endoRectDxMap a b w.val‖^2+‖endoRectDyMap a b w.val‖^2)≤η^2/4 := by
    apply (mul_le_mul_of_nonneg_left hG (by positivity)).trans
    dsimp [ε]
    -- normalize denominator by multiplication
    rw [show 2*(η^2/(32*(M^2+1)))*(4*M^2) = (8*η^2*M^2)/(32*(M^2+1)) by ring]
    apply (div_le_iff₀ (show 0<(32*(M^2+1):ℝ) by positivity)).2
    nlinarith [sq_nonneg η]
  have HT : ‖endoRectTraceMap a b w.val‖^2<η^2 := by
    change ‖endoRectTraceMap a b w.val‖^2 ≤ C*‖endoRectMassMap a b w.val‖^2+
        2*ε*(‖endoRectDxMap a b w.val‖^2+‖endoRectDyMap a b w.val‖^2) at H
    nlinarith [sq_nonneg η,H1,H2]
  rw [dist_eq_norm]
  change ‖endoRectTraceMap a b w.val‖ < η
  exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp HT

theorem endo_rect_rellichTrace {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    RellichTrace (endoH1Mass a b) (endoH1Trace a b) := by
  intro u h
  obtain ⟨M,hM⟩:=h
  obtain ⟨v,φ,hφ,hv,hWeak⟩:=endo_hilbert_weak_subseq u M hM
  obtain ⟨w,ψ,hψ,hStrong⟩:=endo_rect_mass_subsequence ha hb (u ∘ φ) ⟨M,fun n=>hM (φ n)⟩
  have hWeak' : WeakSeq (u ∘ φ ∘ ψ) v := fun L=>(hWeak L).comp hψ.tendsto_atTop
  have HW : w=endoH1Mass a b v := by
    let L := innerSL ℝ (w-endoH1Mass a b v)
    have H1 := L.continuous.continuousAt.tendsto.comp hStrong
    have H2 := hWeak' (L.comp (endoH1Mass a b))
    have HE : L w = L (endoH1Mass a b v) := tendsto_nhds_unique H1 H2
    change ⟪w-endoH1Mass a b v,w⟫_ℝ=⟪w-endoH1Mass a b v,endoH1Mass a b v⟫_ℝ at HE
    have Hzero : ⟪w-endoH1Mass a b v,w-endoH1Mass a b v⟫_ℝ=0 := by rw [inner_sub_right,HE,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp Hzero)
  rw [HW] at hStrong
  refine ⟨φ ∘ ψ,v,hφ.comp hψ, hStrong,?_ ,hWeak'⟩
  exact endo_rect_trace_strong_of_mass ha hb (u ∘ φ ∘ ψ) v M (fun n=>hM _) hv hStrong

#print axioms endo_rect_trace_strong_of_mass
#print axioms endo_rect_rellichTrace
end EndoConnected
