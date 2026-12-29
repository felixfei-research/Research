import ASEPActualPalmCommonPinGlobalMixedBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1800000

theorem actualUniformMixedCutoffDensity {V:Type*} [AddCommGroup V]
    (C:ℕ→ℕ→V→V→ℂ)
    (hL:∀i k a b c,C i k (a-b) c=C i k a c-C i k b c)
    (hR:∀i k a b c,C i k a (b-c)=C i k a b-C i k a c)
    (X Y:V→ℝ) (K B:ℝ) (hK:0≤K) (hB:0≤B)
    (hX:∀a,0≤X a) (hY:∀a,0≤Y a)
    (hBound:∀i I a b,(∑k∈I,‖C i k a b‖)≤K*X a*Y b)
    (u:ℕ→V) (hXu:∀j,X (u j)≤B) (hYu:∀j,Y (u j)≤B)
    (hC:∀ε:ℝ,0<ε→∃N:ℕ,∀j≥N,∀l≥N,X (u j-u l)≤ε∧Y (u j-u l)≤ε)
    (hlim:∀j,ActualCutoffNormVanishing (fun i k=>C i k (u j) (u j))):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,∀I:Finset ℕ,(∑k∈I,‖C i k (u j) (u j)‖)≤ε:=by
  intro ε hε
  let δ:=ε/(4*(K+1)*(B+1))
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨m,hm⟩:=hC δ hδ
  have h:=hlim m
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h.2 (ε/2) (by positivity)
  refine ⟨max m N,fun i hi j hj I=>?_⟩
  have hXδ: X (u j-u m)≤δ:=(hm j ((le_max_left _ _).trans hj) m le_rfl).1
  have hYδ: Y (u j-u m)≤δ:=(hm j ((le_max_left _ _).trans hj) m le_rfl).2
  have hC1: (∑k∈I,‖C i k (u j-u m) (u j)‖)≤K*δ*B:=
    (hBound i I _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hXδ hK) (hYu _) (hY _) (by positivity))
  have hC2:(∑k∈I,‖C i k (u m) (u j-u m)‖)≤K*δ*B:=by
    apply (hBound i I _ _).trans
    calc
      _≤K*B*δ:=mul_le_mul (mul_le_mul_of_nonneg_left (hXu m) hK) hYδ (hY _) (by positivity)
      _=_:=by ring
  have hC3:(∑k∈I,‖C i k (u m) (u m)‖)≤ε/2:=by
    apply ((h.1 i).sum_le_tsum I (fun k _=>norm_nonneg _)).trans
    have hh:=hN i ((le_max_right _ _).trans hi)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg fun _=>norm_nonneg _)] at hh
    exact hh.le
  have he (k:ℕ):C i k (u j) (u j)=C i k (u j-u m) (u j)+C i k (u m) (u j-u m)+C i k (u m) (u m):=by
    rw [hL,hR];ring
  calc
    _≤∑k∈I,(‖C i k (u j-u m) (u j)‖+‖C i k (u m) (u j-u m)‖+‖C i k (u m) (u m)‖):=by
      apply Finset.sum_le_sum;intro k _
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _≤K*δ*B+K*δ*B+ε/2:=by simp_rw [Finset.sum_add_distrib];exact add_le_add (add_le_add hC1 hC2) hC3
    _≤ε:=by
      unfold δ
      have h1:0<4*(K+1)*(B+1):=by positivity
      have hh:K*B≤(K+1)*(B+1):=by nlinarith [mul_nonneg hK hB]
      have hSmall:K*(ε/(4*(K+1)*(B+1)))*B≤ε/4:=by
        rw [show K*(ε/(4*(K+1)*(B+1)))*B=(K*B)*(ε/(4*(K+1)*(B+1))) by ring]
        apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
        field_simp
        <;> ring_nf
        <;> linarith
      linarith


#print axioms actualUniformMixedCutoffDensity
end
end ASEPTwoPin
