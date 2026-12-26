import LondonActualOddDirichletExhaustion
namespace LondonLower
noncomputable section
open Set Filter Metric
open scoped Topology InnerProductSpace
set_option maxHeartbeats 15000000
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Actual norm convergence of the geometric iteration on a closed
form-domain subspace. Quantified stability includes changing local
source terms. -/
theorem london_neumann_closed_form (V:Submodule ℝ H)(hClosed:IsClosed (V:Set H))
    (B:H→L[ℝ] H){k:ℝ}(hk:0≤k)(hk1:k<1)
    (hB:∀x:H,‖B x‖≤k*‖x‖)(hV:∀x:H,B x∈V)(p:H)(hp:p∈V):
    ∃x:H,x∈V ∧ x=p+B x ∧ (∀z:H,z=p+B z→z=x) ∧
      ‖x‖≤‖p‖/(1-k) ∧ ‖x-p‖≤k*‖p‖/(1-k):=by
  let f:ℕ→H:=Nat.rec 0 (fun _ z=>p+B z)
  have hF:∀n:ℕ,f n∈V:=by
    intro n
    cases n with
    |zero=>exact V.zero_mem
    |succ n=>exact V.add_mem hp (hV _)
  have hD:∀n:ℕ,dist (f n) (f (n+1))≤‖p‖*k^n:=by
    intro n
    induction n with
    |zero=>
      change dist (0:H) (p+B 0)≤_
      simp
    |succ n ih=>
      have H: f (n+1)-f (n+2)=B (f n-f (n+1)):=by
        change (p+B (f n))-(p+B (f (n+1)))=_
        rw [map_sub];abel
      rw [dist_eq_norm,H,pow_succ]
      calc
        _≤k*‖f n-f (n+1)‖:=hB _
        _≤k*(‖p‖*k^n):=mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using ih) hk
        _=_:=by ring
  obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric k ‖p‖ hk1 hD)
  have hXV:x∈V:=hClosed.mem_of_tendsto hx (Eventually.of_forall hF)
  have hShift:Tendsto (fun n:ℕ=>f (n+1)) atTop (𝓝 x):=hx.comp (tendsto_atTop_mono (fun n:ℕ=>Nat.le_succ n) tendsto_id)
  have hRec:Tendsto (fun n:ℕ=>f (n+1)) atTop (𝓝 (p+B x)):=by
    have H:Tendsto (fun n:ℕ=>p+B (f n)) atTop (𝓝 (p+B x)):=tendsto_const_nhds.add (B.continuous.tendsto x |>.comp hx)
    exact H
  have hEq:x=p+B x:=tendsto_nhds_unique hShift hRec
  have hUniq:∀z:H,z=p+B z→z=x:=by
    intro z hz
    have HE:z-x=B (z-x):=by rw [map_sub]; nth_rw 1 [hz,hEq];abel
    have HH:=hB (z-x)
    rw [←HE] at HH
    have Hnorm:‖z-x‖=0:=by
      by_contra h0
      have hN:0<‖z-x‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith only [HH,mul_pos (sub_pos.mpr hk1) hN]
    exact sub_eq_zero.mp (norm_eq_zero.mp Hnorm)
  have hNorm:‖x‖≤‖p‖/(1-k):=by
    apply (le_div_iff₀ (sub_pos.mpr hk1)).2
    have H:‖x‖≤‖p‖+‖B x‖:=by nth_rw 1 [hEq];exact norm_add_le p (B x)
    have HB:=hB x
    linarith only [H,HB]
  have hDist:‖x-p‖≤k*‖p‖/(1-k):=by
    have H:x-p=B x:=by nth_rw 1 [hEq];abel
    rw [H]
    exact (hB x).trans ((mul_le_mul_of_nonneg_left hNorm hk).trans_eq (by ring))
  exact ⟨x,hXV,hEq,hUniq,hNorm,hDist⟩

#print axioms london_neumann_closed_form
end
end LondonLower
