import RobinUnitCosMode
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 950000
theorem even_root_derivative {η : ℝ} (hη : 0<η) :
    HasDerivAt evenRoot (evenRoot η/((evenRoot η)^2+η+η^2)) η := by
  obtain ⟨hI,hE⟩:=evenRoot_pos_spec hη
  have hD:=evenCurve_derivative_at_root hI hE
  have hden : 0<(evenRoot η)^2+η+η^2:=by positivity
  have hloc : ∀ᶠ x in 𝓝 η,evenCurve (evenRoot x)=x:=(lt_mem_nhds hη).mono (fun _ hx=>(evenRoot_pos_spec hx).2)
  have H:=HasDerivAt.of_local_left_inverse (evenRoot_continuousAt η hη) hD (div_pos hden hI.1).ne' hloc
  simpa [inv_div] using H
theorem even_root_scaled_derivative_bound {η : ℝ} (hη : 0<η) :
    0≤η*deriv evenRoot η ∧ η*deriv evenRoot η≤π/2 := by
  rw [(even_root_derivative hη).deriv]
  have hr:=(evenRoot_pos_spec hη).1
  have hden:0<(evenRoot η)^2+η+η^2:=by positivity
  constructor
  · exact mul_nonneg hη.le (div_nonneg hr.1.le hden.le)
  · have h0 : η*(evenRoot η/((evenRoot η)^2+η+η^2))≤evenRoot η:=by
      rw [←mul_div_assoc,div_le_iff₀ hden]
      nlinarith [mul_nonneg hr.1.le (sq_nonneg η),mul_nonneg hr.1.le (sq_nonneg (evenRoot η))]
    exact h0.trans hr.2.le
theorem even_root_boundary_decay {η : ℝ} (hη : 0<η) :
    0≤cos (evenRoot η) ∧ (1+η)*cos (evenRoot η)≤1+π/2 := by
  obtain ⟨hr,he⟩:=evenRoot_pos_spec hη
  have hC : 0<cos (evenRoot η):=cos_pos_of_mem_Ioo ⟨by linarith [hr.1,pi_pos],hr.2⟩
  have hEq : η*cos (evenRoot η)=evenRoot η*sin (evenRoot η):=by
    unfold evenCurve at he
    calc
      η*cos (evenRoot η)=(evenRoot η*tan (evenRoot η))*cos (evenRoot η):=congrArg (fun t=>t*cos (evenRoot η)) he.symm
      _=evenRoot η*sin (evenRoot η):=by rw [tan_eq_sin_div_cos];field_simp [hC.ne']
  have hB : η*cos (evenRoot η)≤π/2:=by
    rw [hEq]
    exact (mul_le_of_le_one_right hr.1.le (sin_le_one _)).trans hr.2.le
  exact ⟨hC.le,by linarith [cos_le_one (evenRoot η)]⟩
theorem even_root_tendsto_pi_half : Tendsto evenRoot atTop (𝓝 (π/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t:=max (π/2-ε/2) (π/4)
  have ht : t∈Ioo 0 (π/2):=⟨(by linarith [pi_pos] : 0<π/4).trans_le (le_max_right _ _),max_lt (by linarith) (by linarith [pi_pos])⟩
  filter_upwards [eventually_ge_atTop (max (evenCurve t+1) 1)] with η hη
  have hη0 : 0<η:=lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hη)
  obtain ⟨hr,he⟩:=evenRoot_pos_spec hη0
  have hR : t<evenRoot η:=by
    by_contra! H
    have H':=evenCurve_strictMono.monotoneOn ⟨hr.1.le,hr.2⟩ ⟨ht.1.le,ht.2⟩ H
    rw [he] at H'
    linarith [le_max_left (evenCurve t+1) 1]
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2.le)]
  linarith [le_max_left (π/2-ε/2) (π/4)]
#print axioms even_root_derivative
#print axioms even_root_scaled_derivative_bound
#print axioms even_root_boundary_decay
#print axioms even_root_tendsto_pi_half
end RobinFull
