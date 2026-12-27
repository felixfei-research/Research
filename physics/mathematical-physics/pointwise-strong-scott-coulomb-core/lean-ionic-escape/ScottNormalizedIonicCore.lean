import ScottActualIonicWedge

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local notation "L" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "T" => actualFreeKinetic (H:=SpinSpace n s) (d:=k+3)
set_option maxHeartbeats 1700000

theorem compact_free_dom_const_smul {m:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    (f:Space m→H)(hf:ContDiff ℝ 2 f)(hs:HasCompactSupport f)(c:ℂ)
    (hC:ContDiff ℝ 2 (fun x=>c • f x))(hS:HasCompactSupport (fun x=>c • f x)):
    compactFreeDom (fun x=>c • f x) hC hS=c • compactFreeDom f hf hs:=by
  apply Subtype.ext
  apply Lp.ext
  let u:=compactFreeDom f hf hs
  let v:=compactFreeDom (fun x=>c • f x) hC hS
  let P:=Lp H 2 (volume:Measure (Space m))
  have h1:((u:P):Space m→H)=ᵐ[volume] f:=MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hs)
  have h2:((v:P):Space m→H)=ᵐ[volume] (fun x=>c • f x):=
    MemLp.coeFn_toLp (hC.continuous.memLp_of_hasCompactSupport hS)
  filter_upwards [h1,h2,Lp.coeFn_smul c (u:P)] with x h1 h2 h3
  change (v:P) x=(c • (u:P)) x
  rw [h2,h3,Pi.smul_apply,h1]

/-- Normalized compact smooth fermionic molecular trials approximate
the actual operator Rayleigh energy of every normalized physical
domain vector. -/
theorem normalized_fermionic_compact_trial (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (u:(molecularHamiltonian (s:=s) idx R Z).domain)(hu:(u:L)∈fermionicSector idx)(hn:‖(u:L)‖=1)
    (ε:ℝ)(hε:0<ε):
    ∃ f:Space (k+3)→SpinSpace n s,∃ hf:ContDiff ℝ ∞s f,∃ hs:HasCompactSupport f,
      compactSmoothL2 f ((contDiff_infty.mp hf) 0) hs∈fermionicSector idx ∧
      ‖compactSmoothL2 f ((contDiff_infty.mp hf) 0) hs‖=1 ∧
      molecularExpectation idx R Z f ((contDiff_infty.mp hf) 2) hs<
        (⟪(u:L),molecularHamiltonian idx R Z u⟫_ℂ).re+ε:=by
  let A:=molecularHamiltonian (s:=s) idx R Z
  let q:=fermionicCompactGraphSequence idx (u:(T).domain) hu
  let v:=fun j=>compactFreeDom (q.field j) ((contDiff_infty.mp (q.smooth j)) 2) (q.compact j)
  let E:ℝ:=(⟪(u:L),A u⟫_ℂ).re
  have hN:Tendsto (fun j=>‖(v j:L)‖) atTop (𝓝 1):=by
    have h:=q.strongU.norm
    rw [hn] at h
    exact h
  have hE:Tendsto (fun j=>(⟪(v j:L),A (v j)⟫_ℂ).re) atTop (𝓝 E):=
    fermionic_compact_energy_convergence idx R Z u hu
  have hratio:Tendsto (fun j=>(⟪(v j:L),A (v j)⟫_ℂ).re/‖(v j:L)‖^2) atTop (𝓝 E):=by
    have hh:=hE.div (hN.pow 2) (by norm_num: (1:ℝ)^2≠0)
    simpa using hh
  obtain ⟨j,hj,hr⟩:=((hN.eventually (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))).and
    (hratio.eventually (Iio_mem_nhds (by linarith:E<E+ε)))).exists
  let c:ℂ:=(‖(v j:L)‖:ℂ)⁻¹
  let f:=fun y=>c • q.field j y
  have hf:ContDiff ℝ ∞s f:=(q.smooth j).const_smul c
  have hs:HasCompactSupport f:=(q.compact j).mono' (fun y hy=>subset_tsupport _ (fun hz=>hy (by simp [f,hz])))
  let w:=compactFreeDom f ((contDiff_infty.mp hf) 2) hs
  have he:w=c • v j:=compact_free_dom_const_smul _ _ _ _ _ _
  have hanti:(v j:L)∈fermionicSector idx:=q.anti j
  have hcn:‖c‖=‖(v j:L)‖⁻¹:=by simp [c]
  refine ⟨f,hf,hs,?_,?_,?_⟩
  · change (w:L)∈fermionicSector idx
    rw [he,Submodule.coe_smul]
    exact (fermionicSector idx).smul_mem _ hanti
  · change ‖(w:L)‖=1
    rw [he,Submodule.coe_smul,norm_smul,hcn,inv_mul_cancel₀ hj.ne']
  · change (⟪(w:L),A w⟫_ℂ).re<E+ε
    rw [he,Submodule.coe_smul]
    change (⟪c • (v j:L),A.toFun (c • v j)⟫_ℂ).re<E+ε
    rw [map_smul,inner_smul_left,inner_smul_right]
    have hc:c=(‖(v j:L)‖⁻¹:ℝ):=by simp [c]
    rw [hc,Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,Complex.re_ofReal_mul]
    have hsq:‖(v j:L)‖⁻¹*‖(v j:L)‖⁻¹=(‖(v j:L)‖^2)⁻¹:=by ring
    change (‖(v j:L)‖⁻¹*‖(v j:L)‖⁻¹)*(⟪(v j:L),A (v j)⟫_ℂ).re<E+ε
    rw [hsq,mul_comm,←div_eq_mul_inv]
    exact hr

end
end ScottKinetic
#print axioms ScottKinetic.normalized_fermionic_compact_trial
