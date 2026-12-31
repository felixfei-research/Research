import SemidiskGraphComposition
import SemidiskInteriorPositivity
noncomputable section
open Set Filter MeasureTheory Metric EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical
set_option maxHeartbeats 2000000

theorem actual_graph_abs_mass {Ω:Set Point} (u:H10 Ω):
    ∃ v:H10 Ω,‖v‖≤‖u‖ ∧ (mass Ω v:Point→ℝ)=ᵐ[volume] fun p=>|mass Ω u p|:=by
  let m:=mass Ω u
  let g:=grad Ω u
  have H(n:ℕ):∃ v:H10 Ω,((mass Ω v:Point→ℝ)=ᵐ[volume] smoothAbs (absDelta n)∘m) ∧
      ((grad Ω v:Point→EuclideanSpace ℝ (Fin 2))=ᵐ[volume]
      fun p=>deriv (smoothAbs (absDelta n)) (m p) • g p):=by
    have hS:=smoothAbs_contDiff (absDelta_pos n)
    have hD(x:ℝ):|deriv (smoothAbs (absDelta n)) x|≤1:=by
      rw [(smoothAbs_deriv (absDelta_pos n) x).deriv];exact smoothAbs_deriv_bound (absDelta_pos n) x
    have hL:LipschitzWith 1 (smoothAbs (absDelta n)):=
      lipschitzWith_of_nnnorm_deriv_le (hS.differentiable (by simp)) (fun x=>by exact_mod_cast hD x)
    exact graph_comp u _ hS (smoothAbs_zero (absDelta_pos n)) 1 (by norm_num) hD
      (fun x y=>by simpa [Real.dist_eq] using hL.dist_le_mul x y)
  choose v hm hg using H
  have hBound(n:ℕ):‖v n‖≤‖u‖:=by
    have hmB:‖mass Ω (v n)‖≤‖m‖:=by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hm n] with p hp
      rw [hp,Function.comp_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (smoothAbs_bounds (absDelta_pos n) (m p)).1]
      exact (smoothAbs_bounds (absDelta_pos n) (m p)).2.1
    have hgB:‖grad Ω (v n)‖≤‖g‖:=by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hg n] with p hp
      rw [hp,norm_smul,Real.norm_eq_abs,(smoothAbs_deriv (absDelta_pos n) (m p)).deriv]
      exact mul_le_of_le_one_left (norm_nonneg _) (smoothAbs_deriv_bound (absDelta_pos n) _)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [graph_norm,graph_norm]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hmB 2) (pow_le_pow_left₀ (norm_nonneg _) hgB 2)
  have hmLp:MemLp (fun p=>|m p|) 2 volume:=(Lp.memLp m).abs
  let M:=hmLp.toLp (fun p=>|m p|)
  have hmass:Tendsto (fun n=>mass Ω (v n)) atTop (𝓝 M):=by
    have hM:(M:Point→ℝ)=ᵐ[volume] fun p=>|m p|:=hmLp.coeFn_toLp
    have H':Tendsto (fun n=>∫ p,((mass Ω (v n)) p-M p)^2) atTop (𝓝 0):=by
      rw [show (0:ℝ)=∫p:Point,(0:ℝ) by simp]
      apply tendsto_integral_of_dominated_convergence (fun p=>(m p)^2)
      · intro n;exact ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).pow 2
      · exact (Lp.memLp m).integrable_sq
      · intro n
        filter_upwards [hm n,hM] with p hp hq
        rw [hp,hq,Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        rw [←sq_abs (smoothAbs (absDelta n) (m p)-|m p|),←sq_abs (m p)]
        apply pow_le_pow_left₀ (abs_nonneg _) _ 2
        have H:=smoothAbs_bounds (absDelta_pos n) (m p)
        rw [abs_of_nonpos (sub_nonpos.mpr H.2.1)]
        linarith [H.1]
      · have hAll:∀ᵐ p ∂(volume:Measure Point),∀ n,mass Ω (v n) p=smoothAbs (absDelta n) (m p):=ae_all_iff.mpr hm
        filter_upwards [hAll,hM] with p hp hq
        have ht:Tendsto (fun n=>smoothAbs (absDelta n) (m p)) atTop (𝓝 |m p|):=by
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n=>|m p|-absDelta n) (h:=fun _=>|m p|)
          · simpa using tendsto_const_nhds.sub absDelta_tendsto
          · exact tendsto_const_nhds
          · exact fun n=>(smoothAbs_bounds (absDelta_pos n) (m p)).2.2
          · exact fun n=>(smoothAbs_bounds (absDelta_pos n) (m p)).2.1
        simp only [hp,hq]
        simpa using (ht.sub (tendsto_const_nhds (x:=|m p|))).pow 2
    have hId(n:ℕ):‖mass Ω (v n)-M‖^2=∫ p,(mass Ω (v n) p-M p)^2:=by
      rw [endo_Lp_norm_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (mass Ω (v n)) M] with p hp
      rw [hp];rfl
    simp_rw [←hId] at H'
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp H'
  obtain ⟨w,φ,hφ,hw,hlim⟩:=endo_hilbert_weak_subseq v ‖u‖ hBound
  have hMlim:=hmass.comp hφ.tendsto_atTop
  have he:mass Ω w=M:=by
    let L:PlaneMass→L[ℝ]ℝ:=innerSL ℝ (mass Ω w-M)
    have hA:=hlim (L.comp (mass Ω))
    have hB:=L.continuous.continuousAt.tendsto.comp hMlim
    have heq:=tendsto_nhds_unique hA hB
    have hz:L (mass Ω w-M)=0:=by rw [map_sub];exact sub_eq_zero.mpr heq
    change ⟪mass Ω w-M,mass Ω w-M⟫_ℝ=0 at hz
    rw [real_inner_self_eq_norm_sq] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  refine ⟨w,hw,?_⟩
  rw [he]
  exact hmLp.coeFn_toLp

#print axioms actual_graph_abs_mass
end SemidiskPhysical
