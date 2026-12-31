import SemidiskZeroLevelCutoff
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem grad_zero_on_level {Ω:Set Point} (u:H10 Ω) :
    ∀ᵐ z ∂(volume:Measure Point),mass Ω u z=0→grad Ω u z=0 := by
  have H(n:ℕ):∃ v:H10 Ω,
      (mass Ω v:Point→ℝ)=ᵐ[(volume:Measure Point)] zeroProbe (absDelta n) ∘ mass Ω u ∧
      (grad Ω v:Point→EuclideanSpace ℝ (Fin 2))=ᵐ[(volume:Measure Point)]
        fun z=>zeroProbeDeriv (absDelta n) (mass Ω u z) • grad Ω u z := by
    obtain ⟨v,hm,hg⟩:=graph_comp u (zeroProbe (absDelta n)) (zeroProbe_contDiff (absDelta_pos n))
      (zeroProbe_zero _) 1 (by norm_num)
      (fun x=>by rw [(zeroProbe_deriv (absDelta_pos n) x).deriv];exact zeroProbe_deriv_le (absDelta_pos n) x)
      (fun x y=>by simpa using zeroProbe_lip (absDelta_pos n) x y)
    refine ⟨v,hm,?_⟩
    filter_upwards [hg] with z hz
    rw [hz,(zeroProbe_deriv (absDelta_pos n) (mass Ω u z)).deriv]
  choose v hm hg using H
  let m:=mass Ω u
  let g:=grad Ω u
  have hmass : Tendsto (fun n=>mass Ω (v n)) atTop (𝓝 0) := by
    have H0:Tendsto (fun n=>∫ z,(zeroProbe (absDelta n) (m z))^2) atTop (𝓝 (∫ z:Point,(0:ℝ))) := by
      apply tendsto_integral_of_dominated_convergence (fun z=>(m z)^2)
      · intro n
        exact (((zeroProbe_contDiff (absDelta_pos n)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m)).pow 2)
      · exact (Lp.memLp m).integrable_sq
      · intro n
        filter_upwards with z
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (zeroProbe _ _),←sq_abs (m z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (zeroProbe_abs_le (absDelta_pos n) (m z)) 2
      · filter_upwards with z
        simpa using (zeroProbe_tendsto (m z)).pow 2
    have he(n:ℕ):‖mass Ω (v n)‖^2=∫ z,(zeroProbe (absDelta n) (m z))^2 := by
      rw [endo_Lp_norm_sq]
      apply integral_congr_ae
      filter_upwards [hm n] with z hz
      rw [hz];rfl
    simp_rw [←he,integral_zero] at H0
    have H1:=Real.continuous_sqrt.continuousAt.tendsto.comp H0
    have HH:Tendsto (fun n=>‖mass Ω (v n)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H1
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa)
  let c(n:ℕ):Point→ℝ:=fun z=>zeroProbeDeriv (absDelta n) (m z)
  let d:Point→ℝ:=fun z=>if m z=0 then 1 else 0
  have hcm(n:ℕ):AEStronglyMeasurable (c n) volume:=by
    have hc0:Continuous (zeroProbeDeriv (absDelta n)) := by
      unfold zeroProbeDeriv; exact Continuous.div (by fun_prop) (by fun_prop) (fun x=>pow_ne_zero _ (ne_of_gt (show 0<x^2+absDelta n^2 from add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos (absDelta_pos n)))))
    exact hc0.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m)
  have hdm:AEStronglyMeasurable d volume := by
    have hd0:Measurable (m:Point→ℝ):=(Lp.stronglyMeasurable m).measurable
    exact (measurable_const.indicator (measurableSet_eq_fun hd0 measurable_const)).aestronglyMeasurable
  have hcb(n:ℕ):∀ᵐ z ∂(volume:Measure Point),|c n z|≤1:=ae_of_all _ (fun z=>zeroProbe_deriv_le (absDelta_pos n) _)
  have hdb:∀ᵐ z ∂(volume:Measure Point),|d z|≤1:=ae_of_all _ (fun z=>by dsimp [d];split <;> norm_num)
  have hcl:∀ᵐ z ∂(volume:Measure Point),Tendsto (fun n=>c n z) atTop (𝓝 (d z)):=ae_of_all _ (fun z=>zeroProbe_deriv_tendsto (m z))
  let A:=boundedMul d hdm 1 (by norm_num) hdb g
  have hGlim:Tendsto (fun n=>grad Ω (v n)) atTop (𝓝 A) := by
    have he(n:ℕ):grad Ω (v n)=boundedMul (c n) (hcm n) 1 (by norm_num) (hcb n) g := by
      apply Lp.ext
      exact (hg n).trans (boundedMul_ae _ _ _ _ _ _).symm
    simp_rw [he]
    exact boundedMul_fixed_limit c d hcm hdm 1 (by norm_num) hcb hdb hcl g
  have hJ:Tendsto (fun n=>graphToProduct Ω (v n)) atTop (𝓝 ((0:PlaneMass),A)) := hmass.prodMk_nhds hGlim
  have hV:((0:PlaneMass),A)∈endoDirichletGraph Ω :=
    (endo_dirichlet_graph_closed Ω).mem_of_tendsto hJ (Eventually.of_forall (fun n=>(v n).property))
  let w:H10 Ω:=⟨WithLp.toLp 2 ((0:PlaneMass),A),hV⟩
  have hw:w=0 := mass_injective Ω (show mass Ω w=mass Ω 0 from (map_zero _).symm)
  have ha:A=0 := by change grad Ω w=0;rw [hw,map_zero]
  have he:=boundedMul_ae d hdm 1 (by norm_num) hdb g
  change (A:Point→EuclideanSpace ℝ (Fin 2))=ᵐ[(volume:Measure Point)] fun z=>d z • g z at he
  rw [ha] at he
  filter_upwards [he,Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 (volume:Measure Point)] with z hz h0 hz0
  rw [h0] at hz
  change 0=(if m z=0 then (1:ℝ) else 0) • g z at hz
  rw [if_pos hz0,one_smul] at hz
  exact hz.symm

#print axioms grad_zero_on_level
end SemidiskPhysical
