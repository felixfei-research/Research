import ChasmanAngularProbePair

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure MvPolynomial Finsupp
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_homogeneous_zero_eval {d:ℕ}{p:PlatePoly d}(hp:PlateHomogeneous d 0 p):
    ∃a:ℝ,∀x:Fin d→ℝ,eval x p=a:=by
  induction hp with
  | zero =>exact ⟨0,by simp⟩
  | add hp h'p IH IH'=>
    obtain ⟨a,ha⟩:=IH;obtain ⟨b,hb⟩:=IH'
    exact ⟨a+b,fun x=>by rw [map_add,ha,hb]⟩
  | monomial m a h =>
    have hm:m=0:=by
      ext i
      have H:m i≤∑j,m j:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.zero_apply];omega
    refine ⟨a,fun x=>?_⟩
    rw [hm];simp

lemma plate_exp_sum_one_single {d:ℕ}(m:Fin d→₀ℕ)(h:∑i,m i=1):
    ∃i:Fin d,m=Finsupp.single i 1:=by
  have H:∃i:Fin d,m i≠0:=by
    by_contra! hz
    simp [hz] at h
  obtain ⟨i,hi⟩:=H
  have H:m i≤∑j,m j:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)
  have hM:m i=1:=by omega
  have hSum:=Finset.sum_erase_add Finset.univ (fun j=>m j) (Finset.mem_univ i)
  change (∑j∈Finset.univ.erase i,m j)+m i=∑j,m j at hSum
  rw [hM,h] at hSum
  have hE:(∑j∈Finset.univ.erase i,m j)=0:=by omega
  refine ⟨i,?_⟩
  ext j
  by_cases hj:j=i
  · subst j;simp [hM]
  · have H:m j≤∑k∈Finset.univ.erase i,m k:=
      Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    rw [hE] at H
    simp [Finsupp.single_apply,Ne.symm hj,Nat.eq_zero_of_le_zero H]

lemma plate_homogeneous_one_eval {d:ℕ}{p:PlatePoly d}(hp:PlateHomogeneous d 1 p):
    ∃a:Fin d→ℝ,∀x:Fin d→ℝ,eval x p=∑i,a i*x i:=by
  induction hp with
  | zero =>exact ⟨fun _=>0,by simp⟩
  | add hp h'p IH IH' =>
    obtain ⟨a,ha⟩:=IH;obtain ⟨b,hb⟩:=IH'
    refine ⟨fun i=>a i+b i,fun x=>?_⟩
    rw [map_add,ha,hb]
    simp_rw [add_mul,Finset.sum_add_distrib]
  | monomial m a h =>
    obtain ⟨i,hm⟩:=plate_exp_sum_one_single m h
    refine ⟨fun j=>if j=i then a else 0,fun x=>?_⟩
    rw [hm,eval_monomial]
    simp [Finsupp.prod_single_index,mul_ite,ite_mul,Finset.sum_ite_eq']

theorem plate_first_harmonic_low_pair_zero {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k))
    (hP:(∫x in actualOriginBall d,(plateHaarAvgF (plateTraceWeight d) T.F x)^2)=0)
    (n:ℕ)(U:PlateHarmonicTerm d)(hlo:U.l<2):
    plateProbePair n T.F U.value=0:=by
  rcases Nat.lt_succ_iff.mp hlo |>.eq_or_lt with h1|h0
  · have hU:PlateHomogeneous d 1 U.h:=h1 ▸ U.hom
    obtain ⟨a,ha⟩:=plate_homogeneous_one_eval hU
    let ρ(j:Fin d)(r:ℝ):ℝ:=plateAngularCutoffProfile n (r^2)*(r^2)^U.k*a j*r
    have hρ:∀j,Measurable (ρ j):=by
      intro j;unfold ρ
      exact ((((plate_cutoff_profile_smooth n).continuous.measurable.comp (measurable_id.pow_const 2)).mul ((measurable_id.pow_const 2).pow_const U.k)).mul measurable_const).mul measurable_id
    have E:plateAngularProbe n U.value=plateDegreeOneFunction ρ:=by
      funext x
      unfold plateAngularProbe PlateHarmonicTerm.value plateAngularCutoff plateDegreeOneFunction
      rw [map_mul,map_pow,plate_poly_radius_eval,ha,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold ρ
      by_cases hx:actualRadius x=0
      · have hN:‖x‖=0:=le_antisymm ((actual_radius_dominates_norm x).trans_eq hx) (norm_nonneg x)
        have hz:x=0:=norm_eq_zero.mp hN
        simp [hz]
      · field_simp [hx]
    have hL:MemLp (plateDegreeOneFunction ρ) 2 (volume.restrict (actualOriginBall d)):=E ▸ plate_probe_ball_memLp n U.value
    unfold plateProbePair
    rw [E]
    exact plate_first_degree_one_orthogonal_if_zero T hF hP ρ hρ hL
  · have hl0:U.l=0:=by omega
    have hU:PlateHomogeneous d 0 U.h:=hl0 ▸ U.hom
    obtain ⟨a,ha⟩:=plate_homogeneous_zero_eval hU
    let f(r:ℝ):ℝ:=plateAngularCutoffProfile n (r^2)*(r^2)^U.k*a
    have hf:Measurable f:=by
      unfold f
      exact (((plate_cutoff_profile_smooth n).continuous.measurable.comp (measurable_id.pow_const 2)).mul ((measurable_id.pow_const 2).pow_const U.k)).mul measurable_const
    have E:plateAngularProbe n U.value=(fun x=>f (actualRadius x)):=by
      funext x
      unfold plateAngularProbe PlateHarmonicTerm.value plateAngularCutoff f
      rw [map_mul,map_pow,plate_poly_radius_eval,ha];ring
    have hL:MemLp (fun x:Fin d→ℝ=>f (actualRadius x)) 2 (volume.restrict (actualOriginBall d)):=E ▸ plate_probe_ball_memLp n U.value
    unfold plateProbePair
    rw [E]
    exact plate_first_radial_orthogonal hd hτ hσ hσ' T hMin hF hG hH f hf hL

#print axioms plate_homogeneous_one_eval
#print axioms plate_first_harmonic_low_pair_zero
end
end ChasmanFreePlate
