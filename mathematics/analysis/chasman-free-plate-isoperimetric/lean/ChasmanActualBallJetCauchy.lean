import ChasmanActualBallParallelogram

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2200000

def PlateBallNormalizedTrial.diffEnergy {d:ℕ}(σ τ:ℝ)(T U:PlateBallNormalizedTrial d):ℝ:=
    ∫x in actualOriginBall d,plateWeakEnergy σ τ
      (fun j x=>T.G j x-U.G j x) (fun j k x=>T.H j k x-U.H j k x) x

lemma plate_ball_min_sequence_energyCauchy {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:ℕ→PlateBallNormalizedTrial d)
    (hL:CauchySeq (fun n=>(T n).weak.1.toLp (T n).F))
    (hE:Tendsto (fun n=>(T n).energy σ τ) atTop
      (𝓝 (plateFirstRayleigh (actualOriginBall d) σ τ))):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,(T m).diffEnergy σ τ (T n)<ε:=by
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hω:0<ω:=plate_actual_ball_rayleigh_positive hd hτ hσ hσ'
  intro ε hε
  have HE:∀ᶠ n:ℕ in atTop,(T n).energy σ τ<ω+ε/8:=
    (tendsto_order.1 hE).2 _ (by linarith)
  obtain ⟨N,hN⟩:=eventually_atTop.1 HE
  let δ:=min 1 (ε/(2*(ω+1)))
  have hδ:0<δ:=lt_min zero_lt_one (by positivity)
  obtain ⟨N',hN'⟩:=Metric.cauchySeq_iff.mp hL δ hδ
  refine ⟨max N N',?_⟩
  intro m hm n hn
  have hEm:=hN m ((le_max_left _ _).trans hm)
  have hEn:=hN n ((le_max_left _ _).trans hn)
  have hD:=hN' m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  let D:=dist ((T m).weak.1.toLp (T m).F) ((T n).weak.1.toLp (T n).F)
  change D<δ at hD
  have hD1:D≤1:=hD.le.trans (min_le_left _ _)
  have hD2:D≤ε/(2*(ω+1)):=hD.le.trans (min_le_right _ _)
  have hD0:0≤D:=dist_nonneg
  have hDsq:D^2≤D:=by nlinarith only [mul_nonneg hD0 (sub_nonneg.mpr hD1)]
  have hDb:D*(2*(ω+1))≤ε:=(le_div_iff₀ (by positivity)).mp hD2
  have hM:=plate_memLp_dist_sq (T m).weak.1 (T n).weak.1
  change D^2=_ at hM
  have H:=plate_ball_trial_diff_energy hτ.le hσ hσ' (T m) (T n)
  change (T m).diffEnergy σ τ (T n)≤_ at H
  rw [←hM] at H
  have Hsq:=mul_le_mul_of_nonneg_left hDsq hω.le
  change _<ε
  nlinarith only [H,hEm,hEn,hDb,Hsq,hD0]

theorem plate_ball_min_sequence_jets_cauchy {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:ℕ→PlateBallNormalizedTrial d)
    (hL:CauchySeq (fun n=>(T n).weak.1.toLp (T n).F))
    (hE:Tendsto (fun n=>(T n).energy σ τ) atTop
      (𝓝 (plateFirstRayleigh (actualOriginBall d) σ τ))):
    (∀j,CauchySeq (fun n=>((T n).weak.2.1 j).toLp ((T n).G j))) ∧
    (∀j k,CauchySeq (fun n=>((T n).weak.2.2.1 j k).toLp ((T n).H j k))) := by
  let c:=min (1-σ) (1+((d:ℝ)-1)*σ)
  have hc:0<c:=lt_min (sub_pos.mpr hσ) hσ'
  have hEc:=plate_ball_min_sequence_energyCauchy hd hτ hσ hσ' T hL hE
  have H(m n:ℕ):c*(∑j,∑k,∫x in actualOriginBall d,((T m).H j k x-(T n).H j k x)^2)+
      τ*(∑j,∫x in actualOriginBall d,((T m).G j x-(T n).G j x)^2)≤
      (T m).diffEnergy σ τ (T n):=
    plate_ball_integrated_coercive hτ.le hσ hσ' (plate_weakH2_ball_sub (T m).weak (T n).weak)
  have hNN(m n:ℕ):0≤∑j,∑k,∫x in actualOriginBall d,((T m).H j k x-(T n).H j k x)^2:=
    Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>integral_nonneg (fun x=>sq_nonneg _)))
  have hGG(m n:ℕ):0≤∑j,∫x in actualOriginBall d,((T m).G j x-(T n).G j x)^2:=
    Finset.sum_nonneg (fun j _=>integral_nonneg (fun x=>sq_nonneg _))
  constructor
  · intro j
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=hEc (τ*ε^2) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    have H1:(∫x in actualOriginBall d,((T m).G j x-(T n).G j x)^2)≤
        ∑i,∫x in actualOriginBall d,((T m).G i x-(T n).G i x)^2:=
      Finset.single_le_sum (f:=fun i:Fin d=>∫x in actualOriginBall d,((T m).G i x-(T n).G i x)^2) (fun i _=>integral_nonneg (fun x=>sq_nonneg _)) (Finset.mem_univ j)
    have H2:=mul_le_mul_of_nonneg_left H1 hτ.le
    have HD:=hN m hm n hn
    have HE:=H m n
    have H3:=mul_nonneg hc.le (hNN m n)
    have HG: (∫x in actualOriginBall d,((T m).G j x-(T n).G j x)^2)<ε^2:=by
      apply (mul_lt_mul_left hτ).mp
      nlinarith only [H2,HD,HE,H3]
    rw [←plate_memLp_dist_sq ((T m).weak.2.1 j) ((T n).weak.2.1 j)] at HG
    exact lt_of_not_ge (fun h=>not_lt_of_ge (pow_le_pow_left₀ hε.le h 2) HG)
  · intro j k
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=hEc (c*ε^2) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    have H1:(∫x in actualOriginBall d,((T m).H j k x-(T n).H j k x)^2)≤
        ∑l,∫x in actualOriginBall d,((T m).H j l x-(T n).H j l x)^2:=
      Finset.single_le_sum (f:=fun i:Fin d=>∫x in actualOriginBall d,((T m).H j i x-(T n).H j i x)^2) (fun i _=>integral_nonneg (fun x=>sq_nonneg _)) (Finset.mem_univ k)
    have H2:(∑l,∫x in actualOriginBall d,((T m).H j l x-(T n).H j l x)^2)≤
        ∑i,∑l,∫x in actualOriginBall d,((T m).H i l x-(T n).H i l x)^2:=
      Finset.single_le_sum (f:=fun i:Fin d=>∑l,∫x in actualOriginBall d,((T m).H i l x-(T n).H i l x)^2) (fun i _=>Finset.sum_nonneg (fun l _=>integral_nonneg (fun x=>sq_nonneg _))) (Finset.mem_univ j)
    have H3:=mul_le_mul_of_nonneg_left (H1.trans H2) hc.le
    have HD:=hN m hm n hn
    have HE:=H m n
    have HG:=mul_nonneg hτ.le (hGG m n)
    have HH:(∫x in actualOriginBall d,((T m).H j k x-(T n).H j k x)^2)<ε^2:=by
      apply (mul_lt_mul_left hc).mp
      nlinarith only [H3,HD,HE,HG]
    rw [←plate_memLp_dist_sq ((T m).weak.2.2.1 j k) ((T n).weak.2.2.1 j k)] at HH
    exact lt_of_not_ge (fun h=>not_lt_of_ge (pow_le_pow_left₀ hε.le h 2) HH)

#print axioms plate_ball_min_sequence_energyCauchy
#print axioms plate_ball_min_sequence_jets_cauchy
end
end ChasmanFreePlate
