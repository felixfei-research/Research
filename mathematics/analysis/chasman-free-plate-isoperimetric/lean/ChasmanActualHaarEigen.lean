import ChasmanActualBallWeakEigen

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

lemma plate_ball_pair_weight {d:ℕ}(w:ℝ)(a b:(Fin d→ℝ)→ℝ):
    plateBallPair (fun x=>w*a x) b=w*plateBallPair a b:=by
  unfold plateBallPair
  simp_rw [mul_assoc,integral_const_mul]

lemma plate_ball_average_pair_integrable {d:ℕ}{Y:Type*}[MeasurableSpace Y]
    (ν:Measure Y)[IsProbabilityMeasure ν](A:Y→(Fin d→ℝ)→ℝ)
    (hA:MemLp (fun z:Y×(Fin d→ℝ)=>A z.1 z.2) 2 (ν.prod (volume.restrict (actualOriginBall d))))
    (g:(Fin d→ℝ)→ℝ)(hg:MemLp g 2 (volume.restrict (actualOriginBall d))):
    Integrable (fun R=>plateBallPair (A R) g) ν ∧
    plateBallPair (plateProbabilityAverage ν A) g=∫R,plateBallPair (A R) g ∂ν:=by
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have H:Integrable (fun z:Y×(Fin d→ℝ)=>A z.1 z.2*g z.2) (ν.prod μ):=
    hA.integrable_mul (hg.comp_snd ν)
  exact ⟨H.integral_prod_left,plate_probability_average_pair ν μ A hA g hg⟩

lemma plate_ball_bilinear_weight {d:ℕ}(σ τ w:ℝ)
    (G g:Fin d→(Fin d→ℝ)→ℝ)(H h:Fin d→Fin d→(Fin d→ℝ)→ℝ):
    plateBallBilinear σ τ (fun j x=>w*G j x) g (fun j k x=>w*H j k x) h=
      w*plateBallBilinear σ τ G g H h:=by
  unfold plateBallBilinear
  simp_rw [plate_ball_pair_weight,←Finset.mul_sum]
  ring

lemma plate_haar_bilinear_interchange {d:ℕ}{σ τ:ℝ}
    {w:PlateOG d→ℝ}{C:ℝ}(hw:Measurable w)(hC:0≤C)(hwb:∀R,|w R|≤C)
    {F f:(Fin d→ℝ)→ℝ}{G g:Fin d→(Fin d→ℝ)→ℝ}{H h:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (T:PlateWeakH2 (actualOriginBall d) F G H)(U:PlateWeakH2 (actualOriginBall d) f g h)
    (hF:Measurable F)(hG:∀j,Measurable (G j))(hH:∀j k,Measurable (H j k)):
    plateBallBilinear σ τ (plateHaarAvgG w G) g (plateHaarAvgH w H) h=
      ∫R,plateBallBilinear σ τ (fun j=>plateHaarRotG w G j R) g (fun j k=>plateHaarRotH w H j k R) h ∂(plateOGHaar d):=by
  let ν:=plateOGHaar d
  obtain ⟨hFL,hGL,hHL⟩:=plate_weighted_ortho_families_memLp w hw hC hwb T hF hG hH
  let P(j k:Fin d)(R:PlateOG d):ℝ:=plateBallPair (plateHaarRotH w H j k R) (h j k)
  let Q(j k:Fin d)(R:PlateOG d):ℝ:=plateBallPair (plateHaarRotH w H j j R) (h k k)
  let L(j:Fin d)(R:PlateOG d):ℝ:=plateBallPair (plateHaarRotG w G j R) (g j)
  have IP(j k:Fin d):Integrable (P j k) ν:=
    (plate_ball_average_pair_integrable ν (plateHaarRotH w H j k) (hHL j k) (h j k) (U.2.2.1 j k)).1
  have IQ(j k:Fin d):Integrable (Q j k) ν:=
    (plate_ball_average_pair_integrable ν (plateHaarRotH w H j j) (hHL j j) (h k k) (U.2.2.1 k k)).1
  have IL(j:Fin d):Integrable (L j) ν:=
    (plate_ball_average_pair_integrable ν (plateHaarRotG w G j) (hGL j) (g j) (U.2.1 j)).1
  have EP(j k:Fin d):(∫R,P j k R ∂ν)=plateBallPair (plateHaarAvgH w H j k) (h j k):=
    (plate_ball_average_pair_integrable ν (plateHaarRotH w H j k) (hHL j k) (h j k) (U.2.2.1 j k)).2.symm
  have EQ(j k:Fin d):(∫R,Q j k R ∂ν)=plateBallPair (plateHaarAvgH w H j j) (h k k):=
    (plate_ball_average_pair_integrable ν (plateHaarRotH w H j j) (hHL j j) (h k k) (U.2.2.1 k k)).2.symm
  have EL(j:Fin d):(∫R,L j R ∂ν)=plateBallPair (plateHaarAvgG w G j) (g j):=
    (plate_ball_average_pair_integrable ν (plateHaarRotG w G j) (hGL j) (g j) (U.2.1 j)).2.symm
  let PS(R:PlateOG d):ℝ:=∑j,∑k,P j k R
  let QS(R:PlateOG d):ℝ:=∑j,∑k,Q j k R
  let LS(R:PlateOG d):ℝ:=∑j,L j R
  have ipj(j:Fin d):Integrable (fun R=>∑k,P j k R) ν:=integrable_finset_sum _ (fun k _=>IP j k)
  have iqj(j:Fin d):Integrable (fun R=>∑k,Q j k R) ν:=integrable_finset_sum _ (fun k _=>IQ j k)
  have I₁:Integrable PS ν:=integrable_finset_sum _ (fun j _=>ipj j)
  have I₂:Integrable QS ν:=integrable_finset_sum _ (fun j _=>iqj j)
  have I₃:Integrable LS ν:=integrable_finset_sum _ (fun j _=>IL j)
  have E₁:(∫R,PS R ∂ν)=∑j,∑k,plateBallPair (plateHaarAvgH w H j k) (h j k):=by
    change (∫R,∑j,∑k,P j k R ∂ν)=_
    rw [integral_finset_sum _ (fun j _=>ipj j)]
    apply Finset.sum_congr rfl;intro j hj
    rw [integral_finset_sum _ (fun k _=>IP j k)]
    exact Finset.sum_congr rfl (fun k _=>EP j k)
  have E₂:(∫R,QS R ∂ν)=∑j,∑k,plateBallPair (plateHaarAvgH w H j j) (h k k):=by
    change (∫R,∑j,∑k,Q j k R ∂ν)=_
    rw [integral_finset_sum _ (fun j _=>iqj j)]
    apply Finset.sum_congr rfl;intro j hj
    rw [integral_finset_sum _ (fun k _=>IQ j k)]
    exact Finset.sum_congr rfl (fun k _=>EQ j k)
  have E₃:(∫R,LS R ∂ν)=∑j,plateBallPair (plateHaarAvgG w G j) (g j):=by
    change (∫R,∑j,L j R ∂ν)=_
    rw [integral_finset_sum _ (fun j _=>IL j)]
    exact Finset.sum_congr rfl (fun j _=>EL j)
  have EE:(∫R,(1-σ)*PS R+σ*QS R+τ*LS R ∂ν)=
    (1-σ)*(∫R,PS R ∂ν)+σ*(∫R,QS R ∂ν)+τ*(∫R,LS R ∂ν):=by
    calc
      _ = (∫R,(1-σ)*PS R+σ*QS R ∂ν)+(∫R,τ*LS R ∂ν):=integral_add ((I₁.const_mul (1-σ)).add (I₂.const_mul σ)) (I₃.const_mul τ)
      _ = ((∫R,(1-σ)*PS R ∂ν)+(∫R,σ*QS R ∂ν))+(∫R,τ*LS R ∂ν):=by
        congr 1
        exact integral_add (I₁.const_mul (1-σ)) (I₂.const_mul σ)
      _ = _ :=by simp only [integral_const_mul]
  unfold plateBallBilinear
  change _=(∫R,(1-σ)*PS R+σ*QS R+τ*LS R ∂ν)
  rw [EE,E₁,E₂,E₃]

/-- Every bounded measurable Haar average of the rotated first
Rayleigh minimizer is still in the actual weak first eigenspace.
In particular the unweighted and trace-weighted components have the
same physical Rayleigh quotient whenever their mass is nonzero. -/
theorem plate_haar_average_first_eigen {d:ℕ}{σ τ:ℝ}
    (hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (w:PlateOG d→ℝ)(hw:Measurable w){C:ℝ}(hC:0≤C)(hwb:∀R,|w R|≤C)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    PlateBallWeakFirstEigen σ τ (plateHaarAvgF w T.F) (plateHaarAvgG w T.G) (plateHaarAvgH w T.H):=by
  intro f g h U hm
  let ν:=plateOGHaar d
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hL:MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotF w T.F z.1 z.2) 2
    (ν.prod (volume.restrict (actualOriginBall d))):=(plate_weighted_ortho_families_memLp w hw hC hwb T.weak hF hG hH).1
  have hPair:plateBallPair (plateHaarAvgF w T.F) f=∫R,plateBallPair (plateHaarRotF w T.F R) f ∂ν:=
    (plate_ball_average_pair_integrable ν _ hL f U.1).2
  rw [plate_haar_bilinear_interchange hw hC hwb T.weak U hF hG hH,hPair]
  change (∫R,plateBallBilinear σ τ (fun j=>plateHaarRotG w T.G j R) g
    (fun j k=>plateHaarRotH w T.H j k R) h ∂ν)=ω*∫R,plateBallPair (plateHaarRotF w T.F R) f ∂ν
  rw [←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall (fun R=>?_)
  have hE:=plate_normalized_first_weak_eigen hτ hσ hσ' (PlateBallNormalizedTrial.rotate R⁻¹ T)
    ((plate_ortho_trial_energy R⁻¹ σ τ T).trans hMin) f g h U hm
  change plateBallBilinear σ τ (plateRotGrad R⁻¹ T.G) g (plateRotHess R⁻¹ T.H) h=
    ω*plateBallPair (plateRotFun R⁻¹ T.F) f at hE
  unfold plateHaarRotG plateHaarRotH plateHaarRotF
  change plateBallBilinear σ τ (fun j x=>w R*plateRotGrad R⁻¹ T.G j x) g
    (fun j k x=>w R*plateRotHess R⁻¹ T.H j k x) h=ω*plateBallPair (fun x=>w R*plateRotFun R⁻¹ T.F x) f
  rw [plate_ball_bilinear_weight,plate_ball_pair_weight,hE]
  ring

#print axioms plate_haar_bilinear_interchange
#print axioms plate_haar_average_first_eigen
end
end ChasmanFreePlate
