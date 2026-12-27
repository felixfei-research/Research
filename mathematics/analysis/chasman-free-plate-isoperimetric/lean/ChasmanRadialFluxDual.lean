import ChasmanRadialFluxVector

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2400000

lemma plate_finite_pair_CS {ι X:Type*}[Fintype ι][MeasurableSpace X]
    (μ:Measure X)(a b:ι→X→ℝ)(ha:∀i,MemLp (a i) 2 μ)(hb:∀i,MemLp (b i) 2 μ):
    (∑i,∫x,a i x*b i x ∂μ)^2≤(∑i,∫x,a i x^2 ∂μ)*(∑i,∫x,b i x^2 ∂μ):=by
  let A(i:ι):=∫x,a i x^2 ∂μ
  let B(i:ι):=∫x,b i x^2 ∂μ
  let C (i:ι):=∫x,a i x*b i x ∂μ
  have hA(i:ι):0≤A i:=integral_nonneg (fun _=>sq_nonneg _)
  have hB(i:ι):0≤B i:=integral_nonneg (fun _=>sq_nonneg _)
  have HS(i:ι):|C i|≤Real.sqrt (A i)*Real.sqrt (B i):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (hA i),Real.sq_sqrt (hB i)]
    exact actual_plate_integral_square_CS μ (a i) (b i) (ha i) (hb i)
  have HB:|∑i,C i|≤∑i,Real.sqrt (A i)*Real.sqrt (B i):=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>HS i))
  have HH:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset ι)
    (fun i=>Real.sqrt (A i)) (fun i=>Real.sqrt (B i))
  simp_rw [Real.sq_sqrt (hA _),Real.sq_sqrt (hB _)] at HH
  have HB':(|∑i,C i|)^2≤(∑i,Real.sqrt (A i)*Real.sqrt (B i))^2:=
    pow_le_pow_left₀ (abs_nonneg _) HB 2
  rw [sq_abs] at HB'
  exact HB'.trans HH

/-- Every continuous, interior-supported radial probe of weighted mean
zero has an exact compact C¹ divergence flux. The true weak derivative
graph directly yields the improved radial dual gradient estimate, with
no derivative or smoothness requirement on the input function F. -/
theorem plate_weak_ball_radial_probe_dual {d:ℕ}(hd:2≤d)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j))
    (h:ℝ→ℝ)(hc:Continuous h){a b:ℝ}(ha:0<a)(hb:b<1)
    (hBelow:∀t,t≤a→h t=0)(hAbove:∀t,b≤t→h t=0)
    (hMean:(∫t in Ioc (0:ℝ) 1,plateRadialWeight d t*h t)=0):
    (∫x in actualOriginBall d,F x*h (actualRadius x))^2≤
      (∑j,∫x in actualOriginBall d,(G j x)^2)*
        ((∫x in actualOriginBall d,(h (actualRadius x))^2)/(2*((d:ℝ)+2))):=by
  let μ:=volume.restrict (actualOriginBall d)
  let ψ:=plateRadialFluxVec (d:=d) h
  have hψ(j:Fin d):ContDiff ℝ 1 (ψ j):=
    plate_radial_fluxVec_contDiff (by omega) hc ha hBelow j
  have hS(j:Fin d):HasCompactSupport (ψ j) ∧ tsupport (ψ j)⊆actualOriginBall d:=
    plate_radial_fluxVec_compact hc hb hAbove hMean j
  have hWL(j:Fin d):MemLp (ψ j) 2 μ:=by
    change MemLp (ψ j) 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall (hψ j).continuous
  have hDL(j:Fin d):MemLp (platePartial (ψ j) j) 2 μ:=by
    change MemLp (platePartial (ψ j) j) 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall (((hψ j).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hDiv:∀ᵐ x∂μ,(∑j,platePartial (ψ j) j x)=h (actualRadius x):=by
    letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
    filter_upwards [actual_pos_radius_ae μ (0:Fin d→ℝ)] with x hx
    rw [sub_zero] at hx
    exact plate_radial_fluxVec_divergence (by omega) hc ha hBelow x hx
  have E:(∫x,F x*h (actualRadius x) ∂μ)=-(∑j,∫x,G j x*ψ j x ∂μ):=by
    calc
      _=∫x,F x*(∑j,platePartial (ψ j) j x) ∂μ:=integral_congr_ae (hDiv.mono (fun x hx=>by change F x*h (actualRadius x)=F x*(∑j,platePartial (ψ j) j x);rw [hx]))
      _=∫x,∑j,F x*platePartial (ψ j) j x ∂μ:=by simp_rw [Finset.mul_sum]
      _=∑j,∫x,F x*platePartial (ψ j) j x ∂μ:=integral_finset_sum _ (fun j _=>hF.integrable_mul (hDL j))
      _=-(∑j,∫x,G j x*ψ j x ∂μ):=by
        rw [←Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j _=>hW j (ψ j) (hψ j) (hS j).1 (hS j).2)
  have HS:=plate_finite_pair_CS μ G ψ hG hWL
  have HMass:=plate_radial_fluxVec_mass (by omega:0<d) hc ha hBelow hMean
  have H0:0≤∑j,∫x,G j x^2 ∂μ:=Finset.sum_nonneg (fun j _=>integral_nonneg (fun _=>sq_nonneg _))
  have HP:=mul_le_mul_of_nonneg_left HMass H0
  change (∫x,F x*h (actualRadius x) ∂μ)^2≤_
  rw [E,neg_sq]
  exact HS.trans HP

#print axioms plate_finite_pair_CS
#print axioms plate_weak_ball_radial_probe_dual
end
end ChasmanFreePlate
