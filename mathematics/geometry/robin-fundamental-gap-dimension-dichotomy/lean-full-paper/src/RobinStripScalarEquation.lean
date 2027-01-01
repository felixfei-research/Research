import RobinStripProfiles
import RobinStripTailBounds
import RobinStripLocalAxialLimit
import RobinStripLocalSurplusLimit
import RobinLocalScaledTrialEquation
import RobinStripLocalPotentialLimit
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 4000000
def StripLimitData.odeCoefficient (s:StripLimitData) : ℝ→ℝ:=fun x=>s.q x-s.e₀+
  (s.a^2*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos s.k) y)^2)+s.surplus)/stripCosMass s.k
theorem strip_scalar_equation (s:StripLimitData) (P:StripProfiles s) (i:Fin 2):
    IntervalWeakDerivative s.J (P.B i) (fun x=>s.odeCoefficient x*s.A i x) := by
  intro g hg hgc hgS
  have h0:0∈s.J:=s.Jcore (by norm_num)
  obtain ⟨l,t,δ,hlt,hδ,hSupp,hIJ⟩:=compact_interval_trim s.J (tsupport g) s.Jopen s.Jconv h0 hgc.isCompact hgS
  have hI:Icc l t⊆s.J:=fun x hx=>hIJ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hs:∀ x∉Icc l t,g x=0:=fun x hx=>Function.notMem_support.mp (fun h=>hx (Ioo_subset_Icc_self (hSupp (subset_tsupport _ h))))
  obtain ⟨G,hG,hGb⟩:=continuous_compact_abs_bound hg.continuous hgc
  obtain ⟨N,C,hC,hS,hW,hPotential,hQ⟩:=strip_tail_bounds s hlt hδ hIJ
  let T:=s.tail N
  have hSs (n:ℕ) (x:ℝ) (hx:x∈Icc l t):localizedAxial (T.K n) (T.β n) (T.hβ n) x∈Ioo (0:ℝ) 1:=hS n x ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨v,V,W,hVm,hWm,hVL,hWL,hMass,hSlope,hD⟩:=localized_trial_seq T.K T.β T.hβ T.J T.Jopen T.a T.b T.k hlt hδ hIJ hg hgc hSupp
    T.hInterior T.hRoofPoint T.hFloorPoint T.hFreq hS hW
  have hM1:∀ᵐ x ∂(volume:Measure ℝ),x∈T.J→
      (∫ y in Ioo (0:ℝ) 1,stripCos T.k y*T.P 0 i (stripCoordinates T.a T.b (x,y)))=stripCosMass T.k*P.B i x ∧
      (∫ y in Ioo (0:ℝ) 1,deriv (stripCos T.k) y*T.P 0 i (stripCoordinates T.a T.b (x,y)))=
        -T.a*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos T.k) y)^2)*T.A i x:=by
    filter_upwards [P.hMom i] with x hx hJ
    exact ⟨(hx hJ).1,(hx hJ).2.1⟩
  have hM2:∀ᵐ x ∂(volume:Measure ℝ),x∈T.J→
      (∫ y in Ioo (0:ℝ) 1,(2*y-1)*T.P 1 i (stripCoordinates T.a T.b (x,y)))=
        (2*cos (T.k/2)-2*(∫ y in Ioo (0:ℝ) 1,stripCos T.k y))*T.A i x:=by
    filter_upwards [P.hMom i] with x hx hJ
    exact (hx hJ).2.2
  have H1:=strip_local_axial_limit T (P.B i) (P.hBL i) i hM1 hg hgc hgS v W hWm hWL
  have H2:=strip_local_potential_limit T i hlt hI hC hg hgc hSupp hSs (fun n x hx=>hPotential n i x hx) hQ v V hVm hVL (fun n=>(hMass n).2.1)
  have H3:=strip_local_surplus_limit T i hM2 hlt hδ hI hg hgc hSupp hSs hW hSlope hD
  have H:= (H1.add H2).add H3
  have H0 (n:ℕ):=local_scaled_trial_equation (T.K n) (E:=T.E n i) (T.hβ n) hlt.le (hSs n) (hW n)
    hg.continuous.measurable hG hGb hs (T.u n i) (v n) (T.hEigen n i) (hMass n)
  have HH:=H.congr (fun n=>(H0 n))
  have hLim:=tendsto_nhds_unique tendsto_const_nhds HH
  change (0:ℝ)= (stripCosMass s.k*(∫ x,deriv g x*P.B i x)+s.a^2*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos s.k) y)^2)*(∫ x,g x*s.A i x))+
    stripCosMass s.k*(∫ x,(s.q x-s.e₀)*g x*s.A i x)+T.surplus*(∫ x,g x*s.A i x) at hLim
  rw [show T.surplus=s.surplus from s.tail_surplus N] at hLim
  let m:=stripCosMass s.k
  let d:=s.a^2*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos s.k) y)^2)+s.surplus
  have hm:0<m:=strip_cos_mass_pos s.kBounds.1 s.kBounds.2
  have hgL:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hgc
  have hQL:MemLp (fun x=>(s.q x-s.e₀)*g x) 2 volume:=by
    apply (hgL.const_mul C).mono ((s.qmeas.sub measurable_const).mul hg.continuous.measurable).aestronglyMeasurable
    exact ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hC]
      by_cases hx:x∈Icc l t
      · exact mul_le_mul_of_nonneg_right (hQ x hx) (abs_nonneg _)
      · simp [hs x hx]
  have hInt:Integrable (fun x=>(s.q x-s.e₀)*g x*s.A i x) volume:=hQL.integrable_mul (s.hALp i)
  have hInt2:Integrable (fun x=>d/m*(g x*s.A i x)) volume:=(hgL.integrable_mul (s.hALp i)).const_mul _
  have hE:(∫ x,g x*(s.odeCoefficient x*s.A i x))=(∫ x,(s.q x-s.e₀)*g x*s.A i x)+(d/m)*(∫ x,g x*s.A i x):=by
    rw [←integral_const_mul,←integral_add hInt hInt2]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by unfold StripLimitData.odeCoefficient d m;ring
  rw [hE]
  apply (mul_left_cancel₀ hm.ne')
  have hmD:m*(d/m)=d:=by field_simp
  rw [mul_neg,mul_add,←mul_assoc,hmD]
  unfold m d at *
  linarith [hLim]
#print axioms strip_scalar_equation
end RobinFull
