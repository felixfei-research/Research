import LondonActualAssembledFixedDefectField
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {J:Type*}[Fintype J][DecidableEq J]
variable {Z:Type*}[MeasurableSpace Z]

/-- Joint measurability of the true signed density, Coulomb potential,
Coulomb energy and twice-smoothed potential for arbitrary measurable
defect positions. This is the actual parameter dependence needed for
conditioning on physical spectator electrons. -/
theorem actual_london_moving_defect_measurable (ζ:E→ℝ)(hζ:Measurable ζ)
    (z:J→Z→E)(hz:∀j,Measurable (z j))(r w:J→ℝ)(T:ℝ)(y:E):
    let ρ:=fun q:Z=>londonSignedDensity ζ w (fun j=>z j q) r Finset.univ
    let Φ:=fun q:Z=>londonChargePotential μ (ρ q)
    let D:=fun q:Z=>londonCoulombEnergy μ (ρ q)
    (Measurable (fun p:Z×E=>ρ p.1 p.2)) ∧
    (Measurable (fun p:Z×E=>Φ p.1 p.2)) ∧ Measurable D ∧
    Measurable (fun p:Z×E=>londonPhysicalDefectPotential μ ζ (Φ p.1) T y p.2):=by
  intro ρ Φ D
  have hρ:Measurable (fun p:Z×E=>ρ p.1 p.2):=by
    unfold ρ londonSignedDensity
    apply Finset.measurable_sum
    intro j _
    unfold londonBlob
    fun_prop
  have hΦ:Measurable (fun p:Z×E=>Φ p.1 p.2):=by
    let H:=fun p:(Z×E)×E=>ρ p.1.1 p.2*londonCoulombKernel p.1.2 p.2
    have hH:Measurable H:=by
      unfold H londonCoulombKernel
      exact (hρ.comp (measurable_fst.fst.prodMk measurable_snd)).mul (by fun_prop)
    exact (hH.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  have hD:Measurable D:=by
    let H:=fun p:Z×(E×E)=>ρ p.1 p.2.1*londonCoulombKernel p.2.1 p.2.2*ρ p.1 p.2.2
    have hH:Measurable H:=by
      unfold H londonCoulombKernel
      exact ((hρ.comp (measurable_fst.prodMk measurable_snd.fst)).mul (by fun_prop)).mul
        (hρ.comp (measurable_fst.prodMk measurable_snd.snd))
    exact (hH.stronglyMeasurable.integral_prod_right' (ν:=μ.prod μ)).measurable.const_mul _
  refine ⟨hρ,hΦ,hD,?_⟩
  have hSmooth:Measurable (fun p:Z×E=>londonSmoothedComponent μ ζ T (Φ p.1) p.2):=by
    let H:=fun p:(Z×E)×E=>londonBlob ζ p.1.2 T p.2*Φ p.1.1 p.2
    have hH:Measurable H:=by
      unfold H londonBlob
      exact (by fun_prop : Measurable (fun p:(Z×E)×E=>(T^3)⁻¹*ζ (T⁻¹ • (p.2-p.1.2)))).mul
        (hΦ.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hH.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  unfold londonPhysicalDefectPotential
  exact (hSmooth.comp (measurable_fst.prodMk measurable_const)).sub
    (hSmooth.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))

/-- Uniform (configuration-independent) finite bounds on actual
moving signed-charge Coulomb energy and on the smoothed neutral
potential. The bounds are used only for absolute integrability in the
spectator Fubini argument, not as the sharp lower-bound error. -/
theorem actual_london_moving_defect_uniform_bounds (hDim:Module.finrank ℝ E=3)
    (p:LondonRadialNormalizedBlob μ)(z:J→E)(r w:J→ℝ)(hr:∀j,0<r j)(T:ℝ)(hT:0<T)(y:E):
    let ρ:=londonSignedDensity p.ζ w z r Finset.univ
    let Φ:=londonChargePotential μ ρ
    let D:=londonCoulombEnergy μ ρ
    let A:=fun j=>|w j| *(r j)⁻¹*(1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1))
    |D|≤(1/2:ℝ)*(∑j:J,|w j|)*(∑j:J,A j) ∧
    (∀x:E,|londonPhysicalDefectPotential μ p.ζ Φ T y x|≤2*(∑j:J,A j)):=by
  intro ρ Φ D A
  have hcap(x:E):p.ζ x≤p.B:=by simpa [Real.norm_of_nonneg (p.positive x)] using p.bound x
  have hI(i j:J):= (actual_london_smear_pair_bound μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap (z i) (z j) (hr i) (hr j)).1
  have hAi(j:J):0≤A j:=by unfold A;have :=hr j;have :=p.Bnonnegative;positivity
  have hP(i j:J):|w i*w j*londonSmearPair μ p.ζ (z i) (z j) (r i) (r j)|≤|w i| *A j:=by
    have H:=actual_london_smear_pair_bound μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap (z i) (z j) (hr i) (hr j)
    rw [abs_mul,abs_mul,abs_of_nonneg H.2.1]
    unfold A
    rw [←mul_assoc,←mul_assoc]
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left H.2.2 (mul_nonneg (abs_nonneg (w i)) (abs_nonneg (w j))))
  have hE:D=(1/2:ℝ)*(∑i:J,∑j:J,w i*w j*londonSmearPair μ p.ζ (z i) (z j) (r i) (r j)):=
    actual_london_signed_charge_energy μ p.ζ w z r hI Finset.univ
  have hD:|D|≤(1/2:ℝ)*(∑j:J,|w j|)*(∑j:J,A j):=by
    rw [hE,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑i:J,|∑j:J,w i*w j*londonSmearPair μ p.ζ (z i) (z j) (r i) (r j)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i:J,∑j:J,|w i*w j*londonSmearPair μ p.ζ (z i) (z j) (r i) (r j)|:=Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
      _≤∑i:J,∑j:J,|w i| *A j:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hP i j))
      _=(∑i:J,|w i|)*(∑j:J,A j):=by simp_rw [←Finset.mul_sum];rw [Finset.sum_mul]
  have hPhiC:Continuous Φ:=(actual_london_signed_potential_field μ hDim p.ζ p.g p.continuousζ p.continuousg p.derivative p.integrableζ p.integrableg
      p.Bnonnegative p.Cnonnegative p.bound p.gradbound p.supportζ p.supportg w z r hr Finset.univ).1
  have hPhi(x:E):|Φ x|≤∑j:J,A j:=by
    rw [show Φ x=∑j:J,w j*londonSmearPotential μ p.ζ (z j) (r j) x from
      actual_london_signed_potential_source_sum μ hDim p.ζ p.continuousζ p.integrableζ p.mass p.positive p.Bnonnegative hcap w z r hr Finset.univ x]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    have H:=actual_london_smear_potential_bound μ hDim p.ζ p.continuousζ.measurable p.integrableζ p.mass p.positive p.Bnonnegative hcap x (z j) (hr j)
    rw [abs_mul,abs_of_nonneg H.2.1]
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left H.2.2 (abs_nonneg _)
  exact ⟨hD,actual_london_single_source_potential_bound μ hDim p.ζ Φ p.integrableζ p.mass p.positive hPhiC hT
    (Finset.sum_nonneg (fun j _=>hAi j)) hPhi y⟩
#print axioms actual_london_moving_defect_measurable
#print axioms actual_london_moving_defect_uniform_bounds
end
end LondonLower
