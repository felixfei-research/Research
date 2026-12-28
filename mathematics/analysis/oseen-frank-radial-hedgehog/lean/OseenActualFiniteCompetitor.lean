import OseenActualIntegrability
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

-- A negative time-averaged flat profile yields strict lowering at a genuine
-- finite integer frequency using the explicit piecewise linear equatorial
-- taper. No angular or time integrability, approximation, or limiting sign
-- assumptions remain; the only energy input is the negative flat time integral.
theorem finiteAngularCompetitor (T : TimeData) (K0 : ℝ) (hK0:0≤K0)
    (hT:MeasurableTimeData T)
    (htime:∀ t>0, |T.a t|≤K0 ∧ |T.d t|≤K0 ∧ |T.b t|≤K0 ∧ |T.bp t|≤K0 ∧ |T.b t|≤5/8)
    (hnegative:flatJ T<0) :
    ∃ (l0 l r r0 : ℝ) (n : ℕ), 0<l0 ∧ l0<l ∧ l<r ∧ r<r0 ∧ r0<Real.pi ∧ 2≤n ∧
      physicalAngularEnergy T (taper l0 l r r0) (taperSlope l0 l r r0) (n:ℝ) (Real.pi/2) l0 r0 < 0 := by
  let J := flatJ T
  let M := flatBound K0
  have hM : 0≤M := flatBound_nonneg K0
  obtain ⟨l0,l,r,r0,hp0,hl0,hlr,hr0,hp1,hW,hcot,hcurv,htrans⟩ :=
    equatorialCoreChoice J M hnegative hM
  let h := taper l0 l r r0
  let hp := taperSlope l0 l r r0
  let K := max (2*Real.pi) (max K0 (max 1 (|1/(l-l0)|+|1/(r0-r)|)))
  have hKπ : 2*Real.pi≤K := le_max_left _ _
  have hK0' : K0≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hK1 : 1≤K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKp : |1/(l-l0)|+|1/(r0-r)| ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hh (θ : ℝ) : |h θ|≤1 := by
    obtain ⟨h1,h2⟩ := taperBounds l0 l r r0 hl0 hlr hr0 θ
    change |taper l0 l r r0 θ|≤1
    rw [abs_of_nonneg h1]; exact h2
  have hhp (θ : ℝ) : |hp θ|≤K := (taperSlopeBound l0 l r r0 θ).trans hKp
  have hhcore : ∀ θ∈Icc l r,h θ=1 := fun θ hx => taperCore l0 l r r0 hl0 θ hx
  let η := min 1 (-J/8)
  have hJp : 0 < -J := neg_pos.mpr hnegative
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η≤1 := min_le_left _ _
  have hηJ : η≤-J/8 := min_le_right _ _
  obtain ⟨δ,hδ,hu⟩ := uniformAllPhase K η hKπ hη
  let Q := 2*M*(2*Real.pi)*(2+|r-l|)
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hJW : 0<(-J)*coreWeight l r := mul_pos hJp hW
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (max δ⁻¹ (8*Q/((-J)*coreWeight l r))))
  have hN2 : (2:ℝ)<n := (le_max_left _ _).trans_lt hn
  have hN0 : (0:ℝ)<n := by linarith
  have hn2 : 2≤n := by exact_mod_cast hN2.le
  have hNδ : δ⁻¹<(n:ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hNQ : 8*Q/((-J)*coreWeight l r)<(n:ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have he1 : |(n:ℝ)⁻¹|≤1/2 := by
    rw [abs_of_pos (inv_pos.mpr hN0)]
    simpa [one_div] using (inv_le_inv₀ hN0 (by norm_num : 0<(2:ℝ))).2 hN2.le
  have he2 : |(n:ℝ)⁻¹|<δ := by
    rw [abs_of_pos (inv_pos.mpr hN0)]
    exact (inv_lt_comm₀ hN0 hδ).2 hNδ
  have herror : (2*flatBound K0*(2*Real.pi)/(n:ℝ))*(2+|r-l|) ≤ (-J)*coreWeight l r/8 := by
    have hh := (div_lt_iff₀ hJW).mp hNQ
    apply (le_div_iff₀ (by norm_num : 0<(8:ℝ))).2
    have heq : (2*flatBound K0*(2*Real.pi)/(n:ℝ))*(2+|r-l|)*8 = 8*Q/(n:ℝ) := by dsimp [Q,M]; ring
    rw [heq]
    exact ((div_le_iff₀ hN0).2 (by nlinarith only [hh])).trans (le_refl _)
  have hs (θ : ℝ) (hθ:θ∈Icc l0 r0) : 0≤Real.sin θ :=
    (Real.sin_pos_of_pos_of_lt_pi (hp0.trans_le hθ.1) (hθ.2.trans_lt hp1)).le
  have htime3 : ∀ t>0, |T.a t|≤K0 ∧ |T.d t|≤K0 ∧ |T.b t|≤K0 := by
    intro t ht; obtain ⟨ha,hd,hb,_,_⟩ := htime t ht; exact ⟨ha,hd,hb⟩
  have herr : ∀ t>0, ∀ θ∈Icc l0 r0,
      |excess (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) (n:ℝ) (Real.pi/2) θ) (n:ℝ)⁻¹ -
        (flatExcess (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) (n:ℝ) (Real.pi/2) θ) +
        curvature (polarParams h hp (T.a t) (T.d t) (T.b t) (T.bp t) (n:ℝ) (Real.pi/2) θ))|≤η := by
    intro t ht θ hθ
    obtain ⟨ha,hd,hb,hbp,hb1⟩:=htime t ht
    exact (hu _ _ he1 he2 (hh θ) hb1 (hhp θ) (ha.trans hK0') (hd.trans hK0') (hbp.trans hK0') ((hcot θ hθ).trans hK1)).le
  have hhm : Measurable h := taper_measurable l0 l r r0
  have hhpm : Measurable hp := taperSlope_measurable l0 l r r0
  have hInt (t : ℝ) (ht : 0<t) (a b : ℝ) (hab:a≤b) (hsub:Icc a b ⊆ Icc l0 r0) :
      IntervalIntegrable (angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) (n:ℝ) (Real.pi/2)) volume a b := by
    obtain ⟨ha,hd,hb⟩ := htime3 t ht
    apply boundedAngularIntegrable _ (M+8+η) a b hab (angularDensity_measurable h hp _ _ _ _ _ _ hhm hhpm)
    intro θ hθ
    exact angularDensity_abs_bound h hp _ _ _ _ _ _ _ _ _ hK0 ha hd hb (hh θ) (hcot θ (hsub hθ)) (herr t ht θ (hsub hθ))
  have hInt3 : ∀ t>0, IntervalIntegrable (angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) (n:ℝ) (Real.pi/2)) volume l0 l ∧
      IntervalIntegrable (angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) (n:ℝ) (Real.pi/2)) volume l r ∧
      IntervalIntegrable (angularDensity h hp (T.a t) (T.d t) (T.b t) (T.bp t) (n:ℝ) (Real.pi/2)) volume r r0 := by
    intro t ht
    refine ⟨hInt t ht l0 l hl0.le ?_,hInt t ht l r hlr.le ?_,hInt t ht r r0 hr0.le ?_⟩
    · intro θ hx; exact ⟨hx.1,hx.2.trans (hlr.le.trans hr0.le)⟩
    · intro θ hx; exact ⟨hl0.le.trans hx.1,hx.2.trans hr0.le⟩
    · intro θ hx; exact ⟨(hl0.le.trans hlr.le).trans hx.1,hx.2⟩
  have hflatInt := weightedFlatIntegrable T K0 hK0 hT htime3
  have hlr0 : l0≤r0 := hl0.le.trans (hlr.le.trans hr0.le)
  have hengInt := timedAngular_integrable T h hp (n:ℝ) (Real.pi/2) l0 r0 η K0 hlr0 hK0 hT hhm hhpm htime3 (fun θ _ => hh θ) hcot herr
  have hupper := finiteFrequencyEnergyUpper T h hp (n:ℝ) (Real.pi/2) l0 l r r0 (-J/8) η K0 hN0 hK0 hη.le
    hl0.le hlr.le hr0.le htime3 hs (fun θ _ => hh θ) hhcore hcot hcurv herr hInt3 hflatInt hengInt
  have htrans' : (flatBound K0+8+η)*((l-l0)+(r0-r))≤(-J)*coreWeight l r/8 := by
    apply le_trans _ htrans
    apply mul_le_mul_of_nonneg_right _ (by linarith only [hl0,hr0])
    dsimp [M]; linarith only [hη1]
  have hηW := mul_le_mul_of_nonneg_left hηJ hW.le
  refine ⟨l0,l,r,r0,n,hp0,hl0,hlr,hr0,hp1,hn2,?_⟩
  change physicalAngularEnergy T h hp (n:ℝ) (Real.pi/2) l0 r0<0
  change physicalAngularEnergy T h hp (n:ℝ) (Real.pi/2) l0 r0 ≤
    coreWeight l r*(J+(-J/8)+η)+(2*flatBound K0*(2*Real.pi)/(n:ℝ))*(2+|r-l|)+(flatBound K0+8+η)*((l-l0)+(r0-r)) at hupper
  nlinarith only [hupper,htrans',herror,hηW,hJW]

#print axioms finiteAngularCompetitor
end OseenRecovery
