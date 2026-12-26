import LondonActualGroupedDefectGeometry
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 60000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_actual_local_shell_continuous (ℓ:ℝ):Continuous (londonIMSLocalShell ℓ:E→ℝ):=by
  obtain ⟨hχ,hχ',hD,h0,h1,hin,hout,hdout,hdin,hb⟩:=actual_london_upper_cutoff_properties
  unfold londonIMSLocalShell
  fun_prop

/-- Uniform all-occupancy local lower for the genuine physical
spinful Coulomb form. The field estimate, neutral C6 coefficient,
ionic half-repulsion, true Pauli chemical gap, and exterior
kinetic reference are assembled without an extensive remainder.
The only geometric inputs are those of the physical logarithmic
atomic/exterior cutoff partition. -/
theorem actual_london_grouped_uniform_lower
    (hDim:Module.finrank ℝ E=3)(hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)(p:LondonRadialNormalizedBlob μ){δ:ℝ}(hδ:0<δ):
    ∃R₀ d₀:ℝ,1<R₀ ∧ 0<d₀ ∧
    (∀s:ℝ,R₀≤s→0<24*Real.log s ∧ 2*(24*Real.log s)≤s ∧ 32*Real.pi^2/(24*Real.log s)^2≤d₀)∧
    ∀(S P T:Type v)[Fintype S][DecidableEq S][Fintype P][DecidableEq P][Fintype T][DecidableEq T],
    ∀(y:S→E)(Y:P→E)(s:S→ℝ)(t:P→ℝ),
    (∀i,R₀≤s i)→(∀j,R₀≤t j)→
    (∀i j,i≠j→s i≤dist (y i) (y j))→(∀i j,i≠j→t i≤dist (Y i) (Y j))→
    (∀i j,s i≤dist (y i) (Y j))→(∀i j,t j≤dist (y i) (Y j))→
    let ell:=fun i=>24*Real.log (s i)
    let ellI:=fun j=>24*Real.log (t j)
    let U:=fun i=>londonIMSLocalShell (ell i)
    let W:=fun j=>londonIMSLocalShell (ellI j)
    let eN:=fun i=>londonNeutralDirichletInf μ (U i) (ell i)
    let eI:=fun j=>londonNeutralDirichletInf μ (W j) (ellI j)
    (∀i,|eN i|≤δ*(s i^6)⁻¹)∧(∀j,|eI j|≤δ*(t j^6)⁻¹)∧
    ∀home:T→Option P,(∀i,londonIonicElectronCount home i≠1)→Fintype.card T=Fintype.card P→
    ∀Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ,
    (∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
    (∀j k:T,j≠k→home j=home k→∀q σ,Ψ (fun i=>q (Equiv.swap (Sum.inr j) (Sum.inr k) i))
      (fun i=>σ (Equiv.swap (Sum.inr j) (Sum.inr k) i))= -Ψ q σ)→
    (∀q σ,Ψ q σ≠0→∀i:S,‖q (Sum.inl i)‖<3*ell i/4)→
    (∀q σ,Ψ q σ≠0→∀j i,home j=some i→‖q (Sum.inr j)‖≤ellI i)→
    (∀q σ,Ψ q σ≠0→∀j,home j=none→∀i:S,ell i/2≤dist (y i) (q (Sum.inr j)))→
    (∀q σ,Ψ q σ≠0→∀j,home j=none→∀i:P,ellI i/2≤dist (Y i) (q (Sum.inr j)))→
    ∀V:E→ℝ,Continuous V→(∀x,0≤V x∧V x≤d₀)→
    let mass:=londonSpinfulMass μ Ψ
    let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
    let W6:=londonWeight (fun i j=>dist (y i) (y j))
    let energy:=londonSpinfulLiteralEnergy μ b (fun q=>londonLiteralCoulombPotential (londonGroupedNuclei y Y)
      (londonGroupedElectrons y Y home q)-londonGroupedShellDensity home U W V q) Ψ
    ((∑i:S,eN i)+(∑i:P,eI i)-W6*(C6+δ))*mass≤energy+((Fintype.card (S⊕T):ℝ)/2)*mass:=by
  obtain ⟨θ,c,hθ,hθ1,hc,hIon⟩:=actual_london_grouped_ionic_lower μ hDim b
  let C:=1+(8/3:ℝ)*p.B*μ.real (closedBall (0:E) 1)
  have hC:1≤C:=by unfold C;have:=p.Bnonnegative;linarith only [mul_nonneg (mul_nonneg (by norm_num:0≤(8/3:ℝ)) this) (measureReal_nonneg (μ:=μ) (s:=closedBall (0:E) 1))]
  let M:=36*C
  have hM:0<M:=by unfold M;linarith only [hC]
  have hM1:1≤M:=by unfold M;linarith only [hC]
  let penalty:=min (c/2) ((1/2-θ)/(4*M+3))
  have hPenalty:0<penalty:=lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hP1:penalty≤c/2:=min_le_left _ _
  have hP2:penalty*(2*M+3/2)≤(1/2-θ)/2:=by
    have H:penalty*(4*M+3)≤1/2-θ:=(le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith only [H]
  let d₀:=min (c/8) ((1/2-θ)/2)
  have hd:0<d₀:=lt_min (by positivity) (by linarith)
  let C₀:ℝ:=32*Real.pi^2
  have hC₀:0≤C₀:=by positivity
  obtain ⟨L,R,hL,hR,hPay,hLarge,hNeutral⟩:=actual_london_uniform_spinful_neutral_defect_C6_with_budget μ hDim hVolume b e₀ he₀ p hδ hM hPenalty C₀ hC₀
  let a:=max 1 (Real.sqrt (C₀/d₀))
  let R₀:=max R (max (Real.exp (a/24)) (4*δ/c))
  have hR₀:1<R₀:=hR.trans_le (le_max_left _ _)
  have hScale(s:ℝ)(hs:R₀≤s):L≤24*Real.log s ∧ (M+1)*(24*Real.log s)+M*L≤s/100:=hLarge s ((le_max_left _ _).trans hs)
  have hℓ(s:ℝ)(hs:R₀≤s):0<24*Real.log s:=hL.trans_le (hScale s hs).1
  have hShell(s:ℝ)(hs:R₀≤s):C₀/(24*Real.log s)^2≤d₀:=by
    have H:Real.exp (a/24)≤s:=(le_max_left _ _).trans ((le_max_right _ _).trans hs)
    have HH:=Real.log_le_log (Real.exp_pos _) H
    rw [Real.log_exp] at HH
    have hS:Real.sqrt (C₀/d₀)≤24*Real.log s:=by
      have H1:Real.sqrt (C₀/d₀)≤a:=le_max_right _ _
      linarith only [H1,HH]
    have H2:=pow_le_pow_left₀ (Real.sqrt_nonneg (C₀/d₀)) hS 2
    rw [Real.sq_sqrt (div_nonneg hC₀ hd.le)] at H2
    apply (div_le_iff₀ (sq_pos_of_pos (hℓ s hs))).2
    have H3: C₀≤(24*Real.log s)^2*d₀:=(div_le_iff₀ hd).1 H2
    nlinarith only [H3]
  have hBaseSmall(s:ℝ)(hs:R₀≤s):δ*(s^6)⁻¹≤c/4:=by
    have h1:1≤s:=hR₀.le.trans hs
    have h2:4*δ/c≤s:=(le_max_right _ _).trans ((le_max_right _ _).trans hs)
    have H:4*δ≤s*c:=(div_le_iff₀ hc).1 h2
    have hS:s≤s^6:=by have H:=one_le_pow₀ h1 (n:=5);nlinarith only [mul_le_mul_of_nonneg_left H (show 0≤s by linarith)]
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos (show 0<s by linarith) 6)).2
    nlinarith only [H,mul_le_mul_of_nonneg_right hS hc.le]
  refine ⟨R₀,d₀,hR₀,hd,?_,?_⟩
  · intro s hs
    refine ⟨hℓ _ hs,?_,hShell _ hs⟩
    have H:2*(24*Real.log s)≤(M+1)*(24*Real.log s):=mul_le_mul_of_nonneg_right (by linarith only [hM1]) (hℓ _ hs).le
    nlinarith only [H,(hScale _ hs).2,mul_nonneg hM.le hL.le,show 0≤s from (zero_le_one.trans hR₀.le).trans hs]
  intro S P T _ _ _ _ _ _ y Y s t hs ht hSepN hSepI hSepNI hSepIN ell ellI U W eN eI
  have hpN(i:S):0<ell i:=hℓ _ (hs i)
  have hpI(i:P):0<ellI i:=hℓ _ (ht i)
  have HN(i:S):=actual_london_local_shell_properties b (hpN i)
  have HI(i:P):=actual_london_local_shell_properties b (hpI i)
  have hU:∀i,Continuous (U i):=fun i=>london_actual_local_shell_continuous _
  have hW:∀i,Continuous (W i):=fun i=>london_actual_local_shell_continuous _
  have hI0:∀i,R≤s i:=fun i=>(le_max_left _ _).trans (hs i)
  have hI1:∀i,R≤t i:=fun i=>(le_max_left _ _).trans (ht i)
  obtain ⟨hEN,Hneutral⟩:=hNeutral S T (P⊕T) y s hI0 hSepN U (fun i=>(HN i).2.1) (fun i=>(HN i).2.2.1) (fun i=>(HN i).2.2.2.1) (fun i=>(HN i).2.2.2.2)
  obtain ⟨hEI,_⟩:=hNeutral P T (P⊕T) Y t hI1 hSepI W (fun i=>(HI i).2.1) (fun i=>(HI i).2.2.1) (fun i=>(HI i).2.2.2.1) (fun i=>(HI i).2.2.2.2)
  refine ⟨hEN,hEI,?_⟩
  intro home hIonic hCard Ψ hΨ hΨS hAnti hLocN hLocI hOutN hOutI V hV hVB mass C6 W6 energy
  have hcΨ:=fun σ=>(hΨ σ).continuous
  have hSN(i:S):0<s i:=(zero_lt_one.trans hR₀).trans_le (hs i)
  have hSI(i:P):0<t i:=(zero_lt_one.trans hR₀).trans_le (ht i)
  have hEllN(i:S):L≤ell i:=(hScale _ (hs i)).1
  have hEllI(i:P):L≤ellI i:=(hScale _ (ht i)).1
  have hSmallN(i:S):(M+1)*ell i+M*L≤s i/100:=(hScale _ (hs i)).2
  have hSmallI(i:P):(M+1)*ellI i+M*L≤t i/100:=(hScale _ (ht i)).2
  let aDef:=fun j:T=>(home j).elim 0 Y
  let ex:=londonGroupedExternal home
  let z:=londonGroupedDefectSource Y home
  let r:=londonDefectRadius home (fun i=>M*ellI i) (M*L)
  obtain ⟨hr,hEx,hGeom,hOut,hAssign,hExterior⟩:=actual_london_grouped_defect_geometry y Y home s t ell ellI hM hL hSN hSI hEllN hEllI hSmallN hSmallI hSepNI hSepIN Ψ hLocI hOutN hOutI
  have hSource:=london_grouped_defect_source_data Y home
  have hSupport:∃a:S→ℝ,(∀i,a i<ell i)∧∀q i σ,a i≤‖q (Sum.inl i)‖→Ψ q σ=0:=by
    refine ⟨fun i=>3*ell i/4,fun i=>by linarith only [hpN i],?_⟩
    intro q i σ H
    by_contra hh
    exact (not_lt_of_ge H) (hLocN q σ hh i)
  have HNlower:=Hneutral ex z hSource.1 hSource.2 r londonDefectWeight hr hEx Ψ hΨ hΨS hSupport hGeom hOut
  have HD:=actual_london_spinful_defect_cross_paid μ hDim p Y aDef home t ellI hM hL (le_refl _) hSI hEllI hSepI
    (fun i=>by linarith only [hSmallI i,mul_pos hM hL]) (fun i=>by linarith only [hSmallI i,hpI i]) hIonic Ψ hcΨ hΨS hAssign hExterior hVolume
  have hIonBounds(i:P):∀x,0≤W i x∧W i x≤d₀:=fun x=>⟨((HI i).2.2.1 x).1,((HI i).2.2.1 x).2.trans (hShell _ (ht i))⟩
  have hIlo:=hIon S T P Y home Ψ hΨ hΨS hAnti W hW (fun _=>d₀) (fun _=>⟨hd.le,min_le_left _ _⟩) hIonBounds eI
    (fun i=>(hEI i).trans (hBaseSmall _ (ht i))) hIonic
  have hElo:=actual_london_grouped_exterior_lower μ hDim b home Ψ hΨ hΨS V hV hd.le hVB
  let D:=fun q:(S⊕T)→E=>londonCoulombEnergy μ (londonSignedDensity p.ζ londonDefectWeight
    (londonDefectLocation Y (londonDefectAssignedPosition Y home q)) r Finset.univ)
  let DE:=londonSpinWeighted μ Ψ D
  let cross:=londonGroupedCrossDensity (S:=S) Y home
  let res:=londonGroupedReserveDensity (S:=S) Y home
  let mix:=londonGroupedMixedDensity y Y home
  let n:=londonIonicElectronCount home
  let nF:=Fintype.card {j:T//home j=none}
  have hCrossI:londonSpinWeightIntegrable μ Ψ cross:=fun σ=>(HD.1 σ).2.1
  have hResI:∀i:P,londonSpinWeightIntegrable μ Ψ (fun q=>londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i):=fun i σ=>(HD.1 σ).2.2 i
  have hField:DE≤londonSpinWeighted μ Ψ cross+londonSpinWeighted μ Ψ res+
      (C/(M*L)*(∑i:P,|((n i:ℝ)-1)|)+(C/(M*L)+2/L)*(nF:ℝ))*mass:=by
    have H:=HD.2
    rw [show londonSpinWeighted μ Ψ res=∑i:P,londonSpinWeighted μ Ψ (fun q=>londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i) from london_spin_weighted_finset_sum μ _ Ψ _ (fun i _=>hResI i)]
    unfold londonSpinWeighted
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i σ=>∫q:(S⊕T)→E,londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i*‖Ψ q σ‖^2 ∂londonManyMeasure μ (S⊕T))]
    exact H
  have hZ:(fun q:(S⊕T)→E=>fun j:P⊕T=>z j ((londonNeutralSpectatorSplit (E:=E) S T q).2))=
    (fun q=>londonDefectLocation Y (londonDefectAssignedPosition Y home q)):=by funext q j;exact london_grouped_defect_source_readout Y home j q
  have hDread:(fun q:(S⊕T)→E=>londonCoulombEnergy μ (londonSignedDensity p.ζ londonDefectWeight
    (fun j=>z j ((londonNeutralSpectatorSplit (E:=E) S T q).2)) r Finset.univ))=D:=by funext q;rw [congrFun hZ q]
  have hMread:(∑σ:(S⊕T)→Fin 2,∑i:S,∑j:P⊕T,∫q:(S⊕T)→E,londonGroupedMixedEntry y Y home i j q*‖Ψ q σ‖^2 ∂londonManyMeasure μ (S⊕T))=
       londonSpinWeighted μ Ψ mix:=by
    unfold londonSpinWeighted mix londonGroupedMixedDensity
    apply Finset.sum_congr rfl;intro σ _
    simp_rw [Finset.sum_mul]
    rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>actual_london_grouped_mixed_integrable μ hDim y Y home Ψ hcΨ hΨS i j σ))]
    simp_rw [integral_finset_sum _ (fun j _=>actual_london_grouped_mixed_integrable μ hDim y Y home Ψ hcΨ hΨS _ j σ)]
  have hNeu:0≤DE ∧ -mass*W6*(C6+δ)+DE/2≤londonSpinfulAssignedNeutralShiftedForm μ b U eN Ψ+
      londonSpinfulAssignedNeutralCoulomb μ y Ψ+londonSpinWeighted μ Ψ mix+DE+((penalty+2/L)*(nF:ℝ))*mass:=by
    have H:=HNlower
    change 0≤(∑σ:(S⊕T)→Fin 2,∫q:(S⊕T)→E, (fun q=>londonCoulombEnergy μ (londonSignedDensity p.ζ londonDefectWeight
      (fun j=>z j ((londonNeutralSpectatorSplit (E:=E) S T q).2)) r Finset.univ)) q*‖Ψ q σ‖^2 ∂londonManyMeasure μ (S⊕T)) ∧ _ at H
    simp only [london_grouped_defect_source_readout Y home] at H
    change 0≤DE∧-mass*W6*(C6+δ)+DE/2≤londonSpinfulAssignedNeutralShiftedForm μ b U eN Ψ+londonSpinfulAssignedNeutralCoulomb μ y Ψ+
       (∑σ:(S⊕T)→Fin 2,∑i:S,∑j:P⊕T,∫q:(S⊕T)→E,londonGroupedMixedEntry y Y home i j q*‖Ψ q σ‖^2 ∂londonManyMeasure μ (S⊕T))+DE+
       ((penalty+2/L)*(ex.card:ℝ))*mass at H
    rw [hMread,london_grouped_external_card] at H
    exact H
  have hIonicSum:((∑i:P,eI i)+(∑i:P,(θ*((n i:ℝ)-1)+(c/2)*|((n i:ℝ)-1)|)))*mass≤
      ∑i:P,londonIonicGroupForm μ b Y home W Ψ i:=by
    have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hIlo i)
    simpa only [←Finset.sum_mul,Finset.sum_add_distrib,add_assoc] using H
  have hCount:(∑i:P,n i)+nF=Fintype.card P:=by
    have H:=actual_london_selected_defect_count (S:=P) (I:=S) home
    simp only [london_defect_selected_card] at H
    have Hc(i:P):Fintype.card {j:T//home j=some i}=n i:=by rw [Fintype.card_subtype];rfl
    simpa only [Hc,hCard] using H
  have hEner:=actual_london_grouped_energy_readout μ hDim b y Y home Ψ hΨ hΨS U W V hU hW hV eN hCrossI hResI
  have hm:0≤mass:=Finset.sum_nonneg (fun σ _=>integral_nonneg (fun _=>sq_nonneg _))
  exact actual_london_uniform_charge_paid hθ hθ1 hc hM hC hL hPenalty hP1 hP2 hPay hd.le (min_le_right _ _) n nF hCount hm
    hNeu.1 hNeu.2 hField hIonicSum hElo hEner

#print axioms actual_london_grouped_uniform_lower
end
end LondonLower
