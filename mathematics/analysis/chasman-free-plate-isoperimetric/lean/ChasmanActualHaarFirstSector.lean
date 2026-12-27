import ChasmanActualHaarDegreeOne

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_weak_partial_ae_congr {d:ℕ}{F F' G G':(Fin d→ℝ)→ℝ}(j:Fin d)
    (hW:PlateWeakPartialOn (actualOriginBall d) j F G)
    (hF:F=ᵐ[volume.restrict (actualOriginBall d)] F')
    (hG:G=ᵐ[volume.restrict (actualOriginBall d)] G'):
    PlateWeakPartialOn (actualOriginBall d) j F' G':=by
  intro φ hφ hS hSub
  have hA:(∫x in actualOriginBall d,F' x*platePartial φ j x)=(∫x in actualOriginBall d,F x*platePartial φ j x):=
    integral_congr_ae (hF.symm.mono (fun x hx=>by change F' x*platePartial φ j x=F x*platePartial φ j x;rw [hx]))
  have hB:(∫x in actualOriginBall d,G' x*φ x)=(∫x in actualOriginBall d,G x*φ x):=
    integral_congr_ae (hG.symm.mono (fun x hx=>by change G' x*φ x=G x*φ x;rw [hx]))
  rw [hA,hB]
  exact hW φ hφ hS hSub

/-- Every actual normalized weak minimizer admits globally measurable
representatives of all jets, with unchanged energy and mass. -/
theorem plate_measurable_normalized_trial {d:ℕ}(T:PlateBallNormalizedTrial d):
    ∃U:PlateBallNormalizedTrial d,Measurable U.F∧(∀j,Measurable (U.G j))∧
      (∀j k,Measurable (U.H j k))∧(∀σ τ,U.energy σ τ=T.energy σ τ):=by
  let μ:=volume.restrict (actualOriginBall d)
  let F:=T.weak.1.toLp T.F
  let G(j:Fin d):Lp ℝ 2 μ:=(T.weak.2.1 j).toLp (T.G j)
  let H(j k:Fin d):Lp ℝ 2 μ:=(T.weak.2.2.1 j k).toLp (T.H j k)
  have hFA:(⇑F)=ᵐ[μ] T.F:=T.weak.1.coeFn_toLp
  have hGA(j:Fin d):(⇑(G j))=ᵐ[μ] T.G j:=(T.weak.2.1 j).coeFn_toLp
  have hHA(j k:Fin d):(⇑(H j k))=ᵐ[μ] T.H j k:=(T.weak.2.2.1 j k).coeFn_toLp
  have hW:PlateWeakH2 (actualOriginBall d) (⇑F) (fun j=>⇑(G j)) (fun j k=>⇑(H j k)):=by
    exact ⟨Lp.memLp F,fun j=>Lp.memLp (G j),fun j k=>Lp.memLp (H j k),
      fun j=>plate_weak_partial_ae_congr j (T.weak.2.2.2.1 j) hFA.symm (hGA j).symm,
      fun j k=>plate_weak_partial_ae_congr k (T.weak.2.2.2.2 j k) (hGA j).symm (hHA j k).symm⟩
  have hm:(∫x in actualOriginBall d,F x)=0:=(integral_congr_ae hFA).trans T.mean
  have hmass:(∫x in actualOriginBall d,(F x)^2)=1:=(integral_congr_ae (hFA.mono (fun _ hx=>by rw [hx]))).trans T.mass
  refine ⟨⟨⇑F,fun j=>⇑(G j),fun j k=>⇑(H j k),hW,hm,hmass⟩,
    (Lp.stronglyMeasurable F).measurable,fun j=>(Lp.stronglyMeasurable (G j)).measurable,
    fun j k=>(Lp.stronglyMeasurable (H j k)).measurable,?_⟩
  intro σ τ
  change (∫x in actualOriginBall d,plateWeakEnergy σ τ (fun j=>⇑(G j)) (fun j k=>⇑(H j k)) x)=
    ∫x in actualOriginBall d,plateWeakEnergy σ τ T.G T.H x
  rw [plate_weak_energy_integral_expand hW,plate_weak_energy_integral_expand T.weak]
  have EG(j:Fin d):(∫x in actualOriginBall d,(G j x)^2)=∫x in actualOriginBall d,(T.G j x)^2:=
    integral_congr_ae ((hGA j).mono (fun x hx=>by change (G j x)^2=(T.G j x)^2;rw [hx]))
  have EH(j k:Fin d):(∫x in actualOriginBall d,(H j k x)^2)=∫x in actualOriginBall d,(T.H j k x)^2:=
    integral_congr_ae ((hHA j k).mono (fun x hx=>by change (H j k x)^2=(T.H j k x)^2;rw [hx]))
  have ET(j k:Fin d):(∫x in actualOriginBall d,H j j x*H k k x)=∫x in actualOriginBall d,T.H j j x*T.H k k x:=
    integral_congr_ae (((hHA j j).and (hHA k k)).mono (fun x ⟨hx,hy⟩=>by change H j j x*H k k x=T.H j j x*T.H k k x;rw [hx,hy]))
  simp_rw [EG,EH,ET]

lemma plate_actual_radius_ae_positive {d:ℕ}(hd:0<d):
    ∀ᵐx ∂(volume.restrict (actualOriginBall d)),0<actualRadius x:=by
  haveI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hne:∀ᵐx ∂(volume:Measure (Fin d→ℝ)),x≠0:=by
    rw [ae_iff]
    have E:{x:Fin d→ℝ|¬x≠0}={0}:=by ext x;simp
    rw [E,measure_singleton]
  apply ae_restrict_of_ae
  exact hne.mono (fun x hx=>(norm_pos_iff.mpr hx).trans_le (actual_radius_dominates_norm x))

/-- The actual trace Haar projection has measurable degree-one radial
profiles almost everywhere in the ball. It also has the full weak H²
domain, zero mean and exact original first eigenvalue identity. Its
nonvanishing still requires exclusion of the higher angular sectors. -/
theorem plate_actual_trace_first_sector {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hF:Measurable T.F)(hG:∀j,Measurable (T.G j))(hH:∀j k,Measurable (T.H j k)):
    let w:=plateTraceWeight d
    let F:=plateHaarAvgF w T.F
    let G:=plateHaarAvgG w T.G
    let H:=plateHaarAvgH w T.H
    PlateWeakH2 (actualOriginBall d) F G H ∧
    (∫x in actualOriginBall d,F x)=0 ∧
    (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,(F x)^2) ∧
    ∃ρ:Fin d→ℝ→ℝ,(∀j,Measurable (ρ j))∧
      F=ᵐ[volume.restrict (actualOriginBall d)]
        (fun x=>∑j,ρ j (actualRadius x)*(x j/actualRadius x)):=by
  dsimp only
  let w:=plateTraceWeight d
  have hw:Measurable w:=plateTraceWeight_meas d
  have hb:∀R,|w R|≤(d:ℝ)^2:=plateTraceWeight_bound d
  have hW:=plate_haar_average_weakH2 w hw (sq_nonneg (d:ℝ)) hb T.weak hF hG hH
  have hm:=plate_haar_average_mean_zero w hw (sq_nonneg (d:ℝ)) hb T.weak hF hG hH T.mean
  have he:=plate_haar_average_first_eigen hτ.le hσ hσ' T hMin w hw (sq_nonneg (d:ℝ)) hb hF hG hH
  refine ⟨hW,hm,plate_weak_first_eigen_energy hW hm he,?_⟩
  let i:Fin d:=⟨0,by omega⟩
  let ρ:=plateDegreeOneProfile T.F i
  refine ⟨ρ,plate_degree_one_profiles_meas hF i,?_⟩
  let ν:=plateOGHaar d
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hL:MemLp (fun z:PlateOG d×(Fin d→ℝ)=>plateHaarRotF (fun _=>1) T.F z.1 z.2) 2 (ν.prod μ):=
    (plate_weighted_ortho_families_memLp (fun _=>1) measurable_const zero_le_one (fun _=>by simp) T.weak hF hG hH).1
  have hI:∀ᵐx ∂μ,Integrable (plateSphereF T.F x) ν:=by
    have E:∀ᵐx ∂μ,Integrable (fun R=>plateHaarRotF (fun _=>1) T.F R x) ν:=
      (hL.integrable (by norm_num)).prod_left_ae
    simpa [plateHaarRotF,plateRotFun,plateSphereF] using E
  filter_upwards [hI,plate_actual_radius_ae_positive (by omega:0<d)] with x hxI hx
  exact plate_haar_trace_degree_one T.F i x hx hxI

/-- Existence of measurable actual minimizer and both concrete angular
components; the P0 mass vanishes and P1 is a genuine degree-one member
of the same variational eigenspace. -/
theorem plate_actual_ball_first_angular_components {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    ∃T:PlateBallNormalizedTrial d, T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ ∧
      Measurable T.F∧(∀j,Measurable (T.G j))∧(∀j k,Measurable (T.H j k))∧
      (∫x in actualOriginBall d,(plateHaarAvgF (fun _:PlateOG d=>1) T.F x)^2)=0 ∧
      ∃ρ:Fin d→ℝ→ℝ,(∀j,Measurable (ρ j))∧
      plateHaarAvgF (plateTraceWeight d) T.F=ᵐ[volume.restrict (actualOriginBall d)]
        (fun x=>∑j,ρ j (actualRadius x)*(x j/actualRadius x)):=by
  obtain ⟨U,hU⟩:=plate_actual_ball_rayleigh_minimizer hd hτ hσ hσ'
  obtain ⟨T,hF,hG,hH,hE⟩:=plate_measurable_normalized_trial U
  have hMin: T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ:=(hE σ τ).trans hU
  have h0:=plate_first_unweighted_haar_zero hd hτ hσ hσ' T hMin hF hG hH
  have h1:=plate_actual_trace_first_sector hd hτ hσ hσ' T hMin hF hG hH
  exact ⟨T,hMin,hF,hG,hH,h0,h1.2.2.2⟩

#print axioms plate_measurable_normalized_trial
#print axioms plate_actual_trace_first_sector
#print axioms plate_actual_ball_first_angular_components
end
end ChasmanFreePlate
