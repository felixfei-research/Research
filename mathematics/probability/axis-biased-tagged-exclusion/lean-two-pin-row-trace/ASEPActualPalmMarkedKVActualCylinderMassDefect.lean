import ASEPActualPalmMarkedAxisL2ArrowLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmTaggedKVRealCylinderMassLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hA:∀n,dist (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n))
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k))<
         (actualPalmMarkedKVMass n)^2):
    Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0):=by
  obtain ⟨u,hM,hU⟩:=actualPalmTaggedDriftFullKV ρ hρ hρ1 p hp hpos hx hy k hv
  let a:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k)
  let q:=fun n=>actualPalmCylinderLp (V n) (g n) (hg n)
  have HM:Tendsto (fun n=>actualPalmMarkedKVMass n*‖(a n).1‖^2) atTop (𝓝 0):=by
    apply (hM.comp actualPalmMarkedKVMassLimit).congr'
    filter_upwards [] with n
    simp [a,actualPalmPhysicalResolventGraphAllMass,actualPalmMarkedKVMassPositive]
  have Hq:∀n,‖q n-(a n).1‖<(actualPalmMarkedKVMass n)^2:=by
    intro n
    rw [←dist_eq_norm]
    exact (le_max_left _ _).trans_lt (by simpa [q,a,Prod.dist_eq] using hA n)
  have hD:Tendsto (fun n=>‖q n-(a n).1‖) atTop (𝓝 0):=by
    apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>(Hq n).le)
    simpa using (actualPalmMarkedKVMassLimit.mono_right nhdsWithin_le_nhds).pow 2
  have hL:∀n,actualPalmMarkedKVMass n*‖q n‖^2≤
      2*(actualPalmMarkedKVMass n*‖(a n).1‖^2+actualPalmMarkedKVMass n*‖q n-(a n).1‖^2):=by
    intro n
    have ht:‖q n‖≤‖(a n).1‖+‖q n-(a n).1‖:=by
      have H:=norm_add_le ((a n).1) (q n-(a n).1)
      rw [show (a n).1+(q n-(a n).1)=q n by abel] at H
      exact H
    have he:‖q n‖^2≤2*(‖(a n).1‖^2+‖q n-(a n).1‖^2):=by
      have H:‖q n‖^2≤(‖(a n).1‖+‖q n-(a n).1‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
      nlinarith [sq_nonneg (‖(a n).1‖-‖q n-(a n).1‖)]
    nlinarith [mul_le_mul_of_nonneg_left he (actualPalmMarkedKVMassPositive n).le]
  apply squeeze_zero (fun n=>mul_nonneg (actualPalmMarkedKVMassPositive n).le (sq_nonneg _)) hL
  have HD:= (actualPalmMarkedKVMassLimit.mono_right nhdsWithin_le_nhds).mul (hD.pow 2)
  simpa using (HM.add HD).const_mul 2

theorem actualPalmTaggedKVRealCylinderResolventDefect (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hA:∀n,dist (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n))
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k))<
         (actualPalmMarkedKVMass n)^2) (n:ℕ):
    ‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
       actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)-actualPalmTaggedDriftCloud ρ p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2:=by
  let lam:=actualPalmMarkedKVMass n
  let a:=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k)
  let q:=actualPalmCylinderLp (V n) (g n) (hg n)
  let Lq:=actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)
  have he: (lam:ℂ)•a.1-a.2=actualPalmTaggedDriftCloud ρ p k:=(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam (actualPalmMarkedKVMassPositive n) _).2
  have hd: max ‖q-a.1‖ ‖Lq-a.2‖<lam^2:=by
    have H:=hA n
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at H
    exact H
  change ‖(lam:ℂ)•q-Lq-actualPalmTaggedDriftCloud ρ p k‖≤_
  rw [←he,show (lam:ℂ)•q-Lq-((lam:ℂ)•a.1-a.2)=(lam:ℂ)•(q-a.1)-(Lq-a.2) by rw [smul_sub];abel]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (actualPalmMarkedKVMassPositive n)]
  have H1:‖q-a.1‖≤lam^2:=(le_max_left _ _).trans hd.le
  have H2:‖Lq-a.2‖≤lam^2:=(le_max_right _ _).trans hd.le
  calc
    _≤lam*lam^2+lam^2:=add_le_add (mul_le_mul_of_nonneg_left H1 (actualPalmMarkedKVMassPositive n).le) H2
    _=_:=by ring

#print axioms actualPalmTaggedKVRealCylinderMassLimit
#print axioms actualPalmTaggedKVRealCylinderResolventDefect
end
end ASEPTwoPin
