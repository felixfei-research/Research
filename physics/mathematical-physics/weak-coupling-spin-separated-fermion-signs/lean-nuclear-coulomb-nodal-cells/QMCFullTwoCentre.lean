import QMCPhysicalCentre

open Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace QMCFinite
noncomputable section

lemma mirror_block_has_negative (p q : Point→ℝ) (x : Spin) (n : E3)
    (hp : 0<p (x 0)) (hqa : q (x 0)=0) (hqb : q (x 1)=0)
    {v : ℝ} (hv : v≠0)
    (hq' : HasDerivAt (fun s : ℝ=>q (WithLp.ofLp (WithLp.toLp 2 (x 1)+s • n))) v 0) :
    ∃ z : Spin, determinant p q z<0 := by
  have hq0 : q (WithLp.ofLp (WithLp.toLp 2 (x 1)+(0:ℝ) • n))=0 := by simpa using hqb
  obtain ⟨s,hs⟩ := (QMC.normal_ray_nonzero hq0 hv hq').exists
  let z : Spin := fun i=>if i=0 then x 0 else WithLp.ofLp (WithLp.toLp 2 (x 1)+s • n)
  have he : determinant p q z =
      p (x 0)*q (WithLp.ofLp (WithLp.toLp 2 (x 1)+s • n))/Real.sqrt 2 := by
    simp [determinant,z,hqa,show (1:Fin 2)≠0 by decide]
  have hz : determinant p q z≠0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero hp.ne' hs) (by positivity)
  rcases lt_or_gt_of_ne hz with hn|hPos
  · exact ⟨z,hn⟩
  · exact ⟨swapBlock z,by rw [determinant_swap]; exact neg_lt_zero.mpr hPos⟩

/-- The real two-centre, two-up/two-down nodal theorem under its physical
spectral, heat kernel and weak-form representations. -/
theorem nuclear_two_centre_exact_four_then_two
    {V B : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup B] [Module ℝ B]
    (ev : V→ₗ[ℝ] (Config→ℝ)) (H : ℝ→FormGround ev)
    (evB : B→ₗ[ℝ] (Spin→ℝ)) (HB : FormGround evB)
    (p q : Point→ℝ) (x : Spin) (e : ℝ) (K : ℝ→E3→E3→ℝ)
    (n : E3) (hN : ‖n‖=1) (hX : Function.Injective x) (hp : ∀ z,0<p z)
    (hqa : q (x 0)=0) (hqb : q (x 1)=0) {v : ℝ} (hv : v≠0)
    (hq' : HasDerivAt (fun s : ℝ=>q (WithLp.ofLp (WithLp.toLp 2 (x 1)+s • n))) v 0)
    {C D : ℝ} (hC : 0<C) (hD : 0<D)
    (hK : ∀ t : ℝ, 0<t → t≤1 → ∀ a b, QMC.gaussianFree3 t a b≤K t a b ∧
      K t a b≤C*QMC.heatScale t*Real.exp (-(dist a b)^2/(D*t)))
    (hCont : ∀ t>0, Continuous (mirrorSource p q x e K t))
    (hL1 : ∀ t>0, Integrable (mirrorSource p q x e K t))
    (hFourier : ∀ t>0, Integrable (QMC.coulombSpectralDensity
      (𝓕 (fun z => Complex.ofReal (mirrorSource p q x e K t z)))))
    (hTime : Integrable (fun t=> QMC.actualCoulombPair (mirrorSource p q x e K t))
      (volume.restrict (Ioi 0)))
    (R : ℝ) (hR : 0<R) (hMir : ∀ i, x i 2=0)
    (d : Config→ℝ) (A B' : ℝ)
    (hRes : d (x,x)=-(∫ t in Ioi 0, QMC.actualCoulombPair (mirrorSource p q x e K t))+
      A*determinant p q x + B'*determinant p q x)
    (hpCont : Continuous p) (hqCont : Continuous q)
    (hB : evB HB.ground=determinant p q)
    (hBCut : ∀ z, determinant p q z<0 →
      Nonempty (CutForm HB (orbitPatch spinAct (determinant p q) z)))
    (h0 : ev (H 0).ground=oldWave (determinant p q))
    (h0Compact : CompactConvergence (regularConfig R) (fun g=> ev (H g).ground) (oldWave (determinant p q)))
    (h1Compact : CompactControl (regularConfig R) (fun g=> ev (H g).ground) (oldWave (determinant p q)) d)
    (hAvoid : ∀ a b {u w}, u∈regularConfig R → w∈regularConfig R →
      JoinedIn (oldLabel (determinant p q) a b) u w →
      JoinedIn (regularConfig R∩oldLabel (determinant p q) a b) u w)
    (hDStart : ContinuousAt d (x,x))
    (r : ℝ) (hr : 0<r)
    (hChart : ∀ s∈Ioo 0 r, slide x s∈regularConfig R →
      ContinuousAt d (slide x s) ∧
      ∃ G : ℝ×ℝ→Config, Continuous G ∧ G (0,0)=slide x s ∧ ∃ r'>0,
        ∀ a b, |a|≤r' → |b|≤r' →
          G (a,b)∈regularConfig R ∧ determinant p q (G (a,b)).1=a ∧ determinant p q (G (a,b)).2=b)
    (hGroundCont : ∀ g, Continuous (ev (H g).ground))
    (hAction : ∀ g b z, ev (H g).ground (spinPairAct b z) =
      if spinOdd b then -ev (H g).ground z else ev (H g).ground z)
    (hCut : ∀ g z, ev (H g).ground z<0 →
      Nonempty (CutForm (H g) (orbitPatch spinPairAct (ev (H g).ground) z))) :
    ExactlyFour (ev (H 0).ground) (determinant p q) ∧
      ∃ g₀>0, ∀ g∈Ioo 0 g₀, ExactlyTwo (ev (H g).ground) := by
  have he : determinant p q x=0 := by simp [determinant,hqa,hqb]
  have hsign := reduced_mirror_negative p q x e K n hN hX hp hqb hv hq' hC hD hK hCont hL1 hFourier hTime
  have hn : d (x,x)<0 := by simpa only [hRes,he,mul_zero,add_zero] using hsign
  obtain ⟨s,hs,hreg,hneg⟩ := slide_regular_small R hR x hX hMir d hDStart hn hr
  obtain ⟨hcont,G,hG,hAt,b,hb,hrect⟩ := hChart s hs hreg
  have hC₁ : ContinuousAt d (G (0,0)) := hAt.symm ▸ hcont
  have hneg₁ : d (G (0,0))<0 := hAt.symm ▸ hneg
  obtain ⟨u,w,hu,hw,hU,hW,hBr⟩ := local_exchange_path (regularConfig R) (determinant p q)
    (fun g=>ev (H g).ground) d G hG hC₁ hneg₁ hb h1Compact hrect
  obtain ⟨point,hpoint⟩ := mirror_block_has_negative p q x n (hp (x 0)) hqa hqb hv hq'
  obtain ⟨Bcut⟩ := hBCut point hpoint
  have hφ := determinant_continuous hpCont hqCont
  have hφPath := block_paths_of_cut HB (determinant p q) hB hφ (determinant_swap p q) point hpoint Bcut
  exact exact_component_transfer ev H (determinant p q) hφ hφPath (determinant_swap p q)
    h0 (regularConfig R) (fun _ => double_swap_regular) hAvoid hGroundCont hAction hCut h0Compact hu hw hU hW hBr

#print axioms nuclear_two_centre_exact_four_then_two
end
end QMCFinite
