import ASEP1DHeightScaleSpatialBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem heightScaleMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K)
    (v:ℝ) (B:ℕ) (hBv:|v|≤B) (hBc:|heightCharacteristic S ρ p|≤B) (hBvc:|v-heightCharacteristic S ρ p|≤B) (ε:ℝ) (he:0<ε):
    ∃ C₀ C₁:ℝ,0≤C₀∧0≤C₁∧∀(n:ℕ) (hn:1≤n) (hZell:∀z∈S,|z|≤((n^8:ℕ):ℤ))
      (hl1:ε*(n:ℝ)^12/5/(2*((n:ℝ)^23+1))≤1)
      (hdet:((heightScaleHorizon n:NNReal):ℝ)*heightAffineDriftBound S p ρ (n^18)≤(ε*(n:ℝ)^12/5)/3),
      ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^12 < |heightOffCharacteristicDifference S p ρ v a t|}≤
      ENNReal.ofReal (C₀/(n:ℝ)+C₁*(n:ℝ)^96*Real.exp (-(ε^2/200)*(n:ℝ))) :=by
  obtain ⟨C,hC,H⟩:=heightOffCharacteristic_gridMaximal S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  let M:=heightKernelSecondMoment S p
  let W:=heightKernelAbsMoment S p
  let P:=∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1
  let A:=ρ*900*M+(S.card:ℝ)*900*(C+5)*(ρ*(1-ρ))^2*(1+W)^2
  let C₀:=(2*(B:ℝ)+1)*A/ε^2
  let C₁:=2*(4*(B:ℝ)+5)^2*(1+2*P*(4*(B:ℝ)+2*(K:ℝ)+5))
  have hM:0≤M:=Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (sq_nonneg _)
  have hP:0≤P:=Finset.sum_nonneg fun i _=>hp _
  have hK':0≤(K:ℝ):=by exact_mod_cast (show 0≤K by omega)
  have hA:0≤A:=by unfold A;positivity
  refine ⟨C₀,C₁,by unfold C₀;positivity,by unfold C₁;positivity,?_⟩
  intro n hn hZell hl1 hdet
  have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
  have hNd:((n^18:ℕ):ℝ)≤(n:ℝ)^23+1:=by push_cast;linarith [pow_le_pow_right₀ hn1 (show 18≤23 by decide)]
  have HR:0≤heightScaleRadius n B:=by unfold heightScaleRadius; positivity
  have H0:=H (n^18) (n^8) (by positivity) (by positivity) hZell v (heightScaleHorizon n)
    (heightScaleRadius n B) HR (heightScaleGrid n B) ((n:ℝ)^23+1) (ε*(n:ℝ)^12/5/(2*((n:ℝ)^23+1))) (ε*(n:ℝ)^12)
    (by positivity) hl1 (by positivity) hNd hdet
    (fun t ht=>heightScaleGrid_cover n B hn v (heightCharacteristic S ρ p) hBvc t ht)
    (fun u hu k hk=>heightScaleGrid_support n B hn _ hBc u hu k hk)
    (fun t ht=>⟨heightScaleTarget_support n B hn _ hBvc t ht,heightScaleTarget_support n B hn _ hBv t ht⟩)
  apply H0.trans
  apply ENNReal.ofReal_le_ofReal
  have hsm:=heightScaleSmoothedBound n hn ε ρ C (S.card:ℝ) M W he hρ.le hC.le (Nat.cast_nonneg _) hM
  have hsp:=heightScaleSpatialBound S p hp K (by omega) n B hn ε
  have hY:((heightScaleGrid n B).card:ℝ)≤(2*(B:ℝ)+1)*(n:ℝ):=by
    have H:=heightScaleGrid_card n B
    have H1:(heightScaleGrid n B).card≤(2*B+1)*n:=H.trans (by rw [Nat.add_mul,one_mul];omega)
    exact_mod_cast H1
  have hA':0≤A/(ε^2*(n:ℝ)^2):=by positivity
  have hs0:=mul_le_mul_of_nonneg_left hsm (Nat.cast_nonneg (α:=ℝ) (heightScaleGrid n B).card)
  have hs1:=mul_le_mul_of_nonneg_right hY hA'
  have H1:=hs0.trans hs1
  have hC0:((2*(B:ℝ)+1)*(n:ℝ))*(A/(ε^2*(n:ℝ)^2))=C₀/(n:ℝ):=by
    unfold C₀
    field_simp [hn0.ne',he.ne']
  rw [hC0] at H1
  have H2:=add_le_add H1 hsp
  change _≤C₀/(n:ℝ)+C₁*(n:ℝ)^96*Real.exp (-(ε^2/200)*(n:ℝ))
  change _≤C₀/(n:ℝ)+C₁*(n:ℝ)^96*Real.exp (-(ε^2/200)*(n:ℝ)) at H2
  simpa [heightScaleHorizon,M,W,A] using H2
#print axioms heightScaleMaximal
end
end ASEP1D
