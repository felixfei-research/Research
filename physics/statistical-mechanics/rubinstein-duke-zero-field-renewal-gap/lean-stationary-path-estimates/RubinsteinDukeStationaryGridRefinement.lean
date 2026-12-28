import RubinsteinDukeGridIncrementLaw
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_stationary_grid_fraction_asymptotic (d T η ζ:ℝ)
    (hd:0<d)(hT:0≤T)(hη:0<η)(hζ:0<ζ)(r:ℕ)(hr:0<r):
    ∀ᶠ n:ℕ in atTop,
    |rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)-
      rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r)|≤
      4*η/occDensity d+64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ:=by
  have H:=rd_deterministic_grid_fraction_asymptotic d T η ζ hd hT hη hζ r hr
  filter_upwards [H] with n hn
  let F:=rdDeterministicWeightedRangeSurvival n d T
  let G:=rdDeterministicGridRangeSurvival n d T r
  let e:=4*η/occDensity d+64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ
  have hρ:=rdOccDensity_interval d hd.le
  have HF:∀ S,F S≤G S+e:=by intro S;have h:=(abs_le.mp (hn S)).2;change F S-G S≤e at h;linarith
  have HG:∀ S,G S≤F S+e:=by intro S;have h:=(abs_le.mp (hn S)).1;change -e≤F S-G S at h;linarith
  have h1:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 F (G+(fun _=>e)) HF
  have h2:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 G (F+(fun _=>e)) HG
  have eE:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>e)=e:=by
    rw [show (fun _:Finset (Fin (n+1))=>e)=e • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
    rw [map_smul,smul_eq_mul,rdExpectation_one,mul_one]
  simp only [map_add,eE] at h1 h2
  change |rdExpectation (occDensity d) F-rdExpectation (occDensity d) G|≤e
  rw [abs_le];constructor <;> linarith

theorem rd_stationary_grid_threshold_asymptotic (d T η ζ:ℝ)(hd:0≤d)(hT:0≤T)(hη:0<η)(hζ:0<ζ)
    (r:ℕ)(hr:0<r)(K:ℕ→ℝ):
    ∀ᶠ n:ℕ in atTop,
    rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (K n))≤
      rdExpectation (occDensity d) (rdDeterministicGridSpanThreshold n d T (K n+4*η*rdLength n) r)+
      64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ ∧
    rdExpectation (occDensity d) (rdDeterministicGridSpanThreshold n d T (K n) r)≤
      rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (K n+4*η*rdLength n))+
      64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)+ζ:=by
  filter_upwards [rd_deterministic_grid_threshold_asymptotic d T η ζ hd hT hη hζ r hr K] with n hn
  have hρ:=rdOccDensity_interval d hd
  let Q:=64*(1+2*(2*d+1))^2*T^2/((r:ℝ)*η^4)
  have h1:=rdExpectation_mono (occDensity d) hρ.1 hρ.2
    (rdDeterministicWeightedSpanThreshold n d T (K n))
    (rdDeterministicGridSpanThreshold n d T (K n+4*η*rdLength n) r+(fun _=>Q)+(fun _=>ζ))
    (fun S=>(hn S).1)
  have h2:=rdExpectation_mono (occDensity d) hρ.1 hρ.2
    (rdDeterministicGridSpanThreshold n d T (K n) r)
    (rdDeterministicWeightedSpanThreshold n d T (K n+4*η*rdLength n)+(fun _=>Q)+(fun _=>ζ))
    (fun S=>(hn S).2)
  have eE (e:ℝ):rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>e)=e:=by
    rw [show (fun _:Finset (Fin (n+1))=>e)=e • (fun _:Finset (Fin (n+1))=>(1:ℝ)) by funext S;simp]
    rw [map_smul,smul_eq_mul,rdExpectation_one,mul_one]
  simp only [map_add,eE] at h1 h2
  exact ⟨h1,h2⟩

/-- Fine equal grids approximate the actual deterministic span
positive-part expectation, uniformly eventually in chain length. -/
theorem rd_stationary_grid_fraction_refinement (d T ε:ℝ)(hd:0<d)(hT:0≤T)(hε:0<ε):
    ∃ r₀:ℕ,0<r₀ ∧ ∀ r≥r₀,∀ᶠ n:ℕ in atTop,
    |rdExpectation (occDensity d) (rdDeterministicWeightedRangeSurvival n d T)-
      rdExpectation (occDensity d) (rdDeterministicGridRangeSurvival n d T r)|<ε:=by
  let ρ:=occDensity d
  let C:=1+2*(2*d+1)
  have hρ:0<ρ:=by unfold ρ occDensity;positivity
  let η:=ε*ρ/16
  have hη:0<η:=by positivity
  let r₀:=Nat.ceil (256*C^2*T^2/(ε*η^4))+1
  have hr₀:0<r₀:=by unfold r₀;omega
  refine ⟨r₀,hr₀,?_⟩
  intro r hr
  have hr':0<r:=hr₀.trans_le hr
  have hrR:0<(r:ℝ):=by exact_mod_cast hr'
  have hceil:256*C^2*T^2/(ε*η^4)≤(r:ℝ):=by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hr)
  have hQ:64*C^2*T^2/((r:ℝ)*η^4)≤ε/4:=by
    have H:256*C^2*T^2≤(r:ℝ)*(ε*η^4):=(div_le_iff₀ (by positivity)).mp hceil
    apply (div_le_iff₀ (mul_pos hrR (pow_pos hη _))).mpr
    nlinarith only [H]
  have hE:4*η/ρ=ε/4:=by unfold η;field_simp [hρ.ne'];norm_num
  filter_upwards [rd_stationary_grid_fraction_asymptotic d T η (ε/4) hd hT hη (by positivity) r hr'] with n hn
  change _≤4*η/ρ+64*C^2*T^2/((r:ℝ)*η^4)+ε/4 at hn
  exact hn.trans_lt (by rw [hE];linarith)

theorem rd_stationary_grid_threshold_refinement (d T η ε:ℝ)(hd:0≤d)(hT:0≤T)(hη:0<η)(hε:0<ε)
    (K:ℕ→ℝ):
    ∃ r₀:ℕ,0<r₀ ∧ ∀ r≥r₀,∀ᶠ n:ℕ in atTop,
    rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (K n))≤
      rdExpectation (occDensity d) (rdDeterministicGridSpanThreshold n d T (K n+4*η*rdLength n) r)+ε ∧
    rdExpectation (occDensity d) (rdDeterministicGridSpanThreshold n d T (K n) r)≤
      rdExpectation (occDensity d) (rdDeterministicWeightedSpanThreshold n d T (K n+4*η*rdLength n))+ε:=by
  let C:=1+2*(2*d+1)
  let r₀:=Nat.ceil (128*C^2*T^2/(ε*η^4))+1
  have hr₀:0<r₀:=by unfold r₀;omega
  refine ⟨r₀,hr₀,?_⟩
  intro r hr
  have hr':0<r:=hr₀.trans_le hr
  have hrR:0<(r:ℝ):=by exact_mod_cast hr'
  have hceil:128*C^2*T^2/(ε*η^4)≤(r:ℝ):=by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hr)
  have hQ:64*C^2*T^2/((r:ℝ)*η^4)≤ε/2:=by
    have H:128*C^2*T^2≤(r:ℝ)*(ε*η^4):=(div_le_iff₀ (by positivity)).mp hceil
    apply (div_le_iff₀ (mul_pos hrR (pow_pos hη _))).mpr
    nlinarith only [H]
  filter_upwards [rd_stationary_grid_threshold_asymptotic d T η (ε/2) hd hT hη (by positivity) r hr' K] with n hn
  unfold C at hQ
  constructor <;> linarith [hn.1,hn.2,hQ]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_grid_fraction_refinement
#print axioms RubinsteinDuke.rd_stationary_grid_threshold_refinement
