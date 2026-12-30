import ASEP1DLineCylinderTimeLLN
import ASEP1DLineCylinderCopyDualGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem lineCenteredCylinder_scaledMax_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hPerm:RankPermutationControl ρ hρ hρ1 S hS p L hZ)
    (F:LineCylinderSpace) (hMean:(∫η,F.1 η∂palmMeasure ρ hρ hρ1)=0)
    (ε:ℝ) (hε:0<ε):
    Tendsto (fun T:NNReal=>(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε*(T:ℝ)< |lineCylinderIntegral true S F t a|}) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  obtain ⟨hFM,⟨B,hB⟩,R0,hR0,hF⟩:=F.2
  have hB0:0≤B:=(abs_nonneg (F.1 (fun _=>false))).trans (hB _)
  let V:=orderPhysicalWindow R0
  have hFV:=orderPhysicalSupport_cylinder R0 F.1 hF
  let R:=∑x∈V,x.natAbs
  have hV:∀x∈V,|x|≤(R:ℤ):=by
    intro x hx
    rw [←Int.natCast_natAbs]
    exact_mod_cast (Finset.single_le_sum (f:=Int.natAbs) (fun i hi=>Nat.zero_le _) hx: x.natAbs≤R)
  apply tendsto_order.2
  constructor
  · intro x hx;exact Eventually.of_forall fun T=>hx.trans_le bot_le
  · intro x hx
    obtain ⟨q,hq,hqx⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp hx
    have hqR:0<(q:ℝ):=by exact_mod_cast (show 0<q by exact_mod_cast hq)
    let d:ℝ:=(q:ℝ)*ε/8
    have hd:0<d:=by unfold d;positivity
    obtain ⟨n,hn⟩:=exists_nat_gt (B^2/d^2+1)
    have hn0:0<n:=by
      have H:0≤B^2/d^2:=by positivity
      by_contra! h;interval_cases n;norm_num at hn;linarith
    let P:=lineCylinderCopyAverage F V R n
    have hP:‖lineCylinderToLp ρ hρ hρ1 P‖≤d:=by
      have H:=lineCylinderCopyAverage_normSq ρ hρ hρ1 F V hFV R hV B hB0 hB hMean n hn0
      have hnR:0<(n:ℝ):=by exact_mod_cast hn0
      have H2:B^2/(n:ℝ)≤d^2:=by
        apply (div_le_iff₀ hnR).2
        have H3: B^2/d^2≤(n:ℝ):=by linarith
        have H4:=(div_le_iff₀ (sq_pos_of_pos hd)).1 H3
        nlinarith
      have HH:‖lineCylinderToLp ρ hρ hρ1 P‖^2≤d^2:=H.trans H2
      nlinarith [norm_nonneg (lineCylinderToLp ρ hρ hρ1 P)]
    obtain ⟨C,hC,hDual⟩:=lineCylinderCopyAverage_dual_general ρ hρ hρ1 S hS p hp L hZ hPerm F V R n hn0
    let K:=512*C^2/ε^2
    have hK:0≤K:=by unfold K;positivity
    let U:NNReal:=⟨K/((q:ℝ)/4)+1,by positivity⟩
    filter_upwards [eventually_ge_atTop (max U 1:NNReal)] with T hT
    have hT0:0<(T:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0<(1:NNReal)) ((le_max_right U 1).trans hT))
    have hTU:K/((q:ℝ)/4)+1≤(T:ℝ):=by exact_mod_cast (le_max_left U 1 |>.trans hT)
    let A₁:={a|∃t:NNReal,t≤T∧ε*(T:ℝ)/2< |lineCylinderIntegral true S (F-P) t a|}
    let A₂:={a|∃t:NNReal,t≤T∧ε*(T:ℝ)/2< |lineCylinderIntegral true S P t a|}
    have h1:=lineMarkedDual_maximal ρ hρ hρ1 S hS hsym p hp hpos L hL hZ (F-P) C hC hDual T (ε*(T:ℝ)/2) (by positivity)
    have h2:=lineCylinder_crudeMaximal ρ hρ hρ1 S hS p hp hpos P d hd hP T (ε*(T:ℝ)/2) (by positivity)
    have hInc:{a|∃t:NNReal,t≤T∧ε*(T:ℝ)< |lineCylinderIntegral true S F t a|}⊆A₁∪A₂:=by
      intro a ha
      obtain ⟨t,ht,ha⟩:=ha
      by_contra h
      have e1:|lineCylinderIntegral true S (F-P) t a|≤ε*(T:ℝ)/2:=le_of_not_gt fun H=>h (Or.inl ⟨t,ht,H⟩)
      have e2:|lineCylinderIntegral true S P t a|≤ε*(T:ℝ)/2:=le_of_not_gt fun H=>h (Or.inr ⟨t,ht,H⟩)
      have H:=abs_add_le (lineCylinderIntegral true S (F-P) t a) (lineCylinderIntegral true S P t a)
      rw [←lineCylinderIntegral_add_exact,sub_add_cancel] at H
      linarith
    have hE1:128*(T:ℝ)*C^2/(ε*(T:ℝ)/2)^2=K/(T:ℝ):=by unfold K;field_simp;ring
    have hE2:(T:ℝ)*d/(ε*(T:ℝ)/2)=(q:ℝ)/4:=by unfold d;field_simp;ring
    have hSmall:K/(T:ℝ)≤(q:ℝ)/4:=by
      apply (div_le_iff₀ hT0).2
      have H:K≤(T:ℝ)*((q:ℝ)/4):=(div_le_iff₀ (by positivity:(0:ℝ)<(q:ℝ)/4)).1 (by linarith)
      linarith
    change μ A₁≤_ at h1
    change μ A₂≤_ at h2
    change μ _<x
    apply ((measure_mono hInc).trans (measure_union_le A₁ A₂)).trans_lt
    apply (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal (hE1.le.trans hSmall))) (h2.trans_eq (congrArg ENNReal.ofReal hE2))).trans_lt
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply (ENNReal.ofReal_le_ofReal (by linarith: (q:ℝ)/4+(q:ℝ)/4≤(q:ℝ))).trans_lt
    simpa using hqx
#print axioms lineCenteredCylinder_scaledMax_general
end
end ASEP1D
