import ASEPGenericJ1DyadicKnotWarp
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1FloorStep (n:ℕ)(x:ASEPJ1Path):ASEPJ1Path:=⟨fun k t=>x.eval k (asepDyadicFloorNode n t)⟩
theorem asepFiniteMonotoneDyadicWarp {I:Type*}[Fintype I](c:I→ℝ→ℕ)(hc:∀i,Monotone (c i))
    (hR:∀i,∀t∈Set.Icc (0:ℝ) 1,∃u>t,∀v,t≤v→v<u→c i v=c i t):
    ∃N:ℕ,∀ᶠn:ℕ in atTop,∃l:ASEPJ1TimeChange,
      (∀t:ASEPBrownianInterval,|(l t:ℝ)-(t:ℝ)|≤(N:ℝ)*((2:ℝ)^n)⁻¹)∧
      (∀t:ASEPBrownianInterval,∀i,c i t.val=c i (asepDyadicFloorNode n (l t)).val):=by
  let S0:Finset ℝ:=Finset.univ.biUnion fun i:I=>(Finset.range (c i 1+1)).image (asepThresholdTime (c i))
  let S:=S0.filter fun a=>0<a∧a<1
  refine ⟨S.card,?_⟩
  have hs(a:ℝ)(ha:a∈S):0<a∧a<1:=(Finset.mem_filter.mp ha).2
  filter_upwards [asepFiniteInteriorDyadicWarp S hs] with n hn
  obtain ⟨l,hl,hl'⟩:=hn
  refine ⟨l,hl,fun t=>?_⟩
  apply asepFiniteMonotoneThresholdDetermines c hc hR
  intro i j hj
  let a:=asepThresholdTime (c i) j
  have ha:a∈Set.Icc (0:ℝ) 1:=(asepThresholdTimeAttained (c i) j hj (hR i)).1
  let aa:ASEPBrownianInterval:=⟨a,ha⟩
  have hm:(l aa:ℝ)=asepDyadicCeilReal n a:=by
    by_cases h0:a=0
    · have e:aa=(⊥:ASEPBrownianInterval):=Subtype.ext h0
      rw [e,OrderIso.map_bot,h0,(asepDyadicCeilEndpoints n).1]
      rfl
    · by_cases h1:a=1
      · have e:aa=(⊤:ASEPBrownianInterval):=Subtype.ext h1
        rw [e,OrderIso.map_top,h1,(asepDyadicCeilEndpoints n).2]
        rfl
      · apply hl' aa
        apply Finset.mem_filter.mpr
        refine ⟨?_,lt_of_le_of_ne ha.1 (Ne.symm h0),lt_of_le_of_ne ha.2 h1⟩
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩⟩
  change a≤t.val ↔ a≤(asepDyadicFloorNode n (l t)).val
  rw [asepDyadicCeilFloorCharacter,←hm]
  change aa≤t↔l aa≤l t
  exact l.le_iff_le.symm
def asepJ1FiniteCountPath {I:Type*}[Fintype I](c:I→ℝ→ℕ)(w:Fin 2→I→ℝ)(b:Fin 2→ℝ):ASEPJ1Path:=
  ⟨fun k t=>(∑i:I,w k i*(c i t.val:ℝ))-b k*t.val⟩
theorem asepJ1FiniteCountStepLimit {I:Type*}[Fintype I](c:I→ℝ→ℕ)(hc:∀i,Monotone (c i))
    (hR:∀i,∀t∈Set.Icc (0:ℝ) 1,∃u>t,∀v,t≤v→v<u→c i v=c i t)
    (w:Fin 2→I→ℝ)(b:Fin 2→ℝ):
    Tendsto (fun n=>asepJ1FloorStep n (asepJ1FiniteCountPath c w b)) atTop (𝓝 (asepJ1FiniteCountPath c w b)):=by
  let x:=asepJ1FiniteCountPath c w b
  obtain ⟨N,H⟩:=asepFiniteMonotoneDyadicWarp c hc hR
  let B:=1+∑k:Fin 2,|b k|
  have hB:0≤B:=by unfold B;positivity
  have hBk(k:Fin 2):|b k|≤B:=by unfold B;linarith [Finset.single_le_sum (fun j _=>abs_nonneg (b j)) (Finset.mem_univ k)]
  have hpow:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=by simp_rw [←inv_pow];exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim:Tendsto (fun n:ℕ=>B*((N:ℝ)+1)*((2:ℝ)^n)⁻¹) atTop (𝓝 0):=by simpa using hpow.const_mul (B*((N:ℝ)+1))
  apply Metric.tendsto_nhds.2
  intro e he
  filter_upwards [H,hlim.eventually (gt_mem_nhds he)] with n hn hn'
  obtain ⟨l,hl,hcount⟩:=hn
  rw [dist_comm]
  apply lt_of_le_of_lt _ hn'
  apply asepJ1DistControl x _ l _ (by positivity)
  · intro t
    have h: (N:ℝ)≤B*((N:ℝ)+1):=by
      have hB1:1≤B:=by unfold B;have H:(0:ℝ)≤∑j:Fin 2,|b j|:=Finset.sum_nonneg (fun j _=>abs_nonneg (b j));linarith
      nlinarith
    exact (hl t).trans (mul_le_mul_of_nonneg_right h (by positivity))
  · intro k t
    have hD:|t.val-(asepDyadicFloorNode n (l t)).val|≤((N:ℝ)+1)*((2:ℝ)^n)⁻¹:=by
      have h1:=hl t
      have h2:=asepDyadicFloorNodeClose n (l t)
      calc
        _≤|t.val-(l t:ℝ)|+|(l t:ℝ)-(asepDyadicFloorNode n (l t)).val|:=abs_sub_le _ _ _
        _≤_:=by rw [abs_sub_comm t.val (l t:ℝ),abs_of_nonneg h2.1];linarith [h2.2]
    change |(∑i:I,w k i*(c i t.val:ℝ))-b k*t.val-((∑i:I,w k i*(c i (asepDyadicFloorNode n (l t)).val:ℝ))-b k*(asepDyadicFloorNode n (l t)).val)|≤_
    simp_rw [←hcount t]
    rw [show (∑i:I,w k i*(c i t.val:ℝ))-b k*t.val-((∑i:I,w k i*(c i t.val:ℝ))-b k*(asepDyadicFloorNode n (l t)).val)=
      -(b k*(t.val-(asepDyadicFloorNode n (l t)).val)) by ring,abs_neg,abs_mul,mul_assoc]
    exact mul_le_mul (hBk k) hD (abs_nonneg _) hB
#print axioms asepFiniteMonotoneDyadicWarp
#print axioms asepJ1FiniteCountStepLimit
end
end ASEPTwoPin
