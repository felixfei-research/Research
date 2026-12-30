import ASEP1DLabResidualEnergySmall
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem additiveEnergy_linearBound (E:NNReal→NNReal→ℝ)
    (hAdd:∀s t u:NNReal,s≤t→t≤u→E s u=E s t+E t u)
    (A B:ℝ) (hB:∀s t:NNReal,s≤t→E s t≤A*((t:ℝ)-(s:ℝ))+B*((t:ℝ)-(s:ℝ))^2)
    (s t:NNReal) (hst:s≤t):
    E s t≤A*((t:ℝ)-(s:ℝ)):=by
  let D:ℝ:=(t:ℝ)-(s:ℝ)
  have Hd:∀n:ℕ,E s t≤A*D+B*D*(rankMeshWidth s t n:ℝ):=by
    intro n
    let d:=rankMeshWidth s t n
    let τ:=rankMeshTime s d
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    have hτ0:τ 0=s:=by simp [τ,rankMeshTime]
    have hτn:τ (n+1)=t:=rankMeshTime_end s t hst n
    have H(k:ℕ):E s (τ k)≤(k:ℝ)*(A*(d:ℝ)+B*(d:ℝ)^2):=by
      induction k with
      | zero=>
        rw [hτ0]
        have h:=hAdd s s s le_rfl le_rfl
        simp
        linarith
      | succ k ih=>
        have hk:s≤τ k:=by rw [←hτ0];exact hτ (Nat.zero_le _)
        have hkk:τ k≤τ (k+1):=hτ (Nat.le_succ _)
        have hsmall:=hB (τ k) (τ (k+1)) hkk
        have he:((τ (k+1):NNReal):ℝ)-(τ k:ℝ)=(d:ℝ):=by unfold τ;rw [rankMeshTime_succ];push_cast;ring
        rw [he] at hsmall
        rw [hAdd s (τ k) (τ (k+1)) hk hkk]
        push_cast
        linarith
    have Hn:=H (n+1)
    rw [hτn] at Hn
    have hMul:(n+1:ℝ)*(d:ℝ)=D:=by
      have h:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
      change (((n+1:NNReal)*rankMeshWidth s t n:NNReal):ℝ)=((t-s:NNReal):ℝ) at h
      rw [NNReal.coe_sub hst] at h
      push_cast at h
      exact h
    calc
      _≤((n+1:ℕ):ℝ)*(A*(d:ℝ)+B*(d:ℝ)^2):=Hn
      _=A*D+B*D*(d:ℝ):=by push_cast;rw [←hMul];ring
  have hd0:Tendsto (fun n:ℕ=>(rankMeshWidth s t n:ℝ)) atTop (𝓝 0):=by
    apply tendsto_order.mpr
    exact ⟨fun a ha=>Eventually.of_forall fun n=>ha.trans_le (rankMeshWidth s t n).2,fun a ha=>rankMeshWidth_small s t hst a ha⟩
  have hlim:Tendsto (fun n:ℕ=>A*D+B*D*(rankMeshWidth s t n:ℝ)) atTop (𝓝 (A*D)):=by simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hd0.const_mul (B*D))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall Hd)
#print axioms additiveEnergy_linearBound
end
end ASEP1D
