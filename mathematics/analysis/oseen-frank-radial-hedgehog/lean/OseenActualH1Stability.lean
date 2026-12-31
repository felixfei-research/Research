import OseenActualH1TangentClosure
open MeasureTheory Filter Set BigOperators
noncomputable section
namespace OseenStability

def DH (J:V→M) (x:V):ℝ := tr (J x)
def CH (J:V→M) (x:V):ℝ := dot (radial x) (curl (J x))
def BHVec (J:V→M) (x:V):V := cross (radial x) (curl (J x))
def PH (v:V→V) (x:V):V := fun i=>radialQuotient (fun y=>v y i) x
def QH (k:V) (v:V→V) (J:V→M) :ℝ :=
  k 0*(∫ x,(DH J x)^2)+k 1*(∫ x,(CH J x)^2)+
    k 2*(∫ x,dot (BHVec J x) (BHVec J x))-2*k 0*(∫ x,dot (PH v x) (PH v x))

theorem L2Converges.dot_self_integral {f:ℕ→V→V} {u:V→V} (hf:∀ i,L2Converges (fun n x=>f n x i) (fun x=>u x i)):
    Tendsto (fun n=>∫ x,dot (f n x) (f n x)) atTop (nhds (∫ x,dot (u x) (u x))) := by
  have h0:=(hf 0).sq_integral
  have h1:=(hf 1).sq_integral
  have h2:=(hf 2).sq_integral
  have hF(n:ℕ)(i:Fin 3):Integrable (fun x=>(f n x i)^2):=((hf i).choose n).integrable_sq
  have hU(i:Fin 3):Integrable (fun x=>(u x i)^2):=((hf i).choose_spec.choose).integrable_sq
  simp_rw [pow_two] at hF hU
  have he(n:ℕ):(∫ x,dot (f n x) (f n x))=(∫ x,(f n x 0)^2)+(∫ x,(f n x 1)^2)+(∫ x,(f n x 2)^2) := by
    simp_rw [dot,pow_two]
    calc
      _ = (∫ x,f n x 0*f n x 0+f n x 1*f n x 1)+(∫ x,f n x 2*f n x 2) :=
        integral_add ((hF n 0).add (hF n 1)) (hF n 2)
      _ = _ := by
        rw [show (∫ x,f n x 0*f n x 0+f n x 1*f n x 1)=_ from integral_add (hF n 0) (hF n 1)]
  have he' :(∫ x,dot (u x) (u x))=(∫ x,(u x 0)^2)+(∫ x,(u x 1)^2)+(∫ x,(u x 2)^2) := by
    simp_rw [dot,pow_two]
    calc
      _ = (∫ x,u x 0*u x 0+u x 1*u x 1)+(∫ x,u x 2*u x 2) :=integral_add ((hU 0).add (hU 1)) (hU 2)
      _ = _ := by rw [show (∫ x,u x 0*u x 0+u x 1*u x 1)=_ from integral_add (hU 0) (hU 1)]
  simp_rw [he,he']
  exact (h0.add h1).add h2

theorem QH_convergence (k:V) (a:ℕ→V→V) (v:V→V) (J:V→M)
    (ha:∀ n,compactCore (a n))
    (hv:∀ i,L2Converges (fun n x=>a n x i) (fun x=>v x i))
    (hj:∀ i j,L2Converges (fun n x=>jet (a n) x i j) (fun x=>J x i j)) :
    Tendsto (fun n=>Q k (a n)) atTop (nhds (QH k v J)) := by
  have hD:L2Converges (fun n=>D (a n)) (DH J):=((hj 0 0).add (hj 1 1)).add (hj 2 2)
  have hCurl(i:Fin 3):L2Converges (fun n x=>curl (jet (a n) x) i) (fun x=>curl (J x) i) := by
    fin_cases i
    · exact (hj 2 1).sub (hj 1 2)
    · exact (hj 0 2).sub (hj 2 0)
    · exact (hj 1 0).sub (hj 0 1)
  have hC:L2Converges (fun n=>C (a n)) (CH J):=L2Converges.radial_dot hCurl
  have hB(i:Fin 3):L2Converges (fun n x=>cross (radial x) (curl (jet (a n) x)) i) (fun x=>BHVec J x i) := by
    fin_cases i
    · exact ((hCurl 2).radial_mul 1).sub ((hCurl 1).radial_mul 2)
    · exact ((hCurl 0).radial_mul 2).sub ((hCurl 2).radial_mul 0)
    · exact ((hCurl 1).radial_mul 0).sub ((hCurl 0).radial_mul 1)
  have hP(i:Fin 3):L2Converges (fun n x=>Z (a n) x i) (fun x=>PH v x i) :=
    weighted_component_converges a v J ha hv hj i
  have HD:=hD.sq_integral
  have HC:=hC.sq_integral
  have HB:=L2Converges.dot_self_integral hB
  have HP:=L2Converges.dot_self_integral hP
  unfold Q QH
  exact (((tendsto_const_nhds.mul HD).add (tendsto_const_nhds.mul HC)).add (tendsto_const_nhds.mul HB)).sub (tendsto_const_nhds.mul HP)

theorem PH_positive (v:V→V) (h:∀ i,L2mem (fun x=>PH v x i)) (hv:¬v=ᵐ[volume]0) :
    0<∫ x,dot (PH v x) (PH v x) := by
  have hI(i:Fin 3):Integrable (fun x=>(PH v x i)^2):=(h i).integrable_sq
  simp_rw [pow_two] at hI
  have he:(∫ x,dot (PH v x) (PH v x))=
      ‖asL2 (fun x=>PH v x 0) (h 0)‖^2+‖asL2 (fun x=>PH v x 1) (h 1)‖^2+‖asL2 (fun x=>PH v x 2) (h 2)‖^2 := by
    rw [l2_sq_integral _ (h 0),l2_sq_integral _ (h 1),l2_sq_integral _ (h 2)]
    simp_rw [dot,pow_two]
    calc
      _ = (∫ x,PH v x 0*PH v x 0+PH v x 1*PH v x 1)+(∫ x,PH v x 2*PH v x 2) :=integral_add ((hI 0).add (hI 1)) (hI 2)
      _ = _ := by rw [show (∫ x,PH v x 0*PH v x 0+PH v x 1*PH v x 1)=_ from integral_add (hI 0) (hI 1)]
  by_contra! hle
  rw [he] at hle
  have h0:asL2 (fun x=>PH v x 0) (h 0)=0 := by
    apply norm_eq_zero.mp;nlinarith only [hle,sq_nonneg ‖asL2 (fun x=>PH v x 1) (h 1)‖,sq_nonneg ‖asL2 (fun x=>PH v x 2) (h 2)‖]
  have h1:asL2 (fun x=>PH v x 1) (h 1)=0 := by
    apply norm_eq_zero.mp;nlinarith only [hle,sq_nonneg ‖asL2 (fun x=>PH v x 0) (h 0)‖,sq_nonneg ‖asL2 (fun x=>PH v x 2) (h 2)‖]
  have h2:asL2 (fun x=>PH v x 2) (h 2)=0 := by
    apply norm_eq_zero.mp;nlinarith only [hle,sq_nonneg ‖asL2 (fun x=>PH v x 0) (h 0)‖,sq_nonneg ‖asL2 (fun x=>PH v x 1) (h 1)‖]
  have hz(i:Fin 3):asL2 (fun x=>PH v x i) (h i)=0 := by fin_cases i <;> assumption
  have hae(i:Fin 3):(fun x=>PH v x i)=ᵐ[volume]0 := by
    filter_upwards [(h i).coeFn_toLp,Lp.coeFn_zero ℝ 2 (volume:Measure V)] with x hx hy
    have hh:asL2 (fun x=>PH v x i) (h i) x=PH v x i:=hx
    rw [hz i] at hh
    exact hh.symm.trans hy
  apply hv
  filter_upwards [ae_all_iff.2 hae,OseenRecovery.nonzeroAE] with x hh hx
  funext i
  have hq:=hh i
  unfold PH radialQuotient at hq
  exact (div_eq_zero_iff.mp hq).resolve_right (radius_pos x hx).ne'

theorem actual_H1_Q_lower (k:V) (hk:∀ i,0≤k i) (v:V→V) (J:V→M)
    (h:puncturedH10 v J) (ht:∀ᵐ x ∂volume,dot (radial x) (v x)=0):
    margin k*(∫ x,dot (PH v x) (PH v x))≤QH k v J := by
  obtain ⟨a,ha,hv,hj⟩:=tangent_density v J h ht
  have hP(i:Fin 3):L2Converges (fun n x=>Z (a n) x i) (fun x=>PH v x i) :=
    weighted_component_converges a v J (fun n=>(ha n).1.1) hv hj i
  have hPconv:=L2Converges.dot_self_integral hP
  have hQconv:=QH_convergence k a v J (fun n=>(ha n).1.1) hv hj
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hPconv) hQconv
    (Eventually.of_forall (fun n=>Q_lower k hk (a n) (ha n).2))

theorem actual_H1_strict_Q (k:V) (hk:∀ i,0<k i) (hm:0<8*(k 1-k 0)+k 2)
    (v:V→V) (J:V→M) (h:puncturedH10 v J) (ht:∀ᵐ x ∂volume,dot (radial x) (v x)=0)
    (hv:¬v=ᵐ[volume]0) : 0<QH k v J := by
  have hkeep:=h
  obtain ⟨a,ha,hva,hj⟩:=h
  have hp(i:Fin 3):L2mem (fun x=>PH v x i):=
    (weighted_component_converges a v J (fun n=>(ha n).1) hva hj i).choose_spec.choose
  exact (mul_pos (margin_pos k hk hm) (PH_positive v hp hv)).trans_le
    (actual_H1_Q_lower k (fun i=>(hk i).le) v J hkeep ht)

#print axioms actual_H1_Q_lower
#print axioms actual_H1_strict_Q
end OseenStability
