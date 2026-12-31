import OseenActualNormalizedJet
import OseenActualEnergyTimeAlgebra
noncomputable section
namespace OseenStability
def frankDensity (k u:V) (J:M) : ℝ :=
  k 0*(tr J)^2+k 1*(dot u (curl J))^2+k 2*dot (cross u (curl J)) (cross u (curl J))
def variationDensity (k:V) (v:V→V) (t:ℝ) (x:V) : ℝ :=
  frankDensity k (actualVariation v t x) (actualVariationJet v t x)
def secondJ (e v:V) (E J:M) : M := fun i j=>-dot v v*E i j-2*e i*matVec (trans J) v j

theorem frank_density_timeJet (k e v:V) (E J:M) (hc:curl E=0) :
    JetAtZero (fun t=>frankDensity k (normalized e v t) (normalizedJ e v E J t))
      (k 0*(tr E)^2) (2*k 0*tr E*tr J)
      (2*k 0*((tr J)^2+tr E*(-dot v v*tr E-2*dot e (matVec (trans J) v)))+
        2*k 1*(dot e (curl J))^2+2*k 2*dot (cross e (curl J)) (cross e (curl J))) := by
  let u2:V:=fun i=>-dot v v*e i
  let J2:=secondJ e v E J
  have hU (i:Fin 3) : JetAtZero (fun t=>normalized e v t i) (e i) (v i) (u2 i):=
    normalized_component_timeJet e v i
  have hJ (i j:Fin 3):JetAtZero (fun t=>normalizedJ e v E J t i j) (E i j) (J i j) (J2 i j):=
    normalizedJ_component_timeJet e v E J i j
  have hD:=jet_trace hJ
  have hC:=jet_dot hU (jet_curl hJ)
  have hB:=jet_cross hU (jet_curl hJ)
  let bend2:V:=fun i=>cross u2 (curl E) i+2*cross v (curl J) i+cross e (curl J2) i
  have hB' (i:Fin 3) : JetAtZero (fun t=>cross (normalized e v t) (curl (normalizedJ e v E J t)) i) 0 (cross e (curl J) i) (bend2 i) := by
    fin_cases i
    · simpa [hc,bend2,cross] using hB 0
    · simpa [hc,bend2,cross] using hB 1
    · simpa [hc,bend2,cross] using hB 2
  have hBs:=jet_dot_zero hB'
  have hCs:=hC.sq
  have hDs:=hD.sq
  have hTot:=(((jet_const (k 0)).mul hDs).add ((jet_const (k 1)).mul hCs)).add ((jet_const (k 2)).mul hBs)
  have htr : tr J2=-dot v v*tr E-2*dot e (matVec (trans J) v) := by unfold J2 secondJ tr dot;ring
  rw [htr,hc] at hTot
  simp only [dot,Pi.zero_apply,mul_zero,zero_mul,add_zero,zero_add,zero_pow (by decide : 2≠0),one_mul] at hTot
  convert hTot using 1
  all_goals try simp [frankDensity,dot]
  all_goals ring

theorem radial_jet_trace (x:V) (hx:x≠0) : tr (jet radial x)=2/radius x := by
  have hu:=radial_unit x hx
  unfold tr jet
  simp_rw [pd_radial x hx]
  simp [proj]
  field_simp [(radius_pos x hx).ne']
  unfold dot at hu
  nlinarith only [hu]

theorem radial_jet_curl (x:V) (hx:x≠0) : curl (jet radial x)=0 := by
  funext i
  unfold curl jet
  simp_rw [pd_radial x hx]
  fin_cases i <;> simp [proj,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> ring

def splaySecond (v:V→V) (x:V) : ℝ :=
  (D v x)^2-4*dot (Z v x) (Z v x)-4*dot (W v x) (Z v x)
def secondDensity (k:V) (v:V→V) (x:V):ℝ :=
  2*k 0*splaySecond v x+2*k 1*(C v x)^2+2*k 2*B v x

theorem actual_density_timeJet (k:V) (v:V→V) (x:V) (hx:x≠0):
    JetAtZero (fun t=>variationDensity k v t x)
      (k 0*(2/radius x)^2) (2*k 0*(2/radius x)*D v x) (secondDensity k v x) := by
  have hh:=frank_density_timeJet k (radial x) (v x) (jet radial x) (jet v x) (radial_jet_curl x hx)
  rw [radial_jet_trace x hx] at hh
  have he:=dot_matVec_trans (radial x) (v x) (trans (jet v x))
  have hs : dot (radial x) (matVec (trans (jet v x)) (v x)) = dot (v x) (W v x) := by
    simpa [W,trans] using he
  rw [hs] at hh
  convert hh using 1
  unfold secondDensity splaySecond D C B Z radialQuotient dot
  ring
  -- equal rational expressions
  <;> field_simp [(radius_pos x hx).ne']
  <;> ring

#print axioms frank_density_timeJet
#print axioms actual_density_timeJet
end OseenStability
