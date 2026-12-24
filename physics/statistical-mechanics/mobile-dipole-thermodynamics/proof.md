# Thermodynamics of Hard-Core Dipoles in an Applied Field: A Local Bulk Law and the Nonlocal Shape Term

Felix Dongting Fei · December 24, 2026 (revised; original manuscript December 17, 2026)

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

**Abstract.** For bare mobile hard-core permanent dipoles in three dimensions at positive temperature and subpacking canonical density, including classical particles and Bose or Fermi spins or rigid rotors, we prove the thermodynamic free energy as one local joint density--moment convex cost plus the whole-space longitudinal projection energy. The formula applies to bounded open samples with null boundary measure and continuous applied fields, allowing density redistribution. It gives the ellipsoid law, the simultaneous continuum needle limit, a classical spatial-profile large-deviation principle, and componentwise quantum concentration of total moments. We also treat fixed lattice spins. In the continuum classical and quantum rotor fluids at positive density, polarization is strict for every nonzero field; for finite quantum spins we establish strict polarization at sufficiently large fields. No joint noncommuting profile large-deviation principle, extra short-range forces, induced dipoles, or close-packing microscopic limit is asserted.

## 1. The problem and the result

Lebowitz [L, §2, (3)] asks for the thermodynamic limit of permanent three-dimensional dipoles in an applied field, in particular the macroscopic shape law in ellipsoids. We treat **mobile hard-core dipoles in the continuum**, including Bose and Fermi statistics, and also lattice spins. We obtain a formula for general shapes, not just ellipsoids. It involves a single convex local cost for particle and dipole densities and the whole-space longitudinal projection. In particular it allows redistribution of the particles.

For zero field see [G, BGW, L]. For dipolar Ising boundary effects Smith and Perram [SP, §2, (2.3)] assume existence and uniform continuity in magnetization of the simple-boundary constrained limit. Alastuey and Ballenegger [AB, §§2.2, 3] treat mobile rigid dipoles in linear response, taking bulk limits and correlation properties as input. Mori [M, §2, (11)–(14)] obtains general-shape variational thermodynamics for Kac-scaled spin interactions with singularity exponent $\alpha<d_{\rm space}$, not bare critical dipoles. For classical fixed-length spins on the cubic lattice, Jiang, Qiu, Liu, Hao and Zhang [J, Theorem 1.1] have obtained the **ellipsoid law**, differentiability and the magnetization large-deviation principle. In this case even the internal-field minus sign follows by convex duality from [J, (1.4)]. Their proof uses a lattice Green kernel, stationary laws, projected pressure and divergence-free phase profiles; we credit in particular the phase mixing idea [J, §5.1, Lemma 5.1]. Our proof instead isolates a spatial scale at which a compactly supported cancellation works inside each cell, both before and **after** dipolar projection. It gives upper and lower bounds with the same local cost, even for quantum states with no joint law of the three spin components. We also address the proposed form [BGW, §II.A, (5)]: with the field coupling in [L], the sign of the explicit demagnetization energy is different depending on whether one uses a constrained bulk cost or a free energy **already evaluated at the internal field**.

### Models

Use units with Boltzmann constant one, temperature $T>0$, $\beta=1/T$, dipole strength $d>0$. For centers $x_i$, moments $\mu_i$ and applied field $E$ the interaction and field energy are
$$
 U=\sum_{i<j}\mu_i\cdot B(x_i-x_j)\mu_j-\sum_i E(x_i/L)\cdot\mu_i,\qquad
 B(x)=\frac{I-3\hat x\hat x^\top}{|x|^3},\quad \hat x=x/|x|.                \tag{1}
$$
No periodic images, neutralizing terms or rescaling of the interaction strength are used. The sample is $LD$ with $D\subset\mathbb R^3$ bounded, open, of positive volume and with boundary of Lebesgue measure zero. Write $V_L=L^3|D|$. The field can be any continuous function on $\bar D$, including a constant of arbitrary size.

* In the continuum impose $|x_i-x_j|>a$, $a>0$, and $x_i\in LD$. Use any sequence of integers $N$ with $N/V_L\to\rho$, $0\le\rho<\rho_{\rm pack}$, the supremal number density of sphere packings at this exclusion distance.
* On the lattice put one dipole at every site of $\mathbb Z^3\cap LD$, so $\rho=1$. There is no positional kinetic energy. The argument also works on any fixed Bravais lattice, with the site density in place of 1, using primitive parallelotopes in place of unit cubes as specified below.
* Classically $\mu_i=d n_i$ with $n_i\in S^2$ and normalized area measure. Integrate $\exp(-\beta U)$ with the product orientation measure, and in the continuum also Lebesgue measure of centers divided by $N!$. A classical translational kinetic factor merely adds an affine function of the density.
* Quantum mechanically use spins of any fixed positive spin $s$, $\mu=d S/\sqrt{s(s+1)}$ in units $\hbar=1$, or rigid rotors on $S^2$, $\mu=d n$ by multiplication. Take the trace of $\exp(-\beta(K+U))$. The nonnegative kinetic energy $K$ consists of any fixed positive multiple of the sum of negative position Laplacians for mobile particles, and any fixed positive multiple of the sum of negative spherical Laplacians for rotors, with absent terms omitted. In the continuum impose Dirichlet conditions on the allowed open position configuration space and use either symmetric or antisymmetric states including internal variables. On the lattice use the tensor product. Thus $\sum_\alpha\mu_\alpha^2=d^2 I$ but components need not commute.

Let $F_L=-T\log Z_L$ in the corresponding convention. The ensembles are canonical. When using $K$ in classical formulas set $K=0$. Neither arbitrary extra short-range potentials nor induced dipoles are needed or asserted here.

### Limit formulas

Let $P$ on $L^2(\mathbb R^3;\mathbb R^3)$ have Fourier multiplier $kk^\top/|k|^2$ (the value at 0 is immaterial). Extend macroscopic dipole densities by zero.

**Theorem 1.** For each model there is a proper lower semicontinuous convex function $g(r,m)$ of the local number density $r$ and moment per volume $m\in\mathbb R^3$, independent of $D,E$ and given by the cell construction in §3. It is bounded below, even in $m$ and, in the continuum, isotropic in $m$. Its effective domain is bounded, with $|m|\le d r$. On the lattice the density coordinate is fixed. With the infimum taken over measurable profiles satisfying $\int_D r=\rho|D|$, one has
$$
 \lim_{L\to\infty}F_L/V_L=f_{D,\rho}(E)
 =\frac{1}{|D|}\min_{r,m}\left[
    \int_D\big(g(r(x),m(x))-E(x)\cdot m(x)\big)\,dx
                 +2\pi\|P(1_Dm)\|_2^2\right].                       \tag{2}
$$
The minimum is finite. All minimizers have the same longitudinal projection and the same total moment. For constant fields $f_{D,\rho}$ is $C^{1,1}$, and minus its gradient is the limiting mean moment per volume. In zero field the limit is $g(\rho,0)$.

**Theorem 2.** In an ellipsoid with constant field,
$$
 f_{D,\rho}(E)=\min_m\big[g(\rho,m)+2\pi m^\top N_D m-E\cdot m\big],    \tag{3}
$$
where $N_D$ is the positive definite demagnetizing tensor of trace 1. The minimizing vector $m_D$ is unique, and the total dipole divided by volume converges to $m_D$ in mean square, componentwise also for quantum systems. More generally the concentration holds for the common average moment in (2) for constant fields. Classically, the empirical profiles of particle and moment densities have a full weak-measure large-deviation principle described in §6.

In the continuum put $f_{\rm int}(r,H)=\min_m(g(r,m)-H\cdot m)$ where finite. At the densities of the theorem this is the actual thermodynamic limit for uniform field $H$ along a prolate spheroid's axis with transverse semiaxes tending to infinity and aspect ratio tending to infinity, with no ordering of the limits. In (3), with $H=E-4\pi N_D m_D$,
$$
               f_{D,\rho}(E)=f_{\rm int}(\rho,H)-2\pi m_D^\top N_D m_D.    \tag{4}
$$
Thus the positive energy in (3) must be **subtracted** in (4), not added as in [BGW, (5)] if the ordinary applied-field free energy is used. The discrepancy is extensive. For the classical fluid and the quantum rotor fluid there is strict polarization $E\cdot m_D>0$ at **every** nonzero field and positive density. This gives strict shape dependence already between spheroids with different axial demagnetization factors in an axial field. For finite quantum spins we establish strict polarization at sufficiently large fields; the limit formulas do not require a lower bound on the field.

## 2. A two-scale field estimate

Choose a nonnegative smooth radial mollifier $\eta$ of integral 1 supported in a ball of radius less than half the hard-core distance or lattice spacing. On a lattice take it small enough that its translate at a site fits strictly within the centered primitive cell. Throughout, a field may be operator valued. Write
$$
 M(y)=\sum_i\eta(y-x_i)\mu_i,\qquad
 \langle\|A\|^2\rangle=\int\sum_{\alpha=1}^3
                           \langle A_\alpha(y)^*A_\alpha(y)\rangle\,dy .
$$
For a quantum state all spatial $L^2$ estimates are ordinary Hilbert space estimates applied to $A_\alpha(y)$ acting on a purification, or equivalently to $A_\alpha(y)\sqrt{\Gamma}$ in Hilbert–Schmidt norm for density matrix $\Gamma$. In the classical case include averaging over the probability space. The components of $M$ are uniformly bounded pointwise by packing. With $U_0$ denoting (1) without the field,
$$
 \langle U_0\rangle=2\pi\langle\|PM\|^2\rangle-c_* N,\qquad
                    c_*=(2\pi d^2/3)\int\eta^2 .                    \tag{5}
$$
Indeed $4\pi P$ has kernel $-\nabla\nabla^\top |x|^{-1}$ in distributions, equal to $B$ away from zero. For distinct particles the double smearing leaves the kernel unchanged by harmonicity and the mean-value theorem. For the diagonal the smeared matrix is scalar by rotation and has trace $4\pi\int\eta^2$. This proves (5) even for noncommuting components; compare the self-energy argument [BGW, §IV.A]. In particular $|U_0|\le C N$ in form sense, by contractivity and disjoint supports.

Fix another smooth radial probability kernel $G$ supported in the unit ball and write $G_t$ for convolution at radius $t$. The operator
$$
                             P(I-G_t)                              \tag{6}
$$
has kernel supported in the closed ball of radius $t$: outside that ball convolution of the Hessian kernel with $G_t$ leaves it unchanged. Moreover, on compactly supported $L^2$ inputs its output has integral zero, since its multiplier extends continuously at zero with value zero. This simultaneous cancellation will be used with many different radii.

**Lemma 3 (locality after subtraction).** In disjoint cubes $C$ of side $l_C$, suppose $M_C$ is supported in $C$, $A_C$ a spatially constant vector there, both uniformly bounded in the pointwise Hilbert norm. They need not be independent, and $A_C$ may be an observable. Put $R_C=M_C-1_C A_C$ and choose $0<t_C<l_C/4$. With $V=\sum |C|$ set
$$
             b_*=\sum_C(\langle\|G_{t_C} R_C\|^2\rangle
                                  + |C|t_C/l_C).
$$
Then
$$
 \left|\left\langle\left\|P\sum_C M_C\right\|^2\right\rangle
 -\left\langle\left\|P\sum_C1_C A_C\right\|^2\right\rangle
 -\sum_C\langle\|P R_C\|^2\rangle\right|\le C_1\sqrt{V b_*}.        \tag{7}
$$

**Proof.** Trim $R_C$ to points at distance greater than $t_C$ from the boundary and apply $I-G_{t_C}$ to this trim, obtaining $h_C$. Both $h_C$ and $Ph_C$ are supported in $C$, and $Ph_C$ has integral zero. Also
$\sum\langle\|h_C-R_C\|^2\rangle\le C_2 b_*$ by the layer volume and contraction. This is also the squared error for the sums since the supports are disjoint. For $h_C$ in place of $R_C$ the projected squares add exactly, including orthogonality to the projected piecewise constant term by self-adjointness of $P$. Returning to $R_C$ costs at most the indicated error by Cauchy–Schwarz. $\square$

**Lemma 4 (finding the scale).** Suppose $M$ has uniformly bounded pointwise Hilbert norm and $\langle\|M\|^2\rangle\le C V_L$. For any region of volume $V_L$ admitting interior grid cubes of sides $l\le L^{2/3}$ covering all but $o(V_L)$ uniformly as $L\to\infty$, one can choose a grid scale $l\to\infty$ and $1\le t=o(l)$ for which
$$
 \sum_C\langle\|G_t(1_C M-1_C A_C)\|^2\rangle=o(V_L),\qquad
                      A_C=|C|^{-1}\int_C M .                     \tag{8}
$$
Here and below the cubes have disjoint interiors. If the cut fields $1_CM$ are changed with total squared error $o(V_L)$, retaining or recomputing their averages, (8) persists.

**Proof.** For dyadic $t$ in $[L^{1/4},L^{1/2}]$, Plancherel gives
$$
       \sum_t t^2\langle\|\nabla G_t M\|^2\rangle\le C V_L ,
$$
by summability of the multiplier squares on geometric progressions. Choose one term of size $O(V_L/\log L)$ and take $l$ within 1 of $t(\log L)^{1/4}$. Away from the boundary strip the smoothed difference in (8) is $G_t M-A_C$. The strip including outside leakage costs $O(V_L t/l)$. The averages of $G_t M$ and $M$ on a cube differ by $O(t/l)$ by the boundary strip estimate in $L^1$. The remaining cost by Poincaré is at most $C l^2\langle\|\nabla G_t M\|^2\rangle=o(V_L)$. Contractions give the last assertion. $\square$

These estimates hold on dilates of any fixed parallelotope (with constants depending on its geometry). On a Bravais lattice we use blocks of $l^3$ primitive cells, with $l$ an integer and $|C|=l^3$ times the primitive volume. The same scale selection works with $L$ replaced by any parameter tending to infinity for which the covering property holds, in particular the smaller semiaxis for the expanding needles. For fixed $D$ the property follows from the vanishing relative volume of its shrinking macroscopic boundary neighborhoods.

## 3. The bulk cost

We use the Gibbs variational formula: minimize energy minus $T$ times entropy over states (Gibbs' inequality). Entropy $S$ means $-\int f\log f$ relative to the stated classical reference or von Neumann entropy. When local particle numbers vary, take the direct sum of the canonical references over the numbers. The classical measure on unordered configurations then factorizes on disjoint regions by the factorials. Quantum number sectors are orthogonal; Fock space over a direct sum is a tensor product for bosons, and after fixing a factor ordering also as a Hilbert space for fermions. We only need number-preserving local observables, which act in the usual tensor factors.

Here are useful uniform bounds. Packing bounds the number of centers in any region by a constant times the volume of its fixed-radius enlargement. In any bounded open continuum region $B$,
$$
          \tfrac12\langle K\rangle-TS\ \ge\ -C|B|-C\langle N\rangle .       \tag{9}
$$
Indeed add a positive constant per particle and bound the shifted ideal grand partition sum with half kinetic energy, dropping hard cores. Classically it is at most $\exp(C|B|)$. Quantum mechanically the Dirichlet one-particle heat trace is at most $C|B|$ by the free heat kernel bound and the finite internal heat trace (also for a spherical rotor). The bosonic product over modes bounds the fermionic one and has log at most $C|B|$ by the positive shift. The hard-core restrictions only reduce the partition sums by form restriction and min-max. The lattice bound uses the one-site heat trace or classical probability reference. These arguments also justify finiteness of the entropies for quantum states of finite kinetic energy and the finite-volume Gibbs formula whenever the allowed space is nonempty. In the continuum the coefficient of $\langle N\rangle$ on the right can instead be any fixed positive number with the volume constant tending to zero as that number increases. In particular kinetic energy per volume is bounded for states with bounded free energy per volume on our samples, by (5), (9).

A cell is a cube $C$ of side $l$ (any orientation in the continuum; on a lattice use the blocks above). In a mobile cell confine the centers to the interior at distance greater than $2a$ from its boundary, with Dirichlet conditions in the quantum case. A cell state has a **fixed** allowed number $n$, finite entropy and finite kinetic energy. Its data are
$$
 \begin{split}
 r_C&=n/|C|,\qquad m_C=|C|^{-1}\langle\textstyle\sum_i\mu_i\rangle,\\
 e_C&=|C|^{-1}\left[\langle K\rangle-TS-c_*n+
                 2\pi\langle\|P(M_C-1_Cm_C)\|^2\rangle\right].
 \end{split}                                                        \tag{10}
$$
Here $M_C$ is the actual smeared field, supported inside $C$. In particular the subtraction **inside the squared norm** uses a numerical vector, not a selected pure phase.

For $0<\delta<1/4$ retain the cells with $l\ge1/\delta$ and some $1\le t\le\delta l$ satisfying
$$
              \langle\|G_t(M_C-1_C m_C)\|^2\rangle\le\delta |C|.      \tag{11}
$$
Let $K_\delta$ be the closed convex hull in finite-dimensional space of all $(r_C,m_C,e')$ with $e'\ge e_C$ for retained cells. Define
$$
                         {\rm epi}\ g=\bigcap_{\delta>0} K_\delta ,   \tag{12}
$$
with the intersection over the indicated small parameters. By (9) and packing the sets have a uniform lower cost bound and bounded first coordinates. They are nested and upward closed. The moment bound follows by testing against unit vectors. Time reversal for spins (the simultaneous antiunitary spin reversal with positional conjugation), inversion of the orientation for rotors or classical spins, and spatial rotation together with dipole rotation in the continuum give the asserted symmetries. This definition uses only independent finite-sample data and no thermodynamic-limit ansatz.

We record explicit finite-cost points. In the continuum the packing supremum can be approached by periodic point sets with strict clearance: take a large cube from a near-optimal packing, repeat with a fixed padded gap, and dilate slightly. Conversely any large finite cube packing can be repeated this way, giving the same packing bound in the limit. In particular for any $\rho<\rho_{\rm pack}$ there is a periodic family of disjoint small position balls, with even arbitrary choices of one point per ball mutually at distances $>a$, of number density strictly larger than $\rho$. Use independent bounded positional densities on those balls, or normalized smooth compactly supported orbitals in them with the proper statistics. One particle per occupied ball gives ordinary tensor-product expectations for our local observables in either statistics. Assign independent identical internal states of finite cost, with mean zero or nonzero. Keeping complete periods inside the margin and taking increasing cubes gives bounded $e_C$. Indeed (5)'s contraction estimate applies also after the subtraction. Condition (11) holds with a parameter tending to zero: the mean in the bulk is periodic and convolution at $t=\sqrt l$ converges to its spatial average by Fourier series or averaging periods. The boundary layer is negligible, and the integrated variance of the smoothed sum is $O(n t^{-3})$ by independence, since each particle field after smoothing has squared norm $O(t^{-3})$. The same proof works for the lattice product. Empty continuum cells have zero cost. Convexity now gives $g(\rho,0)<\infty$, and finite cost at some nonzero moments in every direction for positive density. For $r=0$ the only finite point in the moment variable is zero, with $g(0,0)=0$ by the adjustable shift in (9).

The ball construction has another use. In a large subregion with negligible relative boundary layer, **any** prescribed number up to $(\rho+\epsilon)$ times its volume, for some fixed $\epsilon>0$, can be inserted with cost bounded above by a constant times volume, leaving a prescribed fixed margin at the boundary. Just occupy a subset of these balls. The constants may depend on the density gap to packing. Only the kinetic and entropy costs, the field bound and (5) are needed for such insertions.

## 4. Lower bound

We give the details for arbitrary sequences of states, including quantum ones. This will also be useful for concentration. Use states of bounded free energy per volume; otherwise take the subsequence of interest. Evaluate (8) on the smeared field and use the selected interior grid cells. The discarded layer, including all fixed-width strips at grid faces, has volume $o(V_L)$ even with bounded enlargement.

### 4.1. Spatial localization

Classically restrict to the cells with the stated center margin and retain an exterior for the rest. On a lattice split sites by the blocks. Local entropy sums bound the original entropy above by subadditivity. Exterior entropy minus kinetic cost is controlled by (9), with $o(V_L)$ volume and particles. If necessary one may use the ideal exterior reference even when there are exclusion constraints across factors.

For mobile quantum particles one must not simply cut a wave function at the grid. Choose smooth real multipliers $f_C$ supported strictly inside the trimmed cells and equal to one outside a slightly larger fixed-width boundary strip **within** each cell, and $f_0$ supported in an exterior open set of volume $o(V_L)$, so that $\sum f_j^2=1$ and the sum of squared gradients is bounded in the strips and zero elsewhere. This follows by using a smooth angle cutoff, sine in the cell, cosine in the exterior, with disjoint cell supports (products of face cutoffs can be used for the angle). Take the exterior set relative to the sample with clearance at its artificial edges.

The one-particle isometry $\psi\mapsto(f_j\psi)_j$ into a direct sum gives an isometry on the $N$-particle space by tensor power and restriction to the prescribed symmetry. The entropy is unchanged. In the tensor-factor representation the marginals are supported on the appropriate local hard-core spaces: in every assignment of particles to factors, the localized wave function vanishes on forbidden configurations within each factor and satisfies its Dirichlet constraints. This follows first on the form core of compactly supported smooth functions in the allowed open set and then by form closure, with the other variables integrated out. The sum of the kinetic expectations is the original one plus the positional kinetic coefficient times
$\langle\sum_i\sum_j|\nabla f_j(x_i)|^2\rangle=o(V_L)$
by expansion and packing. Internal kinetic energy is unchanged. Entropy subadditivity and (9) therefore give
$$
             \langle K\rangle-TS\ge
          \sum_C(\langle K_C\rangle-TS_C)-o(V_L) .                  \tag{13}
$$
Exterior occupations are bounded by packing in their support. Local number sectors are diagonal for fixed total number.

The smeared moment and density are multiplication in positions with internal operators. Sums of these observables over all factors intertwine exactly with the isometry, including their products, since the color multipliers commute with positions and moments. Identifying the original field with this total field in the enlarged state preserves (8) on the chosen grid. The extended state still has physical hard-core separation between colors. Removing exterior particles changes the smeared field by $o(V_L)$ in **squared** spatial Hilbert norm by packing and the exterior count. In fact the cell fields differ from $1_C M$ by this order in summed squared norm, since they agree away from fixed-width strips under the isometry. Thus (8) applies with $M_C$ the retained fields and
$$
                 A_C=|C|^{-1}\sum_{i\in C}\mu_i .
$$
The change in the projected quadratic energy is $o(V_L)$ by contraction and Cauchy–Schwarz. Lemma 3 gives the sum of residual energies with $A_C$ inside the norm, plus the projected energy of the piecewise constant $A_C$. This latter energy bounds from below that of the numerical means $\langle A_C\rangle$ by Jensen. None of these steps requires independence.

### 4.2. From quantum block averages to numerical labels

We need the residual part and (8) for nearly definite block moments, at negligible cost. In each marginal separate its number sectors, retaining their probabilities. Their Shannon entropy is at most $\log(1+C_2 |C|)$. In a sector of fixed number write $A=A_C$, $M=M_C$ and $v=|C|$. For classical cells, separate the values of $A$ into bins of diameter tending slowly to zero, with log number of bins $o(v)$. In the quantum case the following construction works also for noncommuting components.

For a fixed resolution $h>0$, cover the fixed common spectral interval of each $A_i$ by a finite real smooth partition of squares $\sum_k\phi_k^2=1$ there, with compact supports of diameter $\le h$ and representative points $a_k$. Use all labels $\alpha=(k_1,k_2,k_3)$ with
$$
             L_\alpha=\phi_{k_3}(A_3)\phi_{k_2}(A_2)\phi_{k_1}(A_1).
$$
They satisfy $\sum L_\alpha^*L_\alpha=I$. Split a density matrix $\Gamma$ into $L_\alpha\Gamma L_\alpha^*$, using their traces as probabilities and normalizing nonzero pieces. The entropy before splitting is at most the probability-weighted entropy after splitting plus log label count: use the isometry into the direct sum of label spaces and then dephase the labels (a finite unitary average). The same bound is the classical entropy chain rule.

For finite spins,
$$
 \|[A_i,A_j]\|\le C/v,\qquad
             \|[A_i,M_j(y)]\|\le C/v.                              \tag{14}
$$
The first bound uses $n=O(v)$, the second packing and the bounded smearing. Both commutators vanish for rotors. For fixed $h$ these bounds propagate with a constant $C_h$ to commutation past $\phi_k$ by the Fourier integral and the commutator formula for an exponential. Hence
$$
    \sum_\alpha\|(A_i-a_{k_i})L_\alpha\psi\|^2
                \le (2h^2+C_h/v^2)\|\psi\|^2 .                     \tag{15}
$$
Indeed commute $A_i$ past the later factors, sum their squared action by completeness, use spectral support on the $i$-th factor, then sum the earlier ones. In each normalized piece replace the representative vector by the actual mean $m_\alpha$ of $A$; this decreases the averaged variance. The probability-weighted means differ from the unsplit mean by at most $C_h/v$ by (14).

Positional kinetic energy commutes with these operations and finite spins have no internal kinetic term. For rotors the factors are real multiplication operators. The excess kinetic energy after summing outcomes is bounded by $C_h n/v^2$ by the same partition-of-squares calculation as above, since each single orientation derivative costs $O_h(1/v)$. The localization preserves statistics, supports and form domains.

For either spatial contraction $B'=P$ or $G_t$, the weighted post-split squared norm of
$B'(M-1_C m_\alpha)$ differs from the original one of $B'(M-1_C A)$ by at most
$$
                            C v h+C_h .                            \tag{16}
$$
Indeed compare on a purification the vectors $B'(M-1_C m_\alpha)L_\alpha\psi$ and $L_\alpha B'(M-1_C A)\psi$ in direct sum. Before applying $B'$ the difference consists of commuting the observables past the label and replacing $A$ on the labeled state by its mean. The summed squared cost is bounded by $C v h^2+C_h/v$ from (14)–(15) and the support volume. Each full vector family has norm at most $C\sqrt v$; completeness gives the unsplit square for the second family. This proves (16), also classically with ordinary conditioning. Choose $h\downarrow0$ sufficiently slowly with $l$ to make all the indicated per-volume errors, including label entropy, tend to zero.

### 4.3. Passing to the bulk lower bound

Each cell now gives a probability mixture of data (10). Write $\bar r_C,\bar m_C,\bar e_C$ for their averages, so $\bar m_C-\langle A_C\rangle=o(1)$ uniformly. The expected summed smoothing error in (11) is $o(V_L)$ by (8), (16). With a common tolerance $\delta_L\downarrow0$ sufficiently slow, all but a mixture weight of $o(V_L)$ **weighted by cell volume** obey (11) and its size and scale conditions. Also
$$
 \begin{split}
 \langle K+U\rangle-TS\ \ge\
 &\sum_C |C|\bar e_C
 +2\pi\left\|P\sum_C 1_C\bar m_C\right\|^2\\
 &-\sum_C |C| E(y_C/L)\cdot\bar m_C -o(V_L),                        \end{split} \tag{17}
$$
where $y_C$ is a center. This uses (5), (7), (13)–(16), uniform continuity and boundedness of the moments. The counts and first moments before and after localization give the same macroscopic limits: test the position sums against continuous functions and use $l/L\to0$ and the negligible exterior. For states the sums here mean their expectations.

Rescale the piecewise constant averages to $D$, zero on the negligible uncovered part, taking a weak $L^2$ subsequential limit $(r,m)$, possible by uniform boundedness. The total-number constraint holds. The projection term after division by $L^3$ is weakly lower semicontinuous, since $P$ commutes with dilations. For any fixed $\delta$, take any affine lower bound $p(r,m)$ on the cost coordinate of $K_\delta$. The retained data satisfy $e_C\ge p(r_C,m_C)$ and the omitted part can lose at most a bounded amount per volume for this inequality. It follows that
$$
       \liminf L^{-3}\sum_C |C|\bar e_C\ \ge\ \int_D g(r,m).         \tag{18}
$$
Indeed one may use any finite list of affine bounds, each valid for some fixed $\delta$, choosing among them on a fixed measurable partition in rescaled coordinates (integrate the inequalities on each part). Weak convergence passes each affine integral to the limit. The supremum of a countable list of such bounds, including a common constant, is $g$: use the epigraph separation theorem on each closed convex upward set $K_{1/j}$ for large integers $j$, with a countable subcover of its open complement. Vertical separating planes can be tilted by using the common lower bound on cost. Take finite maxima and monotone convergence. This proves (18) and the lower bound of (2). It also shows that the lower bound holds with the specified weak limit of the **mean profiles**. Compactness and the same convex lower semicontinuity argument give a minimum on the right of (2), finite by §3.

## 5. Recovery, including the exact particle number

Mixtures in (12) need not be implemented by independent random choices of the *type* of each cell, which could have an unwanted projected energy. Instead use the following spatial mixing fact in the spirit of [J, Lemma 5.1]. Only an $L^2$ conclusion is needed here.

**Lemma 5.** In a bounded open set $Q$ with null boundary, finitely many labels $(r_j,m_j,e_j)$ with weights $\lambda_j$ summing to one can be assigned to subregions $Q_j$ with null boundaries, converging weakly to the constant mixture and with
$$
          \left\|P\left(\sum_j1_{Q_j} m_j-1_Q\sum_j\lambda_j m_j\right)
          \right\|_2\longrightarrow0 .                              \tag{19}
$$
In particular the individual volume fractions tend to their weights. Labels can be kept separate even when their moments coincide.

**Proof.** For two labels split into increasingly fine periodic stripes with unit normal $n$ perpendicular to the moment jump $b$. The difference is $1_Q b\,p(k n\cdot x)$ for a bounded periodic step function $p$ of mean zero. Weak convergence follows by periodic averaging. Approximate $p$ in one-period $L^2$ by finite Fourier sums of mean zero; the resulting squared errors over $Q$ converge to $|Q|$ times the one-period squared errors by the same averaging (use integration along lines or approximate $Q$ by boxes). For each nonzero harmonic, shifting the Fourier variable puts the multiplier at $\xi+c k n$, $c\ne0$, acting on $b\widehat{1_Q}(\xi)$. The result tends to zero in $L^2$ by $n\cdot b=0$ and domination. For more labels split one against the barycenter of the rest, then split the latter region on a finer scale. The triangle inequality and finitely many successive limits give (19). All interfaces added at each finite stage are finite unions of planar pieces, and null sets are irrelevant. $\square$

Fix a profile of finite cost in (2). Average it on a fine finite grid intersected with $D$, using open pieces and ignoring null sets. The averaged profiles converge in $L^2$ by density of continuous functions, preserve total number and do not increase integrated $g$ by Jensen. Projection and field costs converge. For each fixed finite grid and small $\delta$, approximate each averaged pair and its cost from (12) by a finite convex combination of retained cell data, matching both densities within any chosen tolerance and not exceeding the target cost by more than that tolerance. Use Lemma 5 in every piece. By taking the stripes sufficiently fine at fixed labels, we obtain a finite partition into regions assigned individual cell types with:

1. total number density as close to $\rho$ as desired and total local cost at most the prescribed one up to arbitrarily small errors;
2. projected moment field close in $L^2$ to that of the original profile, and weak density and moment profiles close on any prescribed finite collection of continuous tests.

All tolerances here can be made arbitrarily small **before** letting $L$ grow. There is no bound needed on the number of labels. In particular individual positive costs may be large; errors in their volume fractions are chosen after fixing the finite list.

For the lattice, tile each dilated label region from inside with translates of its block on the lattice. Uncovered sites are $o(V_L)$ for the fixed construction and can be put in product states with bounded one-site costs. For mobile particles of positive density, reserve first a fraction $\theta>0$ of **each** label region, leaving both parts with null boundaries, for instance by a plane cut. Tile the unreserved part with disjoint copies of the indicated cube in its own orientation. Again only negligible volume is lost in the tiling. Choose the previous mass errors $o(\theta)$ as $\theta\downarrow0$. For fixed sufficiently small $\theta$ and then large $L$, the integer deficit of particles is nonnegative and at most $(\rho+\epsilon)$ times the reserve volume, by $N/V_L\to\rho$ and §3. Fill that exact deficit using the insertion construction with a margin. Restrict to balls well inside each reserved piece so there are no cross-boundary exclusions. The change to integrated local costs on removing the fraction $\theta$ is bounded above by $C\theta$ per volume by the common lower cost bound. At zero density use just the insertion construction with $o(V_L)$ particles and bounded cost per particle; the lower bound gave $g(0,0)=0$.

Use the product of the chosen cell states with the specified numbers. This is an admissible trial state: positional margins guarantee hard cores, Dirichlet states extend by zero, and disjoint one-particle subspaces give exactly additive entropy and kinetic energy, without a combinatorial loss for bosons or fermions. Classically the disjoint fixed-count products likewise use the correct $1/N!$ convention. The additional insertions and leftover sites can be ignored in the projection estimate at cost at most $C(\sqrt\theta+o(1))$ per volume by (5), contraction and Cauchy–Schwarz, interpreting $\theta=0$ for the lattice.

Apply (7) with the numerical cell means $m_C$ and the individual smoothing radii in (11). The error is at most $C\sqrt{\delta}$ per volume. The residual energies are exactly the ones included in (10); the other projected energy is that of the tiled mean field. After rescaling, the uncovered regions and reserve alter this term by at most $C(\sqrt\theta+o(1))$ per volume by boundedness, and (19) controls its difference from the target. Uniform continuity controls the field coupling within each finite block. Taking the upper limit first in $L$, and then letting all construction errors, $\theta$ and $\delta$ go to zero, proves the upper bound of (2). Diagonal recovery also gives convergence of the mean profiles. This proves the limit without a low-density or high-temperature restriction.

## 6. Profiles, response and concentration

**Classical profile principle.** In the topology of weak convergence of finite measures on $\bar D$, set
$$
    Z_L^{\rm emp}=L^{-3}\sum_i(1,\mu_i)\delta_{x_i/L}.
$$
The laws obey a full large-deviation principle with speed $V_L$ and good rate
$$
 I(r,m)=\beta\left(\frac{\int_D (g(r,m)-E\cdot m)+2\pi\|P(1_Dm)\|_2^2}
                              {|D|}-f_{D,\rho}(E)\right),            \tag{20}
$$
on absolutely continuous profiles satisfying the mass constraint and $+\infty$ otherwise. On the lattice the first density is the site density almost everywhere.

Indeed all empirical measures range in a common compact metrizable set by bounded total variations, and every limit has bounded densities by packing (bound counts in fixed macroscopic cubes and then refine; the boundary carries no mass by the boundary layer bound). Lower semicontinuity follows as for (18), with compact sublevels. For a closed set condition the Gibbs law on a largest-probability intersection of that set with a ball from a finite cover of small radius, using a weak metric given by a summably weighted sum of absolute differences on countably many dense tests in the continuous unit ball. Shrink the radius sufficiently slowly so the log cover size is $o(V_L)$. On a subsequence realizing the finite exponential upper limit, the mean profiles of these conditioned states have a limit in the closed set since the balls have vanishing diameter also after averaging. Their excess free energy is $-T$ times the log conditioning probability; apply (17)–(18) to obtain the closed-set upper bound. Zero probabilities or superexponential decay need no argument.

For an open neighborhood of a finite-cost profile use the recovery construction. At any fixed sufficiently accurate stage, independent blocks with bounded sizes make the variance of each required continuous empirical test $O(1/V_L)$. Thus the trial probability $q$ of the neighborhood tends to one. Its Gibbs probability $p$ satisfies $q\log(1/p)\le \mathcal D+\log 2$ by the binary relative entropy inequality, where $\mathcal D$ is the trial relative entropy against Gibbs, equal to $\beta$ times excess free energy. Let the construction errors vanish to obtain the matching lower bound.

**Response.** For two minimizers of (2) their midpoint is admissible; the squared norm forces equality of their projections. For any compactly supported smooth function $\varphi_i$ equal to the $i$-th coordinate on a neighborhood of $\bar D$,
$$
               \int_D m_i=\langle P(1_Dm),\nabla\varphi_i\rangle .
$$
In particular the average moment is unique. It is the limit of the expected total moment per volume since (17)–(18) force every limit of the expected profiles of Gibbs states to minimize (2). This argument applies to any sequence with excess free energy $o(V_L)$.

For constant fields $E,F$ write $m_E,m_F$ for minimizing profiles and $u_E,u_F$ for their averages. Convexity along the segment from a minimizer toward any competitor gives a gap at least $2\pi\|P(1_D(m_E-m_F))\|^2/|D|$ when comparing to the other profile (divide the strict convexity gain by the segment parameter and send it to zero). Add the two inequalities:
$$
 (E-F)\cdot(u_E-u_F)\ge\frac{4\pi}{|D|}
                              \|P(1_D(m_E-m_F))\|^2 .
$$
The test functions above bound $|u_E-u_F|$ by a fixed multiple of the projected norm. This proves Lipschitz response; evaluating the minimum at the other's minimizer now gives $\nabla f_{D,\rho}(E)=-u_E$. Convergence of the free energies is uniform on compact sets of constant fields by the bounded moments. Zero field in (2) gives $g(\rho,0)$ by evenness and Jensen.

**Quantum concentration.** To prove mean-square convergence of a component, use one smooth partition of squares as in §4.2, now on $V_L^{-1}\sum_i \mu_{i,j}$ in the entire sample, with resolution $h$ fixed. The weighted post-measurement free energy is at most $F_L+o(V_L)$. In fact the entropy cost is at most log label count; the kinetic cost estimate is unchanged. For the projection energy commute the labels past $M(y)$ as in (14)–(16) without any subtraction: the commutators are $O_h(1/V_L)$ pointwise on a region of volume $O(V_L)$, so the energy error is subextensive. The field term has the same property by summing the bounded single-particle commutators with the intensive component. Thus on any subsequence with convergent label probabilities every label of positive limiting weight has excess $o(V_L)$ and hence its mean component converges to the unique average. Its spectral support has diameter at most $h$. The measured component's original second moment about the limiting value is exactly the weighted sum of these moments, since its spectral multipliers commute with it. The limsup is at most $h^2$; now let $h\downarrow0$. The same conclusion holds classically by (20) and boundedness. This argument makes no claim of a joint classical distribution for noncommuting components.

## 7. Ellipsoids, needles and internal fields

Take axes along the principal directions with semiaxes $a_1,a_2,a_3$ and center at zero. Write $b=a_1a_2a_3$, $W(t)=\sqrt{\prod_i(a_i^2+t)}$. The classical ellipsoid formula [O] in our convention is
$$
         P(1_D m)=N_D m\quad\text{in }D\quad (m\text{ constant}),\qquad
         (N_D)_{ii}=\frac b2\int_0^\infty\frac{dt}{(a_i^2+t)W(t)},    \tag{21}
$$
with zero off-diagonal entries. Indeed the Newton potential of $1_D$ with kernel $1/(4\pi|x|)$ equals
$$
 \frac b4\int_{\lambda(x)}^\infty
           \left(1-\sum_i\frac{x_i^2}{a_i^2+t}\right)\frac{dt}{W(t)}
$$
where $\lambda=0$ inside and otherwise the integrand vanishes at the lower endpoint. To verify, the potential and gradient match continuously at the boundary. Inside, its negative Hessian is (21), of trace 1 by integrating $-(1/W)'$. Outside, differentiation of the lower endpoint in the Laplacian cancels the integral contribution since
$\sum_i x_i\partial_i\lambda/(a_i^2+\lambda)=2$
by implicit differentiation. It decays at infinity, hence solves the defining Poisson problem uniquely. The negative Hessian gives the projection formula.

For any profile of average $u$, (21) gives orthogonality of $P(1_Du)$ to $P(1_D(m-u))$. Jensen for $g$ thus yields (3), with equality achieved by constant profiles. Positive definiteness implies uniqueness of the optimizing mean. In the classical case (20) correspondingly contracts, at a fixed average $u$, to $\beta$ times the excess of the expression in (3) at $u$ over its minimum. The minimization is **after** accounting for the free boundary, not an assumption of uniform microscopic polarization.

For the simultaneous continuum needle limit with $N$ divided by actual volume tending to $\rho$, the lower bound of §§2–4 works with the smaller semiaxis as scale parameter. Indeed the volume of a boundary layer of relative thickness $o(1)$ in this unit is negligible by comparison with homothetic spheroids. Use (17), drop the projected square, and apply a single affine cost bound throughout followed by the supremum as in (18). This yields $g(\rho,u)-H\cdot u$ as lower bound at any subsequential mean $u$. For the upper bound choose a minimizer of $g(\rho,m)-H\cdot m$ parallel to $H$ by isotropy, or zero at zero field. The projection of its constant profile has squared norm per volume tending to zero. Write the prolate spheroid as $D_{a,b}=\operatorname{diag}(a,a,b)B$ for the unit ball $B$, with $b/a\to\infty$, and $m=m_3 e_3$. The unitary Fourier transform and a change of variables give
$
\frac{\|P(1_{D_{a,b}}m)\|^2}{|D_{a,b}|}
=\frac{|m_3|^2}{|B|}\int_{\mathbb R^3}|\widehat{1_B}(\xi)|^2
\frac{(\xi_3/b)^2}{|\xi_\perp/a|^2+(\xi_3/b)^2}\,d\xi.
$
The multiplier is bounded by one and tends to zero almost everywhere; Plancherel and dominated convergence prove the assertion.

For such changing samples first use §5 on a unit cube with constant target $(\rho,m)$, leaving exact particle-count adjustment for later. For repetition, do not merely add estimates for the projected norms in (19) on individual cubes, since their projections can overlap. Use (19) with the additional requirement that the deviation on a unit cube be within $\epsilon$ in $L^2$ of a compactly supported divergence-free field there. This follows immediately by the stripe construction of [J, §5.1], or as follows. In each binary split use the mean-zero stripe $b p(k n\cdot x)$ from Lemma 5. Choose $c$ with $n\times c=b$, a bounded periodic primitive $F$ of $p$, and a smooth cutoff $\chi$ compactly supported in the split region, one off a set of arbitrarily small measure therein. Then
$$
       \nabla\times\big[c\,\chi(x)F(k n\cdot x)/k\big]
$$
equals the stripe wherever $\chi=1$ in its plateau and differs in $L^2$ by arbitrarily little by first choosing the cutoff and then large $k$. Sum the finitely many corrections. Dilate to a sufficiently large fixed physical repeat cube of side $R$. Tiling each label region with its assigned cells changes the step field by little in $L^2$ on the normalized cube (put zero in gaps). The repeat density can be made arbitrarily close to $\rho$ and local cost per volume at most $g(\rho,m)$ plus arbitrarily little. The resulting approximating curls rescale and translate to disjoint supports, so the squared errors now add and the curls project to zero exactly.

Tile from inside by the repeat cubes, setting aside a small fraction $\theta$ of whole cubes for exact number adjustment. The discrepancy in repeat density is chosen $o(\theta)$; leftover volume for fixed $R$ is negligible. Apply §3 in the reserved cubes, choosing $R$ also large enough to accommodate density strictly above $\rho$. The norm of the omitted constant profile divided by square root of volume is $O(\sqrt\theta)+o(1)$. Thus the projected mean term costs arbitrarily little per volume; (7) still controls all retained cells at once. Taking the sample limit before sending the errors to zero proves the asserted needle formula, with the zero-density case as before.

In (3), the minimizing vector minimizes $g(\rho,m)-H\cdot m$ at $H=E-4\pi N_Dm_D$ by the convex first-order condition. Substitution gives (4). More generally in (2) let
$$
              H=E-4\pi P(1_Dm)|_D .
$$
At a minimizer the profile minimizes the functional with the quadratic term linearized, i.e. $\int_D (g(r',m')-H\cdot m')$ under the mass constraint. This follows by testing segments and letting their length tend to zero. In particular $m(x)$ minimizes $g(r(x),v)-H(x)\cdot v$ pointwise almost everywhere. For clarity, at interior average density the value per volume of this linearized minimization is convex and finite in the average density on $(0,\rho_{\rm pack})$ by §3 and $H\in L^2$. Subtract a supporting slope times the mass. The profile now minimizes the integral without a constraint, hence pointwise by comparison on measurable subsets with a countable dense subset of the finite-dimensional epigraph of $g$. Fixed lattice density needs no multiplier; zero continuum density is trivial. Thus in the continuum the internal-field version uses the local density and gives
$$
       |D| f_{D,\rho}(E)=\int_D f_{\rm int}(r(x),H(x))\,dx
                            -2\pi\|P(1_D m)\|^2 .                    \tag{22}
$$
At any endpoint local density this notation uses the convex formula, not a separate assertion about microscopic limits at close packing. The sign in this applied-field Legendre convention comes from $-\int E\cdot m=-\int H\cdot m-4\pi\|P(1_Dm)\|^2$; this is consistent with the convex dual of the earlier lattice ellipsoid law [J, (1.4)], not a new sign rule for that lattice case.

## 8. Genuine shape dependence

For the continuum fluid with classical orientations or quantum rotors, consider first a ball at zero field and positive density. Its finite-volume Gibbs state is jointly rotation invariant and invariant under reversing all moments. For a unit vector $e$ transform every orientation by the time-$u$ flow on $S^2$ of
$$
                      X(n)=e-(e\cdot n)n .
$$
Use pushforward classically and the unitary change of variables with square-root Jacobian for quantum rotors. This preserves statistics and the positional form domain. The transformed mean total moment along $e$ is
$dN(2u/3+O(u^2))$
by rotation invariance, since the average of $(e\cdot n)^2$ is $1/3$. The zero-field free energy cost is $O(V_L u^2)$ uniformly for small $u$. Here are details. Reversal interchanges $u$ and $-u$, so it suffices to bound the symmetric second differences. Classical entropy changes by the expected sum of log Jacobians, with bounded second derivatives per particle. Quantum entropy is unchanged. Positional kinetic energy is unchanged, and the rotor kinetic second difference is bounded by $C u^2(\langle K\rangle+N)$: in the pulled-back Dirichlet integral the first derivatives and the function are combined with smooth coefficients of bounded second $u$-derivatives on the compact sphere; apply the quadratic bound one variable at a time. Use (9) and the trial upper bound at zero field. Finally $M$ after the transformation and its first two $u$-derivatives have spatial norms bounded by $C\sqrt N$ by disjoint smearing. Contraction in (5) gives the same second-difference bound for the interaction.

At $E=|E|e\ne0$ a sufficiently small fixed $u>0$ therefore gives $f_{\mathrm{ball},\rho}(E)<g(\rho,0)$. This implies strict inequality for any fixed shape: take the constant profile with moment $m$ minimizing (3) for the ball at $E/3$. Its excess at $E$ is at most
$$
 g(\rho,m)-g(\rho,0)-E\cdot m+2\pi|m|^2
   \le 3\big(f_{\mathrm{ball},\rho}(E/3)-g(\rho,0)\big)<0
$$
by contraction, $N_{\rm ball}=I/3$ and even convexity. Hence $E\cdot u_E>0$. In a spheroid with axial field the unique minimizing vector is axial by symmetry. Increasing the axial demagnetizing factor strictly increases the minimum by evaluating the smaller-factor functional at the larger-factor minimizer. For finite quantum spins the nonzero finite-cost trial moments of §3 give the same strict polarization conclusion for sufficiently large fields. Thus even the ellipsoid discrepancy between plus and minus in (4) is not a surface correction.

## Sources

* [L] J. L. Lebowitz, [Statistical mechanics of Coulomb systems: From electrons and nuclei to atoms and molecules](https://arxiv.org/pdf/2202.01760#page=6), §2, pp. 6–8 of the preprint.
* [G] R. B. Griffiths, [Free Energy of Interacting Magnetic Dipoles](https://doi.org/10.1103/PhysRev.176.655), Phys. Rev. **176** (1968).
* [BGW] S. Banerjee, R. B. Griffiths, M. Widom, [Thermodynamic Limit for Dipolar Media](https://euler.phys.cmu.edu/widom/pubs/PDF/jsp93_1998_p109.pdf#page=5), J. Stat. Phys. **93** (1998), pp. 112–113, §§II.A, IV.A, IV.D; [preprint](https://arxiv.org/pdf/cond-mat/0012280).
* [SP] E. R. Smith, J. W. Perram, [Thermodynamic limit for a system with dipole-dipole interactions](https://doi.org/10.1017/S0334270000000990) (1975), §2, p. 118.
* [AB] A. Alastuey, V. Ballenegger, [Dielectric constant and sample shape](https://doi.org/10.1016/S0378-4371(99)00528-2), Physica A **279** (2000).
* [M] T. Mori, [Shape-dependent thermodynamic limit](https://arxiv.org/pdf/1410.1279v2).
* [J] Y. Jiang, Z. Qiu, J. Liu, H. Hao, X.-Y. Zhang, [The thermodynamic limit of classical lattice dipoles in an applied field](https://arxiv.org/pdf/2612.10503v1), Theorem 1.1 and Lemma 5.1.
* [O] J. A. Osborn, [Demagnetizing Factors of the General Ellipsoid](https://doi.org/10.1103/PhysRev.67.351), Phys. Rev. **67** (1945).
