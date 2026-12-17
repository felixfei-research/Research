# The Bárány–Füredi Lattice-Diameter Area Conjecture

Felix Dongting Fei · December 17, 2026

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

This is a computer-assisted proof. The JavaScript companion checks the small cases with Node.js. The Python companion handles the remaining certificates using only the Python 3.10+ standard library.

**Claim.** For every integer n≥6, a convex lattice polygon P containing at most n lattice points on any one line has area at most n²−5. With k=n−1 the construction Q3 of [Bárány and Füredi, Discrete Math. 241 (2001), pp. 42–43, Theorem 1](https://www.renyi.hu/~barany/cikkek/84.pdf#page=3) attains this; this is their conjecture immediately after Theorem 1. The count includes endpoints and points inside P. The case n=6 is included, regardless of two collinear boundary points in that construction not being vertices.

## 1. Reduction and three convex gaps

Suppose the area is strictly larger. Distinct lattice points in P represent different classes modulo n, by convexity. In fact the closed translates P+nZ² are disjoint: in a fixed primitive lattice direction some longest chord has a lattice vertex endpoint (project perpendicular to that direction; the length is piecewise affine with breakpoints at projected vertices). A chord of at least n primitive steps then gives n+1 collinear lattice points. In particular all horizontal widths at fixed height are <n in any unimodular coordinates. Triangles cannot be counterexamples: P−P has area 6 area(P) for a triangle (check a reference triangle by affinity) and <4n² by Minkowski's first theorem, or pack (P−P)/2 by nZ². The weak area bound suffices.

Let b count all boundary lattice points and let d=n²−#(P∩Z²). By Pick,
  2(n²−area(P)) = b+2d+2 ≤ 9.
Thus d=0 or 1 since b≥4. Choose the vertical coordinate to realize the minimum lattice width w. Then w≥n by the area bound area(P)<nw, and
  w=n+a, 0≤a≤floor((n−1)/3)
by [Bárány–Füredi, Theorem 3](https://www.renyi.hu/~barany/cikkek/84.pdf#page=4), since their diameter is at most n−1. Translate so 0≤y≤w. Write [L(y),R(y)] for horizontal sections; L is convex, R concave, both linear between integer levels.

If a=0, the top and bottom rows together have at least n−d lattice points. Thus there is at most one other boundary lattice point. The positive gap n+L−R has endpoints each ≥2, since both extreme rows together have at most n points and each is nonempty. Its integral, with at most one interior kink, is at least n, impossible. Hence a≥1. Put m=n−a.

For 0≤y≤a the two rows y and n+y are disjoint on the horizontal circle of length n. Their relative order is constant by continuity and strict separation. An integral shear x↦x+cy adjusts the lift by cn so that
  R(y)<L(n+y)≤R(n+y)<L(y)+n.                                    (1)
Let the extreme rows be [0,r] and [t−s,t] after translation, with r,s≥0 integers. Interpolation from the extreme endpoints and (1) at 0 give r+s<t<w. Half-turn and translation (x,y)↦(t−x,w−y) exchange r,s preserving (1) and t. Reflection/shear (x,y)↦(y−x+r,y) preserves (1), replacing t by w−t+r+s. We can and do assume
  r≥s,  H:=t−a−r−s ≤ K:=n−t,  H+K=m−r−s.

Define the convex positive gaps
  U(y)=L(n+y)−R(y), V(y)=L(y)+n−R(n+y)  (0≤y≤a),
  W(y)=L(y)+n−R(y)                       (a≤y≤n).
The sum of their integrals is n²−area(P), hence at most 9/2. Use the ordered four cuts indexed i=0,1,2,3:
  α=L(a)+K, β=t−s−R(a), η=n−R(n), γ=L(n)−r.
These are exactly V(a), U(a), V(0), U(0). The W endpoints are s+α+β and r+η+γ. For each residue of y, the integer gaps on the circle count missing residues; at a and 0, each displayed cut has an integral endpoint on the opposite extreme row. Thus 0<g_i≤D_i=1+d_i for the four cuts g=(α,β,η,γ), where d_i is the number of missing integers in that open gap and Σd_i≤d. A cut contains a boundary lattice point on its corresponding side of P exactly when g_i is integral. The four sides here mean L at a, R at a, R at n, L at n; their outer segments go toward the nearer extreme row. At a nonintegral cut g_i<D_i strictly.

The extreme rows already cost r+s+2 boundary points. If no more are available, area=(r+s)w/2≤5w/2<n²−5. If at most one more is available, the section lengths are piecewise affine with at most one interior kink, so area≤w(n+r)/2. For n≥23 this is insufficient. Consequently assume r+s≤4−2d in the small case, and ≤3−2d for n≥23.

## 2. Small case: 6≤n≤22

The .js source is a finite necessary-condition test. All integer rows are nonempty apart from a case handled below. Indeed, the rows at a,n have widths at least n−s−2−d and n−r−2−d, respectively (use the two cut gaps), and these two rows have respectively ≥n−s−1−d and ≥n−r−1−d lattice points. In the middle, nonempty integer rows follow directly from d≤1 and no other lift of their y residue. For outer intermediate integer rows, use concavity of R−L from the extremes to a,n. It suffices that n−r−2−d≥a; this holds for n≥8 and also for n=7 except r=4,a=2. For a=1 no such intermediate rows occur.

Exceptional n=7,r=4,a=2 gives d=s=0, w=9, t=5 or 6. At most one non-extreme boundary point (x,y) is available. If y≤6, twice the area is <7·9+4y≤87, insufficient. If y=7 or 8, (1) gives 0<x<7+2t/9, using R(y−7)≥0 and L(y−7)≤2t/9 by interpolation. Hence 1≤x≤8. Twice the triangular area on the extreme rows is 36; the extra doubled area is at most max(0,ty−9x,9(x−4)−(t−4)y)≤39. Again impossible.

Here is the exhaustive word argument. In any band we have a concave right graph and a strictly larger convex left graph, so an affine separator exists strictly between (separate their compact graph hulls, or the truncated hypograph and epigraph). Denote by f the floor of the right graph at integer rows and by g the ceiling of the left. The separator floor ranges from f to g−1. At interior rows g=f+1 except at the possible single missing class, where g=f+2. At band endpoints use the actual prescribed f,g (including extreme-row spans at W endpoints). In code bands(l,L0,H0,La,Ha,hole) takes the endpoint ranges [f,g−1] and the possible interior hole. It enumerates all separator floor words, resets the endpoints to f,g, and at an interior hole allows f to be the separator floor or one less.

After subtracting the first separator floor, a word on [0,l] with final value t' has only floor(jt'/l) and that value plus one as possibilities at j. For any two sampled rows i<j of values v_i,v_j, the slope must lie strictly between (v_j−v_i−1)/(j−i) and (v_j−v_i+1)/(j−i). The recursive function words retains every such word by cross multiplication. The three bands use right/left pairs (R(y),L(n+y)), (R(n+y)−n,L(y)), (R(y),L(y)+n), respectively. The possible single missing class is indexed in order U at 0..a, V at 0..a, W at a+1..n−1. Thus code e=1..w+1 accounts for all; e=0 is the full case. Deduplication by f is valid given the fixed gaps. Assembly in the code restores actual integer row extremes.

On every interval the upper hull of the integer right endpoints cannot rise a full unit above any such endpoint. Likewise negate the left data. Function valid tests these necessary chord conditions with an upper monotone stack; an early rejection already exhibits such a chord. On the full interval the hulls are exact since all vertices are lattice points. Each chain has 1+sum gcd(|Δx|,|Δy|) lattice points, so b equals the sum of the two chain counts plus r+s−2. This finishes the finite comparison. No assumption that arbitrary generated words themselves form admissible polygons is needed. In this range all arithmetic quantities are small exact integers in JS (the only rounded quotient, for the two candidates, has denominator ≤22 and is either integral or stays ≥1/22 from any distinct integer). Executed for all 17 n: no survivors; at n=22 the counters total=3294665, remain=4953033, fail=0. The first two count intermediate tests, not distinct polygons.

## 3. Large case: universal cut estimates

Let n≥23. We first show
  H≥max(0,a−r−s−d).
Write h=t−a. Concavity gives t−s>R(a)≥r+(n−η−r)a/n, hence H>−(r+η)a/n. Since r+s≤3−2d, this implies H≥0 except possibly r=3,s=d=0, H=−1, a>n/4. Also K≥0 follows from H≤K and m−r−s>0. In the ordinary case h≥r≥s, and in the exceptional case h=2≥s. In either case, the integer extrema of x−y satisfy
  max(x−y) ≤ max(h,r)+d_0+d_3,    min(x−y) ≥ −n−d_1−d_2.          (2)
To check the upper bound on the three consecutive bands [0,a], [a,n], [n,w], bound R(y) strictly by L(n+y), L(y)+n, L(y−n)+n respectively, then take the maximum of the corresponding endpoint values after subtracting y by convexity. These three pairs are (r+γ,h−s), (h+α,r+γ), (0,h−n+α). For the lower bound on the same bands bound L strictly from below by R(n+y)−n, R(y)−n, R(y−n); after subtracting y the endpoint pairs are (−η,h−n), (h−s−β−n,−n−η), (r−n,h−s−β−n). Use integrality of the extremal values and g_i≤D_i. The exceptional case contradicts minimum width n+a by (2) since a>n/4>3. Now (2) gives h≥a−d, as required.

For each cut i count p_i lattice points on its open outer segment, truncating the count at 2. Put C_i=1 if the cut itself is integral, else 0. At most
  c=5−r−s−2d−Σ(p_i+C_i)
boundary lattice points remain in the open central strip. Set a flag for each i if a boundary lattice point occurs on that same chain strictly within the corresponding open half of the central strip (distance <m/2 from its cut). At most c flags are set.

Here is a lower bound for g_i. Parameters k and t0 for i=0,1,2,3 are respectively (K,s), (H,s), (K,r), (H,r). Let q=t0+d_{i xor 1} and z=k−D_{i xor 2}. For C_i=1 simply use 1. For C_i=0 and z<0 use 0. Otherwise let j be the distance in rows to the preceding lattice point toward the extreme row. Thus 1≤j≤a, and if p_i=0 then j=a. Put
  A_j=floor(zj/a)+1     (replace by k if p_i=0).
Let l≥1 be the distance toward the centre to the next lattice point on the same chain, continuing past the central interval if necessary. Then
  g_i ≥ (l A_j−j q)/(l+j).                                          (3)
Indeed, by the coordinate involutions it suffices to treat cut 0. At the preceding lattice point,
  L(a−j)>R(w−j)−n≥−K+(K−η)j/a,
so its offset from −K is ≥A_j by integrality, or exactly K at the bottom. At a+l≤n use L>R−n and interpolate R from a to n: R(a)≥t−s−D_1, R(n)=n−η≥t since K≥D_2. Thus the next lattice point has offset ≥−s−d_1. Beyond n, L>R(y−n)≥0 suffices. Linear interpolation gives (3). The chosen consecutive lattice points delimit a linear piece even when a chain has redundant collinear lattice points. Use l=1 in (3), or l=m/2 for an unset flag, by monotonicity, then minimize over allowed j and keep at least 0. These are the bounds coded as g,f. Reject C_i=0 if the computed lower bound is ≥D_i.

Two more elementary constraints are used. If at one end both p_i and both C_i vanish, both chains are straight from that extreme row to at least one row past the cut. At the a end their width there is
  ((a+1)(n−s−α−β)−r)/a < n,
so n<(a+1)(s+D_0+D_1)+r. Use the reversed version at n. Also, for a positive piecewise affine gap of integer length l, endpoint lower bounds x,y and at most u interior lattice breakpoints, twice the integral is at least
  cost(x,y,l,u) = l(x+y)                       if u=0,
                   x+y+(l−2)min(x,y)           if u=1,
                   x+y                         otherwise.
This follows by the endpoint triangles of horizontal lengths at least one, summing to l in the one-breakpoint case. Apply this to V,U,W with budgets p_0+p_2, p_1+p_3, c respectively. Truncating each p_i at two never strengthens its own band cost and only increases the central allowance. The sum must be ≤9. If both central flags at one end are unset, W is affine through the corresponding half interval, so its endpoint lower bound x satisfies xm<18 by strict positivity and twice total area ≤9.

## 4. Finite certificate for all large parameters

The first part of the .py source implements exactly the preceding inequalities. For each 1≤a<20 use n0=max(23,3a+1), m0=n0−a and let H0 run from max(0,a−r−s−d) through floor((m0−r−s)/2), K0=m0−r−s−H0. If the actual H exceeds the last H0, use the last one; otherwise use H itself. Then H≥H0, K≥K0. All lower bounds used in Section 3 are nondecreasing under increasing these parameters and m separately; the no-outer-points test uses n0. The symbol H in the checker output is a lower bound H0 at this stage.

For a≥20 use a single weaker tail test with a=20, m=41 for costs and half-interval checks. Indeed both k≥a−4, z≥a−5, q≤3 in the actual tail. With q=0 a nonintegral cut has bound ≥16/21 if p_i=0, or ≥1/2 otherwise, since A_j>3j/4 for the floor expression. With q>0 use 0. For an unset flag strengthen to ≥1 when p_i=0, since (3) at l=m/2≥a gives ≥(k−q)/2. For an unset flag with p_i>0 and q≤1 use ≥1/2: at j=1 use A_j≥1, and at j≥2 use A_j>3j/4 and j/(m/2)≤j/a. The test for absence of outer points is omitted in the tail.

Output: the tail is empty. The 11 distinct finite rows printed as (a,H0,r,c,((p_i,C_i))_i) all have s=d=0 and C_0=C_2=1; in each, H0 is strictly below the clipping threshold and is therefore H itself. The only possible triples (a,H,r) are
  (1,1,0),(2,2,0),(1,0,1),(1,1,1),(2,1,1),(2,2,1).
In all rows α=η=1. There are at least two actual open central points since both W endpoint lower bounds are at least 1 and m≥21. There are at most two except in (1,1,0), where three are possible. If r=1 there are no further outer or cut points beyond the two integral cuts. If r=0,a=1, either there are no further ones or a single β or γ cut is integral. If r=0,a=2 there is just one further point on an open outer segment, at its only intermediate row. These statements are direct projections of the printed rows; c is only an upper bound.

## 5. Eliminating the residual infinite families

The second part of the .py source uses a two-variable linear obstruction, not a bounded search in n. Write h=H+r, v=y−a, and shear the chains
  F(v)=R(a+v)−t−v        on [−a,m],
  G(v)=L(a+v)+n−t−v      on [0,m+a].
They satisfy
  F(−a)=−H, F(m)=−h−1, G(0)=1, G(m+a)=0,
  F(v)<G(v) on [0,m], F(v)<G(v+m+a) on [−a,0].
By concavity/convexity and these strict comparisons every lattice point on the two chains has integral ordinate between −h−1 and 1. All their lattice points other than endpoints and central ones are covered by the following ext variable:
  0: none; 1: F(0)=−1; 2: F(−1) integral;
  3: G(m)=r+1−h; 4: G(m+1) integral.
For a=2,r=0, ext=0 means the one extra outer point is on V instead. In any ext=0 case the lower bound on V used is safe: V has both endpoint gaps 1, so integral ≥1 even if an intervening kink exists. In the other cases used, V has no interior kink, so its integral equals a. The sum of the integrals of U and W is exactly ∫G−∫F by the foregoing comparisons and domains.

Let j,k be distances from 0,m to the first and last central chain points across both chains combined. The two endpoint triangles of W give j+k<9, since V,U are positive. Enumerate integers j,k≥1 with j+k≤8. With two central points their abscissas are j,m−k; with three they are j,j+x,m−k. In both cases set m=j+k+x+y for unknown x,y≥0 (new variables local to the test). Ties between the two chains are allowed. Enumerate assignments to F or G and all permitted integral ordinates.

Once these ordinates are fixed, each supporting-line orientation, each positive abscissa difference on one chain, and each strict cross-chain inequality at a chain vertex after clearing the positive opposite segment length are integer affine functions of x,y. Require strict inequalities by ≥1. The comparison segment is chosen by the nominal order x=y=10, which persists weakly on the full quadrant including ties; at a shared endpoint either adjacent formula gives the same height. The trapezoidal expression for 2(∫G−∫F) is likewise affine. Impose its upper bound 9−2·(lower bound on ∫V), and m+a≥23. Recover coefficients by evaluation at (0,0),(1,0),(0,1); these are interpolation samples only. The rows are of form c+ux+vy≥0. Pair each positive and negative coefficient to eliminate one variable, retaining the zero-coefficient rows. This is Fourier–Motzkin elimination over the reals, a necessary test for the integer parameters. After discarding inequalities impossible on the nonnegative quadrant, 277 systems reach elimination and none survives. This contradicts the putative strict violation for all remaining n.

## Scope and checks

The classical ingredients are Pick, the residue packing and chord argument, Minkowski, and the published width theorem. The proposed contribution is the exact three-gap reduction, endpoint budget and resulting finite proof. [Popescu (2025), p. 59](https://ssmr.ro/bulletin/pdf/68-1/articol_5.pdf#page=1) records this same open polygonal maximum in the inclusive convention, but works on triangle lower bounds. [Averkov et al., arXiv:2508.20009v2](https://arxiv.org/pdf/2508.20009v2) treat algorithmic, counting and partition questions; [Codenotti and Freyer, JLMS](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.12982) concerns lattice reduction/completion of convex bodies. None of these three is being invoked as a solution to the area conjecture. Exact-title and keyword checks found no matching proof in the accessible records; that is not an exhaustive originality certificate. No equality-case classification beyond the published attaining example is asserted.
