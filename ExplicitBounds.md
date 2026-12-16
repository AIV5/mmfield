# Explicit estimates at a fixed width

This note derives the constants in [README.md](README.md). Equation and
lemma numbers refer to the 16 December draft of
[The base field and the exact rank of rectangular matrix multiplication](pdf/field_and_rank.pdf).
[PROOFS.md](PROOFS.md) lists the checked theorems. Section 6 gives a
preliminary bound using the positive output rows. Section 7 uses all
directions to prove the matching exponent with two inner coordinates.

Let $p\ge q\ge 2$, $m\ge 1$, $s=pq$, $h=s-1$ and
$\Delta=R_K(p,q,m)-(p+q)m$. Put $\theta=1/Q$ if $K$ has $Q$ elements and
$\theta=0$ otherwise. The estimates in the first two sections work even
when $p+q<6$. Sections 3–7 assume $p+q\ge 6$.

## 1. Deleting a row and using Frobenius

Reducing the inner dimension by one saves at least $m$ products. In a rank
decomposition the linear forms on the second input separate all matrices.
Select $m$ of them that restrict to a basis of the dual of the last row.
Setting them to zero expresses this row in terms of the other rows. Set
the last column of the first input to zero. The surviving products compute
the smaller matrix product. By symmetry one can reduce $p$ in the same
way. In particular $\Delta$ is nondecreasing in each of $p,q$ at fixed $m$.

For a finite field of order $Q$ we obtain bounds with a free block size.
The [block version of the Frobenius argument](MMField/BlockPower.lean)
starts at $q=2k$. Write $R_K(p,2k,m)=pm+a$. For $m\ge1$ it proves

$$
p(km)^Q\le k a^Q.
$$

To see the factor $k$, extend the scalars and take $t^Q\ne t$. Use inputs
with two blocks of rows $-tZ,Z$ for $Z$ of size $k\times m$ and test
matrices $e_{ij}(I_k\;\;tI_k)$. Their products vanish. Raising a diagonal
of the algorithm to the $Q$th power fixes its original coefficients
and replaces $t$ by $t^Q$. After decoding, the product becomes
$(t^Q-t)e_{ij}Z$. On any subspace of the encoded inputs, place one
independent vector in each slot $i$. For each $j$ sum the transformed copies
over $i$. Decoding these $k$ sums recovers all rows of all $p$ original
vectors. Thus the expansion factor at the $Q$th step is at least $p/k$.
The first step lands in a kernel of dimension $a$. Minimal growth gives
the stated power inequality.

[Deleting rows](MMField/Deletion.lean) now gives, for every
$1\le k\le\lfloor q/2\rfloor$ and every width,

$$
R_K(p,q,m)\ge m\left(p+q-2k+k(p/k)^{1/Q}\right).
$$

For the complementary [upper estimate](MMField/BlockEstimates.lean), put
$x=(p/q)^{1/Q}$. Let $a_d$ count the degree-$d$ monomials in $pq$ variables
with each exponent below $Q$, with $a_d=0$ at negative degrees.
Take the first $d\ge0$ such that $a_{d+1}\le x a_d$. Such a degree
exists since the support is finite and $a_0=1$. Then $a_d>0$ and
$x^j a_{d-j}\le a_d$ for every $j\ge0$. At width $a_d$ the two-layer
algorithm uses at most

$$
p(a_d+a_{d+1-Q})+q(a_{d+1}+a_{d+2-Q})
\le (p+2qx+q)a_d
$$

products. Here $p=qx^Q$ and $Q\ge2$. The width is at most $Q^{pq}$,
so taking a direct algorithm on the final incomplete block gives

$$
\lambda_K(p,q)\le p+q(2x+1),\qquad
R_K(p,q,m)\le (p+q(2x+1))m+pqQ^{pq}.
$$

The estimate $p+q(2x+1)$ improves on $p+3qx$ whenever $p>q$.

For $q=2$ the choice $k=1$ gives the lower bound in Theorem 8. Its upper bound
$R_K(p,2,m)/m\le p+3p^\theta+7$ for $m\ge16^p$ uses the two homogeneous
degrees in (15) and (16). This argument is independent of Appendix A.

The exact formulas for $q=1$ and $(2,2)$ are in Section 3 of the draft.
The estimates for $(3,2)$ are the theorems
[lower_all and upper_floor16](https://github.com/Justus42/matmul-rank-n2m/blob/3ec4ac620603c2f5143c1fea20c5d726b20598fb/lean/MatMulRank/SolutionPappus.lean).
The same file gives the stronger upper bound $5m-\lfloor 2m/25\rfloor$
for $m\ge3$ if $|K|>2$.

## 2. Interpolating a partial block

Write $M_D=\binom{D+h}{h}$ for $D\ge0$. Require $D<Q$ in the finite
case. Let $u\le M_D$ be a positive block width. Choose the first $u$
degree-$D$ monomials in order of increasing exponent of $x_h$, breaking
ties arbitrarily. Let $U$ be their span and $U^+=\sum_i x_i U$.

If a degree-$D$ monomial $w$ was omitted, then $x_hw$ is missing from
$U^+$. Dividing $x_hw$ by $x_h$ gives $w$ again. Dividing by any other
variable gives a monomial whose exponent of $x_h$ is strictly higher
than that of $w$, so it too was omitted. The omitted monomials give
$M_D-u$ distinct omissions in degree $D+1$. Thus

$$
\dim U^+\le u+M_{D+1}-M_D=u+\binom{D+h}{h-1}.
$$

In Lean, the theorem `partial_block` constructs the subset, `full_layer`
counts all degree-$D$ monomials by induction, and `monomial_count`
combines these results using Pascal’s identity. Its only numerical
hypotheses are $h\ge1$ and $u\le M_D$.

Equation (11) gives the cost $pu+q\dim U^+$. It uses the product rule
and interpolation of homogeneous polynomials through degree $D+1$.
Degree $Q$ is allowed because replacing each pure power $x_i^Q$ by $x_i$
does not identify two monomials of that homogeneous degree. Summing over
full blocks and at most one partial block gives

$$
\Delta\le q\left\lceil\frac m{M_D}\right\rceil\binom{D+h}{h-1}.
$$

To minimize this expression it suffices to try degrees through the first
one with $M_D\ge m$, stopping at $Q-1$ if necessary. Beyond the first such
degree the ceiling stays at one and the binomial coefficient increases.
At $m=M_D$ the cost per column is at most $p+q+qh/(D+1)$.

For the example in the README use $(p,q,D)=(6,2,49)$ over the field of
order $64$. The upper bound is $8+22/50=211/25$ per column. For the
field of order two use Section 1 with $k=1$. The strict comparison is
$61^2<6\cdot25^2$.

## 3. A closed upper bound

Assume $p+q\ge6$, so $h\ge7$. Put $x=m^{1/h}$ and
$H=m/x+\theta m$. We claim $\Delta\le qhH$.

If $x<3$, the direct algorithm suffices since
$3(pq-p-q)\le q(pq-1)$. Otherwise take $D_*=\lceil 2x\rceil-1$. Then

$$
\frac{M_{D_*}}{m}\le
\prod_{j=1}^h\frac{2+j/3}{j}
=\frac{\binom{h+6}{h}}{3^h}\le 1.
$$

The last expression starts at $1716/2187$ for $h=7$ and decreases.
Take $D=D_*$ over an infinite field and $D=\min(D_*,Q-1)$ otherwise.
Since $M_D/(D+1)$ is nondecreasing in $D$, Section 2 yields

$$
\frac{\Delta}{qh}
\le \frac{m}{D+1}+\frac{M_D}{D+1}
\le m\left(\theta+\frac1{2x}\right)+\frac{m}{2x}=H.
$$

## 4. A finite-field correction and strictness over all fields

For $p\ge q\ge2$, $p+q\ge6$ and a field of $Q$ elements, Lean proves

$$
\Delta\ge
\begin{cases}
2m/(27Q-8) & q=2,\\
3m/(16Q-7) & q\ge3.
\end{cases}
$$

The deletion lemma reduces this to $(4,2)$ and $(3,3)$. We give the
argument in the order of the [checked proof](MMField/FiniteRemainder.lean).
It uses the normalization from Section 3 of the paper. All maps below are
extended to the algebraic closure, and the original coefficients lie in $K$.

### A return under Frobenius

Write $d=p-1$, $k=q-1$, $M=\overline K^m$. Use zero-based indices for
the original rows and columns. Write $\alpha,\beta,W$ for the two input
maps and the output map, so $W(\alpha(A)\beta(B))=AB$ with coordinatewise
multiplication. Choose a generic column $u$ and row $v$ with $u_0=v_0=1$.
Require that if a component of $\alpha(uv)$ vanishes, then that component
of $\alpha$ vanishes on all rank-one matrices. Also require $v_1^Q\ne v_1$.
This last condition just avoids the finitely many hyperplanes $v_1=a v_0$
for roots $a$ of $X^Q-X$. For $x\in M^k$ put

$$
B_v(x)=\begin{pmatrix}-\sum_{j=1}^k v_j x_j\\ x_1\\ \vdots\\ x_k\end{pmatrix},
\qquad Xx=\alpha(uv)\beta(B_v(x)),\qquad
D_i=\alpha(e_i v)/\alpha(uv)\quad (1\le i\le d).
$$

The ratios act diagonally. A zero denominator occurs only at a component
that vanishes identically and its ratio is set to zero. The normalization
makes $X$ injective. For $D=D_1$ suppose $D^Q Xx=Xy$. Cancelling the
common factor on nonzero components and using Frobenius gives

$$
\alpha(e_1 v^{[Q]})\beta(B_v(x))=
\alpha(u^{[Q]}v^{[Q]})\beta(B_v(y)).
$$

Brackets mean entrywise powers. Both sides vanish at any discarded
component. Apply $W$. The two output matrices have columns in the
independent directions $e_1$ and $u^{[Q]}$, so they both vanish. Hence

$$
\sum_{j=1}^k(v_j^Q-v_j)x_j=0.
$$

In particular, if all rows of $x$ except its first are zero, then $x=0$.
This [return test](MMField/FrobeniusReturn.lean) uses no derivatives.

### Cost of the intermediate steps

Use the quotient $J=\ker W/\operatorname{im} X$ and let $F_i x$ be the
class of $D_i Xx$. Write

$$
N=\bigcap_i\ker F_i,\quad n=\dim N,\quad
\Sigma(x_1,\ldots,x_d)=\sum_i F_i x_i,\quad
\ell=\operatorname{rank}\Sigma,\quad
u_*=\dim\ker\Sigma-dn.
$$

Here $\dim J=m+\Delta$. On $N$ define $Q_i$ by $XQ_i x=D_i Xx$.
Commutation gives $F_i Q_j=F_j Q_i$. Let $e$ be the rank of $Q_1$
modulo $N$. The [movement estimate](MMField/Defect.lean) is

$$
(d-1)e\le u_*.
$$

Indeed $N^d\subseteq\ker\Sigma$. For each $i>1$ insert $Q_1 x$ at
position $i$ and $-Q_i x$ at position one. After deleting position one
and reducing the other entries modulo $N$, these relations span $d-1$
independent copies of the image of $Q_1$ modulo $N$.

There is a subspace $H\subseteq N$ of codimension at most $(Q-1)e$
in $N$ such that $D^Q XH\subseteq\operatorname{im} X$. Indeed, impose
successively that each of the first $Q-1$ iterates of $Q_1$ stays in $N$.
Each costs at most $e$ dimensions. The last multiplication only has to
land in $\operatorname{im}X$, which it does automatically on $XN$.
The [Lean proof](MMField/Orbit.lean) extends the iteration by a projection
onto $N$ and takes the kernel of the combined constraints.

### Bounding the defect

Let $B_i,G_j,A_j$ be the maps of the paper and write
$\mathcal B(z)=\sum B_i z_i$. The two identities in
[Core](MMField/Core.lean) are

$$
B_i F_l=B_l F_i,\qquad A_jF_i x+B_i G_jx=\iota_i x_j,
$$

where $\iota_i$ inserts one row at position $i$. We recall the
[dimension estimates](MMField/DefectBounds.lean) to track the constants.

**For $(4,2)$**, put $t=m-n$, $a_i=\operatorname{rank}F_i$,
$b_{ij}=\dim(\operatorname{im}F_i+\operatorname{im}F_j)$ and
$c_{ij}=\operatorname{rank}(F_i,F_j)$ where the maps are stacked.
Project $\ker\mathcal B$ onto the third position outside $i,j$.
The image includes $\operatorname{im}F_i+\operatorname{im}F_j$ and
the pair relations in positions $i,j$ give $c_{ij}$ dimensions in
the kernel. Moreover $\operatorname{im}\mathcal B+A_1(\operatorname{im}\Sigma)$
is the full target. Thus $b_{ij}+c_{ij}\le\ell+3\Delta$. For distinct
$i,j,l$, the dimension formula on images and on kernels gives

$$
b_{ij}+b_{il}\ge\ell+a_i,\qquad c_{ij}+c_{il}\ge t+a_i.
$$

Summing and using $\sum_i a_i\ge\ell$ gives $u_*=3t-\ell\le18\Delta$.
Since $\ell\le m+\Delta$, we also have $3n\ge2m-19\Delta$.
The return test gives $H=0$. Now $e\le9\Delta$ and
$2m\le 19\Delta+3(Q-1)e\le(27Q-8)\Delta$.

**For $(3,3)$**, put $b=\operatorname{rank}\mathcal B$.
The pair relations contribute $2m-n$ dimensions to $\ker\mathcal B$,
so $b\le n+2\Delta$. If $(x_1,x_2)\in\ker\Sigma$, the second core
identity puts each transposed column $((x_1)_j,(x_2)_j)$ in
$\operatorname{im}\mathcal B$. Transposition is injective, so

$$
3m-\Delta\le4m-\ell=\dim\ker\Sigma\le2b\le2n+4\Delta.
$$

In particular $u_*\le4\Delta$ and $2n\ge3m-5\Delta$.
The second row projection is injective on $H$ by the return test.
Its image can be inserted independently in both output rows of
$\operatorname{im}\mathcal B$ by the second core identity on $N$.
Thus $2\dim H\le b\le n+2\Delta$. Combining these inequalities gives
$3m\le9\Delta+4(Q-1)e\le(16Q-7)\Delta$.

### A sharper estimate for at least five rows

For $p\ge5$ and $q\ge2$ the [single-direction estimate](MMField/SingleDirection.lean)
gives the stronger inequality

$$
(p-3)m\le(p-1)Q\Delta .
$$

Write $d=p-1$, $I_j=\operatorname{im} F_j$, and fix any $i$.
The key point is that we can bound $\dim I_i$ without first
estimating the codimension of $\bigcap_j\ker F_j$.

Take three indices $a,b,c$ distinct from each other and from $i$.
Interchange $a,b$ if necessary so that $\dim(I_i+I_a)\le\dim(I_i+I_b)$.
Write $P$ for the projection of $\ker\mathcal B$ to position $a$.
The relations supported at $a,j$ give $I_j\subseteq P$ for all $j\ne a$.
It follows by the dimension formula that

$$
\ell+\dim I_i\le\dim P+\dim(I_i+I_a).
$$

On the kernel of this projection, projecting to $c$ recovers at least
$I_i+I_b$ via the relations on $(c,i)$ and $(c,b)$. In the kernel of
both projections each of the $d-3$ positions $j$ outside $\{a,c,i\}$
supplies an independent copy of $I_i$ via the relation on $(j,i)$.
Indeed one can successively project to $j$ and continue on the kernel.
Thus

$$
\ell+(d-2)\dim I_i\le\dim\ker\mathcal B\le\ell+d\Delta .
$$

The upper bound follows from the covering identity of Section 4.
This argument works over every field. It yields
$(d-2)\operatorname{rank}F_i\le d\Delta$ for each individual $i$.

Now use a normalization satisfying the Frobenius return test for
the first direction. Imposing $D_1^QXx\in\operatorname{im} X$ costs
at most $Q\dim I_1$ dimensions. At each step impose $F_1 x=0$ on
the current parameter and take the next parameter by a linear left
inverse of $X$. Pull these conditions back to the original parameter
space. When the initial vector is supported in a single input slot,
the return test forces it to vanish. Hence $m\le Q\dim I_1$.
[LongSide](MMField/LongSide.lean) combines the two inequalities and
passes to the limit. In particular $4R_{\mathbb{F}_2}(5,2,m)\ge29m$.

### Why equality is impossible over any field

In fact $\Delta\ge1$ at every positive width. We can first extend any
putative equality algorithm to an algebraic closure, since its length
would still be $(p+q)m$. As before, deletion and the baseline reduce to
$(4,2)$ and $(3,3)$. We now work over an infinite field.

Call a pair $(u,v)$ admissible if $u_0=v_0=1$ and the zero components of
$\alpha(uv)$ vanish identically on all rank-one inputs. For any prescribed
finite list of scalars one can make $v_1$ avoid that list, by adding the
corresponding hyperplanes to the normalization argument. To each pair
associate the partition of the product coordinates into level sets of
$D=\alpha(e_1v)/\alpha(uv)$. There are finitely many partitions.
Choose one representative of each realized partition and then choose a
new pair avoiding all of their values of $v_1$. Its partition agrees
with that of a representative $(u',v')$, but $v'_1\ne v_1$.

The second diagonal $D'=\alpha(e_1v')/\alpha(u'v')$ is constant on each
level set of $D$. Lagrange interpolation gives $D'=f(D)$ for a polynomial
$f$. Therefore every $D$-invariant subspace is also $D'$-invariant.

Suppose $\Delta=0$. The defect bounds give $u_*=0$, so $e=0$ and $XN$
is $D$-invariant. Thus for each $x\in N$ there exists $y\in N$ with
$D'Xx=Xy$. Admissibility allows us to clear the denominators and decode,

$$
e_1 v'B_v(x)=u' v' B_v(y).
$$

The first rows imply $v'B_v(y)=0$, whence $v'B_v(x)=0$. Any $x\in N$
supported on its first row must then satisfy $(v'_1-v_1)x_1=0$.
Deleting that row is injective on $N$, so $n\le(k-1)m$.
This contradicts $3n\ge2m$ for $(4,2)$ or $2n\ge3m$ for $(3,3)$.

[Directions](MMField/Directions.lean) proves the simultaneous choice
and interpolation. [Strict](MMField/Strict.lean) proves both contradictions
and lifts strictness to all the stated dimensions. The argument yields a
positive integer excess. It does not show that the excess diverges with $m$.

### Separation with fixed short dimensions

Both estimates give $\Delta\ge2m/(27Q)$. If $m\ge(54Qqh)^h$ and the
comparison field $L$ is infinite or has at least $54Qqh$ elements, then
Section 3 bounds its excess by $m/(27Q)$. Subtraction gives
$R_K(p,q,m)-R_L(p,q,m)\ge m/(27Q)$ simultaneously for all these fields.
The [uniform theorem](MMField/FixedGap.lean) allows $L$ to range over
fields in a different universe from $K$.

## 5. The order of the remainder for $p\ge q\ge3$

Write $r=R_K(p,q,m)$ and keep $s=pq$, $h=s-1$ and
$H=m^{1-1/h}+\theta m$ from Section 3. The [checked bounds](MMField/Power.lean)
are

$$
\frac{H}{144s^6}\le\Delta\le qhH.
$$

The main step is an integer implication valid over **every** field. In
this section $n$ denotes a degree parameter.

$$
r<(n+1)^h\quad\Longrightarrow\quad m\le65s^6 n\Delta.
$$

To deduce the lower bound take $x=m^{1/h}$ and $n=\lfloor2x\rfloor$.
The naive algorithm gives $r\le sm\le 2^h m<(n+1)^h$.
Thus $m/x\le130s^6\Delta$. Section 4 gives $\theta m\le14\Delta$,
including the infinite-field convention. Adding proves the claim.
The [extraction of the exponent](MMField/PowerLimit.lean) uses this
integer implication, the baseline and the preceding estimates. The
constants are uniform even if the field varies with the width.

### 5.1. A dimension inequality for commuting operators

Extend the given algorithm to an algebraic closure, preserving its
length. Here is the abstract estimate
[used in Lean](MMField/JetGrowth.lean).

Take $r$ points in affine $h$-space, with repetitions allowed. Let $D_i$
be the diagonal of their $i$-th coordinates. Let $d_i$ be the same
diagonal with entries selected or repeated by one fixed index map.
Consider a linear map on a space of dimension $a$,

$$
Fv=(Xv,Yv,(Z_i v)_{i=1}^h),
$$

where $X$ is injective and $(v_i)_i\mapsto\sum_i Z_i v_i$ is injective.
The commuting operators

$$
M_i(x,y,z)=(D_i x,d_i y-z_i,(d_i z_j)_j)
$$

record values and first derivatives. Indeed the middle component of
$P(M)(x,y,z)$ equals $P(d)y-\sum_i(\partial_i P)(d)z_i$.
For arbitrary endomorphisms $T_i$ of the domain, set
$b=\sum_i\operatorname{rank}(M_i F-F T_i)$. Then

$$
r<(n+1)^h\quad\Longrightarrow\quad a\le(h+2)hn b.
$$

**Why the expansion is forced.** Take any subspace of the image of
$F$, of dimension $k$. Restrict and reparametrize $F$ so that $k$
selected coordinates of $X$ are the identity. Write $S$ for the
diagonals on these selected coordinates. Let $V$ be the span after
applying all polynomials in the $M_i$ of degree at most $t=hn$.
The subspace $E$ of $V$ where the selected coordinates vanish has
dimension $\dim V-k$.

There are polynomials $A,B$ of degree at most $t$, depending on a
parameter $u$, for which $g=A/B$ specializes to zero at each of the
$r$ points and the vector $f=\nabla g$ specializes to a nonzero vector
at each point. We explain the construction below. Write $g(S),f_i(S)$
for diagonal evaluation. Consider

$$
L=g(d)Y-Yg(S)-\sum_i Z_i f_i(S).
$$

At the specialization this map is injective by the joint injectivity
of the $Z_i$ and the nonzero gradient at each selected point. A nonzero
minor remains nonzero outside a finite set of parameter values. We can
therefore choose $u$ so that $L$ is injective and all denominators
are nonzero.

The [common subspace argument](MMField/JetTest.lean) uses only degree
$t$. The following $h+1$ maps all take values in $E$, by checking
the selected coordinates.

$$
\begin{aligned}
U&=A(M)F-B(M)F g(S),\\
U_i&=(\partial_i A)(M)F-(\partial_i B)(M)F g(S)-B(M)F f_i(S).
\end{aligned}
$$

The middle component of $U$ plus the sum of the $i$-th correction
components of $U_i$ equals $B(d)L$. Consequently
$k\le(h+1)\dim E$ and $(h+2)k\le(h+1)\dim V$.

The first expansion of the original image by the identity and the
$M_i$ has dimension at most $a+b$. For $a>0$, the
[linear version of the Petridis argument](MMField/OperatorGrowth.lean)
provides a nonzero subspace whose $t$-step expansion factor is at most
$((a+b)/a)^t$. Applying the preceding lower bound there gives
$(h+2)a^t\le(h+1)(a+b)^t$. The elementary inequality
$(a+b)^t-a^t\le tb(a+b)^{t-1}$ for $t\ge1$ gives $a\le(h+2)tb$.
The case $t=0$ forces $a=0$.

**Constructing the rational function.** The $(n+1)^h$ monomials with
exponents from $0$ to $n$ give a nonzero vanishing polynomial of
degree at most $hn$. On any nonempty subset of the points take a
nonzero vanishing polynomial of least total degree. One partial
derivative is nonzero at some point. Otherwise minimality would force
every partial derivative to be the zero polynomial. In characteristic
zero this would give a constant. In positive characteristic the
polynomial would be a power of a lower-degree vanishing polynomial,
by [extracting roots](MMField/Vanishing.lean) in the algebraic closure.

Remove the points where the gradient is nonzero and repeat. Add the
successive polynomials with coefficients $u^1,u^3,u^7,\ldots$ to get
$A$. At a point first removed at exponent $e$, the leading gradient
coefficient $c$ is nonzero and the value of $A$ vanishes to order
greater than $2e$. Choose a direction $v$ with $v\cdot c\ne0$ for
every such coefficient and set $B=\partial_v A$. Then $A/B$ and
its gradient specialize to $0$ and $c/(v\cdot c)$, respectively.
[Detector](MMField/Detector.lean) and [RationalJet](MMField/RationalJet.lean)
prove these identities algebraically, with no topology on the field.

### 5.2. Maps from a multiplication algorithm

Use the [normalized coordinates](MMField/MakeChart.lean) of Section 4,
now taking all output rows. The $X_j$ encode the separate input slots,
$W_l$ decodes row $l$ and $D_{ab}$ is diagonal. The defining identities are

$$
W_l D_{ab} X_j=\delta_{la}\delta_{bj} I,\qquad
W_l X_j=\delta_{l0}\delta_{j0} I .
$$

Write $W$ for all decoder rows together, $Xy=\sum_j X_j y_j$,
$L_a=D_{a1}X_1$ and $O_{abj}=D_{ab}X_j-\delta_{bj}L_a$.
Here $1$ denotes a chosen nonzero inner index. The maps $O_{abj}$
take values in $\ker W$, of dimension $qm+\Delta$.

Call a parameter $x$ **clean** if $O_{abj}x$ belongs to the image
of $X$ for every $a,b$ and every $j\ne0$. Taking $c$ distinct from
$a$ and $0$, put $T_{ab}=W_cD_{ab}L_c$ and $P_a=L_a-X_1T_{a1}$.
On clean parameters,

$$
D_{ab}X_j x=X_j T_{ab}x+\delta_{bj} P_a x\qquad (j\ne0).
$$

Indeed $W_cD_{cl}$ reads slot $l$ on the image of $X$. Commute
$D_{cl}$ past $D_{ab}$ and use the condition on $O_{clj}x$.
This reads $\delta_{lj}T_{ab}x$ from $D_{ab}X_jx$.
Subtract the matching expression for $L_a$ when $b=j$ and use
injectivity of the combined readout on the image of $X$.

Call $x$ **ready** if $x$ and all $T_{ab}x$ are clean. Choose
$j\ne0,b$, which is possible because $q\ge3$. Commuting $D_{ab}$
past $D_{cj}$ on $X_j x$ gives
$D_{ab}P_c x=P_cT_{ab}x+X_j[T_{cj},T_{ab}]x$. Read a product of two
diagonals on $P_l x$ through a row $l$ distinct from both row indices.
The extra term disappears on that row, so interchanging the diagonals
shows the $T$'s commute on $x$. Thus $D_{ab}P_c x=P_cT_{ab}x$.
For the remaining input define

$$
R_{ab}=D_{ab}X_0-(X_0-P_0)T_{ab}-\delta_{b0}P_a .
$$

These maps take values in $\ker W$. On ready parameters they satisfy
the [symmetry identity](MMField/AllSlots.lean)

$$
W_lD_{cf}R_{ab}x=W_lD_{ab}R_{cf}x.
$$

A parameter is **complete** if it is ready and all these errors vanish.
Use the $h$ directions $u=(a,b)\ne(0,0)$ and the following three
blocks in the dimension inequality of Section 5.1.

$$
X'=P_0,\qquad Y_j=X_j,\qquad
Z_{j,u}=\delta_{bj}P_a-\delta_{j0}P_0 T_{ab}.
$$

Since $W_lP_a=\delta_{la}I$, $X'$ is injective and applying $W_a$
to slot $b$ recovers the argument of $Z_u$ in the joint sum.
The error for a direction $u$ vanishes if $x$ is complete and
$T_{ab}x$ is ready. This is [the same test](MMField/ChartJets.lean)
in both cases below.

### 5.3. Three distinguished positive rows for $p\ge4$

Use three positive rows in the quotient argument of Section 4.
Let $k=q-1$ and write $t_0=km-\dim N$. As in that argument,
$3t_0\le\ell+18\Delta$. The core identities put every row of
each vector of $N$ independently into each of the three positions
of $\operatorname{im}\mathcal B$. Consequently
$3\dim N\le k\operatorname{rank}\mathcal B$. Together with
$\ell\le\dim\ker\mathcal B$ this gives
$\ell\le3\Delta+3t_0/k$. Since $k\ge2$,
$\ell\le24\Delta$ and $t_0\le14\Delta$.

Here a cost is a bound on codimension. Enforcing membership in $N$
on vectors supported in each positive slot costs at most
$b_0=14q\Delta$. Then $D_{i0}X_jx$ belongs to the image of $X$
for each distinguished row $i$ and $j\ne0$.

The map $y\mapsto Xy-L_0 y_0$ takes values in $\ker W$. If $y_0$
satisfies the preceding conditions, reading slot zero through a
distinguished row recovers $y_0$. This makes the restricted map
injective, so [its image](MMField/Chart.lean) has codimension at
most $\Delta+b_0$ in $\ker W$. Put all $O_{abj}x$ in this image.
Reading through a distinguished row different from $a$ gives zero
for $y_0$ by commutation. This proves cleanliness at cost

$$
b_1=b_0+pq^2(\Delta+b_0)\le16s^2\Delta .
$$

Readiness costs $(1+s)b_1$. Repeat the construction with $P_0$ in
place of $L_0$, imposing cleanliness on $y_0$. Putting all $R_{ab}x$
in the resulting image costs $s(\Delta+b_1)$. The symmetry identity
now makes all reads of $R_{ab}x$ through a distinguished row
different from $a$ vanish, so $R_{ab}x=0$.

For each generator we also need readiness of its image. Hence its
error rank is bounded by
$2(1+s)b_1+s(\Delta+b_1)\le65s^3\Delta$.
Now Section 5.1 with $a=m$ and $(h+2)h\le s^2$ gives the integer implication.
[PowerBudget](MMField/PowerBudget.lean) checks the arithmetic.

### 5.4. The two positive rows at $(3,3)$

Use $N\subseteq M^2$ and $\mathcal B$ of Section 4. Let $S$ consist
of those vectors of $M$ which can be inserted separately in both
positions of $\operatorname{im}\mathcal B$. Let $X_+$ encode only
the two positive input slots. The [two-row inequalities](MMField/TwoRows.lean)
give

$$
N\subseteq S^2\subseteq\operatorname{im}\mathcal B,\qquad
\dim S^2-\dim N\le2\Delta,\qquad
4\dim S\ge3m-5\Delta,\qquad
\dim\ker B_i\le6\Delta .
$$

The costs below are codimensions **inside $S$**. On $N$, the pair
$(Q_2x,-Q_1x)$ lies in $\ker\Sigma$ by commutation. The codimension
of $N^2$ in that kernel is at most $4\Delta$. Requiring both single
slots to land in the resulting part of $N$ costs $12\Delta$.
Now each $D_{i0}X_jx$ with positive $i,j$ lies in $X_+S^2$.

For $b,j>0$, the class of $O_{0bj}x$ in $J$ is killed by $B_1$,
by commuting $D_{10}$ past $D_{0b}$. Imposing zero class for all
four pairs brings the total cost to $72\Delta$. Reading the resulting
identities with $W_0D_{i0}$ shows that
$D_{i0}X_jx=X_jU_i x$ for one map $U_i$ independent of $j$, with
$U_i x\in S$. Thus $D_{i0}O_{abj}x=O_{abj}U_i x$ for all $j>0$.
The same cancellation on all 18 triples puts $O_{abj}x$ in the
image of $X_+$ at total cost $180\Delta$.

Impose the last conditions on both $U_i x$ as well, at total cost
$540\Delta$. Commutation on a slot $j\ne0,b$ then puts
$D_{i0}X_jT_{ab}x$ in the image of $X_+$ for both $i$.
The vector supported in slot $j$ with value $T_{ab}x$ belongs to
$N$, so $T_{ab}x\in S$. Requiring cleanliness of the nine images
now gives [readiness and stability](MMField/SquarePositive.lean)
at total cost $5400\Delta$.

Write $Z_{ab}$ for the class of $R_{ab}$ in $J$. By symmetry
$(Z_{20}x,-Z_{10}x)\in\ker\mathcal B$. The pair map
$y\mapsto(F_2 y,-F_1 y)$ has image of codimension at most $2\Delta$
in that kernel. If the pair comes from $y$, then
$A_jF_i y=B_i Z_{0j}x$ by symmetry. The core identities give
$y\in S^2$. The pair map kills $N$, so its image on $S^2$ has
dimension at most $2\Delta$. Thus making the pair zero costs at
most $4\Delta$ in all.

Now $R_{i0}x$ belongs to the image of $X_+$ for positive $i$.
Symmetry and cancellation of $B_1$ put all three $R_{0b}x$ there
at further cost $18\Delta$. Reading through $W_0D_{0j}$ for $j>0$
gives $R_{i0}x=0$. Repeating cancellation for all nine errors costs
another $54\Delta$. Reading through any row different from $a$ gives
$R_{ab}x=0$. This proves [completeness](MMField/SquareFull.lean)
at total cost $5476\Delta$.

Apply Section 5.1 on $S$, using a linear retraction onto $S$ after
each $T_{ab}$. Stability makes the retraction exact on the chosen
subspace. Each generator has error rank at most
$(5476+5400)\Delta=10876\Delta$, so

$$
\dim S\le10\cdot8n\cdot8\cdot10876\Delta .
$$

Together with $3m\le4\dim S+5\Delta$ and $n\ge1$ for positive
width, this proves the integer implication with the same constant as before.

## 6. A first bound for $q=2$ using the positive rows

For all fields and $p\ge4$ the two-slot argument proves

$$
R_K(p,2,m)-(p+2)m\ge
\begin{cases}
m^{2/3}/2\,000\,000 & p=4,\\
m^{1-1/(p-1)}/(32(p-1)^5) & p\ge5.
\end{cases}
$$

The key feature is that only the $d=p-1$ positive output rows are
used as directions in Section 5.1. Section 7 recovers the other $p$
directions and reuses the subspace constructed in Section 6.3.

### 6.1. Choosing the first input image

Keep the notation $D_i,E,E_i,X,Y$ of Appendix A.5 of the paper. We
write $W_+$ for the positive rows of $W$ after projection. Thus

$$
WX=WD_iX=0,\qquad WEX=WY,\qquad WE_iX=WD_iY,
\qquad W_+Y=0,\qquad W_+D_iY=\iota_i .
$$

Write $M$ for the width space. Use $U=M$ when $p\ge5$, and
$U=N=\bigcap_i\ker F_i\subseteq M$ when $p=4$, identifying a single
input slot with $M$. Write $X_U$ for the restriction of $X$ to $U$.
Select $\dim U$ coordinates on which $X_U$ is invertible. Let $L$ be
the projection to these coordinates followed by that inverse. Then

$$
LX_U=I,\qquad L A=L A X_U L
$$

for every diagonal $A$, since a diagonal preserves the kernel of the
coordinate projection. In particular $T_i=L D_i X_U$ commute exactly.
Set $C_i=E_i-E D_i$.

We will choose a map $Y'$ differing from $Y|_U$ by a map into
$\operatorname{im}X$, with $LY'=0$. Define $P_i=D_iY'-Y'T_i$.
Then $W_+P_i$ inserts $U$ in row $i$, so $\sum_i P_i x_i=0$
implies every $x_i=0$. The goal is to arrange two identities on a
subspace of $U$ of small codimension,

$$
D_iX_Ux=X_UT_i x,\qquad
P_i x=(I-X_U L)C_iX_Ux .
$$

Call the first condition for every $i$ the stability condition.
For the second, it suffices to put $P_i x-C_iX_Ux$ in
$\operatorname{im} X_U$, because $LP_i=0$.

Once the two identities hold at $x$ and $T_i x$, also impose
stability at $L C_j X_U x$ for each $j$. The diagonal identity for $L$
and commutation of $D_i$ with $C_j$ give $D_i P_j x=P_j T_i x$.
Consequently the maps $(X_U,Y',(P_j)_j)$ have zero error for generator
$i$ on this subspace in Section 5.1. We track the codimensions next.

### 6.2. At least five output rows

By Section 4, $\operatorname{rank}F_i\le d\Delta/(d-2)\le2\Delta$.
Thus stability costs $b_0=2d\Delta$. Take
$Y'=Y-XLY$ and set $G=Y'-EX$, $K_i=D_iY'-E_iX$.
Here $K_i$ denotes a map, not a field. Both maps have image in $\ker W$.
For stable $x$,

$$
W_+D_i(Gx+Xy)=\iota_i x.
$$

This proves injectivity of $(x,y)\mapsto Gx+Xy$ on the restricted
domain. Its image has codimension at most $\Delta+b_0$ in $\ker W$.
Requiring $x$ to be stable and all $K_i x$ to lie in that image
costs $b_1=b_0+d(\Delta+b_0)$.

Write $K_i x=G u_i+Xv_i$ there. For $j\ne i$, commuting $D_i,D_j$
and using stability gives

$$
W_+D_jK_i x-\iota_j T_i x=W_+D_iK_j x-\iota_i T_j x.
$$

The two sides are supported in different rows, so $u_i=T_i x$.
This puts $P_i x-C_iXx$ in $\operatorname{im} X$, as required.
The cost for a generator is at most $2b_1+db_0\le8d^2\Delta$.
[The dimension inequality](MMField/NarrowJets.lean) with $d$ directions
gives

$$
r<(n+1)^d\quad\Longrightarrow\quad
m\le(d+2)dn\cdot d\cdot8d^2\Delta\le16d^5 n\Delta .
$$

As $2p\le2^d$, taking $n=\lfloor2m^{1/d}\rfloor$ gives the
[claimed power](MMField/NarrowPower.lean).

### 6.3. Four output rows

The estimates of Section 4 now read

$$
2m\le3\dim N+19\Delta,\qquad
\dim\ker\Sigma\le3\dim N+18\Delta.
$$

We use the second inequality twice. First, whenever linear functions
$u,v$ of the parameter satisfy $F_i u=F_j v$ with $i\ne j$, putting
$u,-v$ in slots $i,j$ produces an element of $\ker\Sigma$.
Since $N^3$ has codimension at most $18\Delta$ there, one can require
$u\in N$ at that cost. In particular the maps $Q_i$ defined by
$XQ_i x=D_iXx$ on $N$ satisfy $F_iQ_j=F_jQ_i$. Thus all three $Q_i$
land in $N$ at cost $54\Delta$. This gives stability on that subspace
since $L$ is a left inverse of $X_U$.

**Lifting compatible classes.** Let $i,j,l$ be distinct positive rows.
Inside $\ker\mathcal B$ with slot $l$ zero, the map
$z\mapsto(\iota_i F_j z-\iota_j F_i z)$ has image of codimension at most
$21\Delta$. Indeed projection to slot $l$ recovers at least
$\operatorname{im}F_i+\operatorname{im}F_j$, and
$\dim\ker\mathcal B\le\ell+3\Delta$. Thus the kernel of that projection
has dimension at most $\operatorname{rank}F_l+3\Delta$.
The pair map has rank at least $\operatorname{rank}F_i$. The preceding
argument with $v=0$ bounds $\dim\ker F_i-\dim N$ by $18\Delta$,
which proves [the codimension claim](MMField/ThreeRelations.lean).

Suppose classes $Z_i$ in $J$ depend linearly on $x$ and satisfy
$B_i Z_j=B_j Z_i$ on a subspace of codimension $b$. For the pair
$(1,j)$ we may require $Z_1=F_1 z$, $Z_j=F_j z$ at additional cost
$21\Delta$. Choose the lift $z$ linearly. Fix a linear section of $F_1$
on its image and extend it to $J$. Applying it to $Z_1$ gives $v$,
independent of $j$. Since $F_1(z-v)=0$, requiring $z-v\in N$
costs at most $18\Delta$. Intersecting the subspaces for both pairs
gives $Z_i=F_i v$ for all $i$ at total cost $2(b+39\Delta)$.
This is the [common lift](MMField/PairLift.lean).

**Correcting $Y$.** Use $Y_U=Y|_U$ and set

$$
H_i=D_iY_U-E_iX_U-(Y_U-EX_U)T_i .
$$

These maps take values in $\ker W$. Impose stability at $x$ and the
three $T_i x$, at cost $216\Delta$. Modulo $\operatorname{im}X$
write $Z_i=[H_i]$. We have

$$
B_i Z_j x=W_+D_iD_jY_Ux-\iota_j T_i x-\iota_i T_j x.
$$

The right side is symmetric. The common lift supplies a linear map
$v:U\to M$ with $Z_i x=F_i v x$ at cost $510\Delta$.
Set $Y'=Y_U-Xv$. We can add $L Y'$ to $v$ via $U\subseteq M$
without changing any $F_i v$. This makes $LY'=0$ for the corrected
map. Now the [errors](MMField/FourCorrection.lean)

$$
A_i=P_i-C_iX_U
$$

take values in $\operatorname{im}X$ on this subspace. Indeed on a
stable vector $A_i x=H_i x-D_i X v x+Xv T_i x$.

**Restricting the errors further.** Impose the same conditions at
$x$ and the three $T_i x$. Since the $T_i$ commute and $x$ is stable,

$$
D_iA_j x-D_jA_i x=A_jT_i x-A_iT_j x.
$$

Choose a linear left inverse $f$ of the full map $X$. Taking classes
gives $F_i f A_j x=F_j f A_i x$. By the estimate on $\ker\Sigma$
we can require $f A_j x\in N$ at additional cost $18\Delta$ for each
$j$, choosing $i\ne j$. Thus all $A_j x$ belong to
$\operatorname{im}X_U$ at total cost at most
$3(4\cdot510+18)\Delta=6174\Delta$.

This [completes the two identities](MMField/FourCenter.lean)
in Section 6.1. Each generator costs at most
$(2\cdot6174+3\cdot54)\Delta=12510\Delta$. Section 5.1 gives

$$
r<(n+1)^3\quad\Longrightarrow\quad
\dim N\le5\cdot3n\cdot3\cdot12510\Delta .
$$

Together with the lower bound on $\dim N$ this implies
$m\le10^6n\Delta$ for $n\ge1$. Since $r\le8m$, taking
$n=\lfloor2m^{1/3}\rfloor$ proves
[the exponent](MMField/FourPower.lean) $2/3$.

### 6.4. One threshold for all fields and dimensions

By deletion, $\Delta$ is nondecreasing in each fixed dimension.
Thus the $(4,2)$ estimate covers every $p,q\ge2$ with $p+q\ge6$ up
to symmetry, except $(3,3)$. For that pair, if $m\le 2^{30}$ then
$m^{2/3}\le2^{20}$ and strictness suffices. For $m\ge2^{30}$,
$m^{7/8}\ge m^{2/3}m^{1/5}\ge64m^{2/3}$. Now apply Section 5
and $144\cdot9^6\le64\cdot2\,000\,000$. We conclude that

$$
R_K(p,q,m)-(p+q)m\ge\frac{m^{2/3}}{2\,000\,000}
$$

holds uniformly in the field and the dimensions. In particular, given
a natural number $C$, one may choose the width threshold before
quantifying over all fields and all admissible pairs $(p,q)$.
[UniformExcess](MMField/UniformExcess.lean) checks this order of
quantifiers directly.

## 7. All $2p-1$ directions when $q=2$

For $p\ge4$ we will prove the lower bound with exponent $1-1/(2p-1)$.
There are two difficulties. The argument in Section 5.2 needs an inner
slot different from two specified slots. We replace this choice by
varying the normalization and comparing coefficients. At $p=4$, one also
needs a stronger estimate on the common kernel $N$ from Section 6.3.
We give that step first.

### 7.1. A family of normalizations

Start with a minimum formula of length $r=(p+2)m+\Delta$. Extend its
scalars to an algebraic closure, keeping all $r$ terms. Its minimality
over the larger field is unnecessary. Use $M$ for the width space of
dimension $m$ and $\iota_j$ for insertion in output row $j$. For
$1\le i\le p-1$ the [normalized maps](MMField/Pencil.lean) satisfy

$$
\begin{aligned}
WX&=WD_iX=0,& WY&=WEX=\iota_0,\\
WEY&=WE_iY=0,& WD_iY&=WE_iX=\iota_i .
\end{aligned}
$$

Here $E_i$ is called `B i` in the formalization.
The map $W$ is surjective, $X$ is injective and
$\dim\ker W=2m+\Delta$. Put $G=Y-EX$, $F=EY$ and $C_i=E_i-ED_i$.
The unindexed $F$ here is different from the quotient maps $F_i$.
For a scalar $z$ let $L_z=I+zE$. All but finitely many $z$ are regular,
meaning that $L_z$ is invertible. The [shift](MMField/PencilShift.lean)
keeps $W$ and replaces the other maps by

$$
\begin{aligned}
X_z&=L_z(X-zY)=X-zG-z^2F,& Y_z&=L_zY,\\
D_i(z)&=(D_i+zE_i)/L_z,& E(z)&=E/L_z,\qquad E_i(z)=E_i/L_z .
\end{aligned}
$$

Division is coordinatewise. Substitution gives the same output identities
and $C_i(z)=C_i/L_z^2$. The difference of $D_i(z)$ and $D_i(w)$ is
$(z-w)C_i/(L_z L_w)$. Thus each coordinate is constant where $C_i$
vanishes and separates all regular parameters otherwise.

For every regular $z$ and each $i$, we need $D_i(z)X_z$ to take values
in $\operatorname{im} X_z$ on a subspace of codimension at most $b$.
For $p\ge5$, Section 4 gives $b=2\Delta$ for every normalization. At
$p=4$ the next two steps give $b=2\,401\,989\Delta$.

### 7.2. Four rows and the kernel of a diagonal minor

Fix any positive row $i$ and identify $M^2$ with $YM+XM$ by
$(x,y)\mapsto Yx+Xy$. This map is injective by applying $W$ and then
using injectivity of $X$. Set

$$
V=\{v\in YM+XM:C_i v=0\},\qquad \rho=\dim V.
$$

We first show $3(m-\dim N)\le\rho+23\Delta$. Put $K_0=\ker W$,
$J=K_0/XM$ and $\widetilde U=\sum_{j=1}^3 WD_j K_0$, keeping the
zeroth output row. The [map](MMField/FullDecoder.lean) from $J^3$
onto $\widetilde U$ kills every pair relation from Section 4 since
$D_jD_l=D_lD_j$. Its kernel has dimension at least
$\ell=\dim\sum_j\operatorname{im}F_j$. Indeed, order two indices
$a,b$ so that $\operatorname{rank}F_a\le\operatorname{rank}F_b$
and let $c$ be the third. Projection of the relations to slot $a$
covers $\operatorname{im}F_b+\operatorname{im}F_c$. The relations
between $b,c$ are in the kernel of this projection and contribute at
least $\operatorname{rank}F_b$. By Section 4,

$$
\dim\widetilde U\le3(m+\Delta)-\ell\le3\dim N+21\Delta .
$$

The map $\pi:K_0\to M^4/\widetilde U$, $v\mapsto WEv\bmod\widetilde U$,
is onto. Indeed $WEX=\iota_0$ and $WED_jX+WD_jG=\iota_j$ with
$G(M)\subseteq K_0$. It follows that
$\dim\ker\pi\le3\dim N-2m+22\Delta$.

For $v=Yx+Xy$ the vector $Ev-Yy$ belongs to $K_0$. Requiring it to
belong to $XM$ costs at most $\dim J=m+\Delta$ dimensions. Then
$Ev=Yy+Xu$ for some $u$, and $WC_iv=WE_iv-WD_iEv=0$.
For every $Yx+Xy$ we have

$$
WC_i(Yx+Xy)=WD_i(Gy-Fx)\in\widetilde U .
$$

Apply this to $Ev$ and commute $C_i$ with $E$. Hence $C_i v\in\ker\pi$
on a subspace of dimension at least $m-\Delta$. The kernel of $C_i$
there has dimension at most $\rho$. This proves the
[initial estimate](MMField/MinorSupport.lean)

$$
m-\Delta\le\rho+3\dim N-2m+22\Delta .
$$

### 7.3. Twelve shifts and three sums

Let $W_i$ denote the $i$-th output of $W$. By Section 6.3 there are
maps $Y'=Y|_N-Xu$, $T:N\to N$ and $P=D_iY'-Y'T$ with $W_i P$ the
inclusion into $M$. The relations

$$
D_iX_N=X_NT,\qquad D_iP=PT
$$

hold on a common subspace of $N$ of codimension at most $12510\Delta$.
Impose them on the first 24 iterates, starting at the zeroth, for
both $x,y\in N$. This costs at most $2\cdot24\cdot12510\Delta$
dimensions. For $v=Y'x+X_N y$, [iteration](MMField/MinorMotion.lean)
gives, whenever $0\le j<24$,

$$
W_iD_i^{j+1}v=(j+1)T^j x,\qquad
XW_iD_i^{j+1}v=(j+1)D_i^jXW_iD_i v .
$$

The first observation $W_i D_i v$ recovers $x$, so these vectors form
a [subspace](MMField/MinorTrack.lean) of dimension at least
$2\dim N-600480\Delta$. On this subspace

$$
C_i v=C_i X W_iD_i v=0\quad\Longrightarrow\quad v=0.
$$

Indeed if $D_iXx=Xy'$ and $C_iXx=0$, then $E_iXx=EXy'$.
Applying $W$ gives $\iota_i x=\iota_0 y'$, hence $x=0$.
Use this first on $x$ and then on $y$.

Now repeat the argument for the shifted maps. Since
$Y_z x+X_z y=L_z(Y(x-zy)+Xy)$, the corresponding kernel dimension
$\rho_z$ is at most $\rho$. Inside the original $V$, take the subspace
$V_z$ on which $L_zv$ belongs to the subspace just constructed for
the shift $z$. Its codimension in $V$ is at most
$2(m-\dim N_z)+600480\Delta$, where $N_z$ is the shifted common kernel.
By the [change of parameters](MMField/MinorChange.lean) and Section 7.2,

$$
3\dim V_z\ge \rho-1\,801\,486\Delta .
$$

On the support of $L_zv$ for $v\in V$, $D_i(z)$ agrees with $D_i$.
Thus for $v\in V_z$ the [observations](MMField/MinorObservations.lean)
satisfy

$$
O_j(z,v)=(X-zY)W_iD_i^{j+1}L_zv
=(j+1)D_i(z)^j O_0(z,v),\qquad 0\le j<24.
$$

Moreover $C_i O_0(z,v)=0$ implies $v=0$ by the shifted detection
statement. Choose twelve distinct regular $z$. The map

$$
\bigoplus_z V_z\longrightarrow V^3,\qquad
(v_z)_z\longmapsto
\left(\sum_z v_z,\ \sum_z z v_z,\ \sum_z z^2 v_z\right)
$$

is injective. To see this, suppose the three sums vanish. The first
formula for $O_j$ has degree at most two in $z$ with coefficients
linear in $v$, so $\sum_z O_j(z,v_z)=0$. At each coordinate with
$C_i\ne0$, the values $t_z$ of $D_i(z)$ are distinct. Writing $a_z$
for the coordinate of $O_0(z,v_z)$ gives

$$
\sum_z (j+1)a_z t_z^j=0,\qquad 0\le j<24 .
$$

These equations force all $a_z=0$ in every characteristic. More
generally, if the first $2k$ values of $\sum_t(a_t+j b_t)t^j$
vanish for $k$ distinct scalars, then $a_t=t b_t=0$ for every $t$.
For the [induction](MMField/DoubleRoots.lean), apply the forward
shift minus one scalar $u$ twice. This removes its term and replaces
the other coefficients by $a_t(t-u)^2+2b_t t(t-u)$ and $b_t(t-u)^2$.
Induction recovers $a_t=t b_t=0$ for $t\ne u$. The first two original
equations finish the proof. This avoids dividing by $j+1$ and allows
a zero scalar. Taking $b_t=a_t$ proves the assertion. Consequently
$C_i O_0(z,v_z)=0$ for each $z$, and every $v_z$ vanishes.

Counting dimensions in this injection gives
$12(\rho-1\,801\,486\Delta)\le9\rho$. Combining with Section 7.2
[proves](MMField/MinorBound.lean)

$$
\rho\le7\,205\,944\Delta,\qquad m-\dim N\le2\,401\,989\Delta .
$$

The argument applies to every normalization, including each regular
shift. This supplies the missing bound in Section 7.1.

### 7.4. Comparing coefficients

Return to arbitrary $p\ge4$. For the rest of the proof $b$ has the
value specified in Section 7.1. Write $A\simeq_c B$ when $A=B$ on
a subspace of codimension at most $cb$. This means
$\operatorname{rank}(A-B)\le cb$. Intersecting subspaces adds costs,
and taking an inverse image under any linear map does not increase
the cost. In particular these comparisons can be composed on either
side by fixed linear maps.

Let $A(z)$ be a quadratic polynomial of linear maps. Suppose that for
all but finitely many $z$, $A(z)$ takes values in $\operatorname{im} X_z$
on a subspace of codimension at most $cb$. The subspace may depend
on $z$. The concatenated matrix $[X_z,A(z)]$ has rank at most $m+cb$.
[Specialization by minors](MMField/RankPencil.lean) gives the same
bound at zero. Since $X$ is injective, a linear left inverse gives
$T$ with $A(0)\simeq_c XT$. The next polynomial

$$
\frac{A(z)-X_zT-A(0)+XT}{z}
$$

has degree at most one. For nonzero $z$ outside the exceptional set
it satisfies the same image condition with cost $2cb$. Indeed use
the intersection of the subspace for $A(z)$ and the one on which
$A(0)=XT$.

Start with $A(z)=D_i(z)X_z=(D_i+zE_i)(X-zY)$ and
[repeat this step](MMField/PencilPeel.lean). Writing the third
coefficient with the opposite sign gives
[five comparisons](MMField/PencilCoefficients.lean)

$$
\begin{aligned}
D_i X &\simeq_1 XT_i,\\
-D_iY+E_iX+GT_i &\simeq_2 XU_i,\\
E_iY &\simeq_4 FT_i+GU_i+XL_i,\\
FU_i-GL_i &\simeq_8 XR_i,\\
-FL_i+GR_i &\simeq_{16} XS_i .
\end{aligned}
$$

When $D_i Xx\in XM$, applying $W_iD_i$ to $Gx+Xy$ recovers $x$.
This leaves $y$ uniquely determined by injectivity of $X$. Hence
$GM+XM$ has dimension at least $2m-b$ in $\ker W$ and codimension
at most $\Delta+b\le2b$. Since $WF=0$, choose endomorphisms $V,A$
of $M$ with $F\simeq_2 GV+XA$. Here $V$ is an operator, and the
space from Section 7.2 is no longer used.

In the fourth comparison, split $FU_i$ and recover both coefficients.
The cost is $8+2+1+1=12$ in units of $b$. Thus $L_i\simeq_{12}VU_i$
and $R_i\simeq_{12}AU_i$ on the same subspace. The last comparison
similarly recovers $R_i\simeq_{20} VL_i$. Combining them gives
$AU_i\simeq_{32}V^2U_i$.

### 7.5. Commutators and cancellation

Define the [new corrections](MMField/PencilFrame.lean) by

$$
P_i=D_iY-YT_i,\qquad P_0=EX-XV,\qquad H'=Y+XV,\qquad
Z=Y+EX=H'+P_0 .
$$

In Lean $P_0$ is called `Q`. We have $WP_0=\iota_0$ and
$W_jP_i=\delta_{ij}I$ for positive $i,j$. The first two comparisons
above give $C_i X\simeq_3 P_i+XU_i$. For the action on $Z$, expand
$C_iY+EC_iX$, use the third comparison and substitute $L_i=VU_i$
on the indicated subspace. The result is $C_iZ\simeq_{19}H'U_i$.

Write $B_i=[T_i,V]$ and $B'_i=[T_i,A]+[V,U_i]$, with
$[S,T]=ST-TS$. Direct expansion gives

$$
\begin{aligned}
D_jP_0 &\simeq_2 P_0T_j-XB_j,\\
EP_i &\simeq_6 P_iV+GB_i+X[T_i,A],\\
C_iP_0 &\simeq_{12} P_0U_i+GB_i+XB'_i .
\end{aligned}
$$

For the second identity use $EP_i=D_iF-FT_i$ and
$D_iG\simeq_1 GT_i+P_i$. For the third commute $E$ with $C_i$ in
$C_iEX-C_iXV$.

[Read the equality](MMField/PencilCommute.lean)
$D_jC_iP_0=C_iD_jP_0$ in row $j\ne i$, with $j$ positive. On the left
only $D_jGB_i$ contributes to that row, giving $B_i$. On the right
the positive row of $C_iP_0$ is zero and $W_j C_i X$ vanishes on the
chosen subspace. Thus $B_i\simeq_{32}0$. It follows that
$D_jP_0\simeq_{34}P_0T_j$ and
$C_iP_0\simeq_{44}P_0U_i+XB'_i$. Reading the same equality in row
zero now gives $[T_j,U_i]\simeq_{156}0$ for every $j$ including $i$.

Commute $D_j,C_i$ on $X$ and then on $Z$. In the second calculation
use $D_j Z\simeq_1 ZT_j+P_j$ and $D_j H'\simeq_{33} H'T_j+P_j$.
This proves

$$
D_jP_i\simeq_{164} P_iT_j,\qquad
C_iP_j\simeq_{228} P_jU_i .
$$

We can now [cancel](MMField/PencilCancel.lean) $U_i$ on the right.
On a subspace of codimension at most $(3+228)b$, any $x$ in
$\ker U_i$ satisfies $P_i x=C_i Xx$ and $C_iP_i x=0$. Since $C_i$
is diagonal, $\operatorname{im} C_i\cap\ker C_i=0$. Therefore
$P_i x=0$, which implies $x=0$ by applying $W_i$. Intersecting
this subspace with the one for $SU_i\simeq_c TU_i$ and taking its
image under $U_i$ proves $S\simeq_{c+231}T$.

In particular $A\simeq_{263}V^2$. Thus $[T_i,A]\simeq_{590}0$ and
$EP_i\simeq_{628}P_iV$. Commuting $E,C_i$ on $P_i$ and applying $W_i$
gives $[V,U_i]\simeq_{1712}0$. Consequently

$$
C_iP_0\simeq_{2346}P_0U_i,\qquad
C_iH'\simeq_{2365}(H'-P_0)U_i,\qquad
EH'\simeq_{265}H'V.
$$

Finally commute $E,C_i$ on $H'$ and cancel $U_i$ once. This gives
$EP_0\simeq_{7203} P_0 V$ with cost $2(2365+265)+1712+231=7203$.

### 7.6. Applying the dimension inequality

Use $P_0$ as the injective map in Section 5.1 and $(X,H')$ as the
middle component, repeating each diagonal on both copies. Each of the
$2p-1$ directions has an operator on $M$ and a pair of corrections.
The [table](MMField/PencilTable.lean) lists the corrections to subtract
after applying the diagonal to $(X,H')$.

| Diagonal | Operator | Correction to $X$ | Correction to $H'$ |
| --- | --- | --- | --- |
| $D_i$ | $T_i$ | $0$ | $P_i$ |
| $C_i$ | $U_i$ | $P_i$ | $-P_0U_i$ |
| $E$ | $V$ | $P_0$ | $0$ |

The corrections are jointly injective. For a zero sum of pairs, read
the positive rows of the first component to recover every input to
a $C_i$ correction. Row zero then recovers the input to the $E$
correction. The positive rows of the second component recover every
remaining input.

For each diagonal the cost on $P_0$ is at most $7203b$ and that on the
two middle components at most $3000b$. Acting in both orders on $P_0$
and using its injectivity bounds the cost of commuting any two operators
on $M$ by $4\cdot7203b$. This handles the composite $P_0 U_i$ in the
table. Each pair of corrections intertwines with any given direction
at cost at most $(628+7203+28812)b\le37000b$. The error for one
direction has rank at most $50000(2p)b$. With $h=2p-1$, the dimension
inequality of Section 5.1 [gives](MMField/PencilGrowth.lean)

$$
r<(n+1)^{2p-1}\quad\Longrightarrow\quad
m\le50000(2p)^4 n b .
$$

Use $n=\lfloor2m^{1/(2p-1)}\rfloor$ as in Section 5. Substituting
$b$ from Section 7.1 gives the [explicit powers](MMField/SharpPower.lean)

$$
R_K(p,2,m)-(p+2)m\ge
\begin{cases}
m^{6/7}/10^{15} & p=4,\\
m^{1-1/(2p-1)}/(200000(2p)^4) & p\ge5 .
\end{cases}
$$

### 7.7. Uniform estimates and changing fields

For all $p,q\ge2$ with $p+q\ge6$, put $\gamma=1-1/(pq-1)$.
Combining Section 5 and Section 7.6, allowing the two dimensions
to be interchanged, gives

$$
r<(n+1)^{pq-1}\quad\Longrightarrow\quad
m\le 2\cdot10^9(pq)^6n\Delta .
$$

The same choice of $n$ gives $m^\gamma\le 4\cdot10^9(pq)^6\Delta$.
Add $\theta m\le14\Delta$ from Section 4, use $4\cdot10^9+14\le40^6$,
and apply the upper bound of Section 3 with the smaller of $p,q$
as the inner dimension.
The [two-sided estimate](MMField/SharpPower.lean) is

$$
\frac{m^\gamma+\theta m}{(40pq)^6}
\le\Delta\le\min(p,q)(pq-1)(m^\gamma+\theta m).
$$

Deletion transfers the lower bound $m^{6/7}/10^{15}$ at $(4,2)$
to every admissible pair except $(3,3)$ up to symmetry. At $(3,3)$
Section 5 gives the stronger lower bound $m^{7/8}/(144\cdot9^6)$.
The exponent $6/7$ is [best possible uniformly](MMField/BestExponent.lean).
Indeed at $(4,2)$ over the rationals the upper bound is $14m^{6/7}$,
so even an eventual lower bound with any larger exponent and a fixed
positive coefficient is impossible.

For fixed $p,q$ and [arbitrary fields](MMField/ChangingFields.lean)
$K_m$ varying with $m$, let $\theta_m$ have the same meaning as
$\theta$ and put $\Delta_m=R_{K_m}(p,q,m)-(p+q)m$. Replacing the sum
of the two terms by their maximum loses at most a factor of two.
Taking logarithms therefore gives

$$
\frac{\log\Delta_m}{\log m}
-\frac{\log\max(m^\gamma,\theta_m m)}{\log m}\longrightarrow0 .
$$

If the fields are finite and $\log |K_m|/\log m\to a$, the exponent
is $\max(\gamma,1-a)$. For infinite fields it is $\gamma$. In that
case the two-sided bound places $\Delta_m/m^\gamma$ between positive
constants. Its convergence even for a fixed infinite field remains open.
