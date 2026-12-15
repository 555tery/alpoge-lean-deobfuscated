# Why the low-weight projections vanish

The [local estimate](../../Integration/LocalEstimate.lean) uses a lift between two lattices of subspaces. It needs a bound on the distortion of length and a result about which coefficients can survive. These use different features of the lift.

## Length on an interval

Write $B$ and $M$ for the bottom and top of the interval under consideration. Write $L$ for the lift and $d,d'$ for the two lengths. On that interval,

$$
d'(L(S))=d(S)-d(B)+r_S,\qquad 0\le r_S\le\eta.
$$

Relative length is $d(S)-d(S\cap S')$. The lift preserves the relevant intersections, so the change in relative length is $r_S-r_{S\cap S'}$. Its absolute value is at most $\eta$.

For the join, the lift only gives $L(S)+L(S')\subseteq L(S+S')$. The modular identity for length in both lattices gives the difference in lengths as

$$
r_{S+S'}+r_{S\cap S'}-r_S-r_{S'}\le 2\eta.
$$

[The length proof](LiftLength.lean) also handles nested subspaces below the ceiling when they need not contain $B$. In that case it keeps the intersection with $B$ in the formula.

## Encode all projections in one polynomial

Fix a vector $v$ and a linear functional $f$. The coefficient of $X^a$ in $g_v$ is $f(\rho_a v)$, where $\rho_a$ is the operator picking out coefficient $a$. Only finitely many operators are nonzero.

The [coefficient law](CoefficientPolynomial.lean) for a variable shifts $a$ by one. Polynomial induction gives

$$
g_{\varphi v}-\varphi g_v\quad\text{has dual weight at least }N'
$$

whenever the projection laws hold through $N'$. Thus $\pi_{N'}(g_{\varphi v})=\pi_{N'}(\varphi g_v)$ for the [duality map](TranslatedSpan.md). Here $N'=(1-e)N$.

## Pair a vector with a polynomial

The [constraint induction](PairConstraints.lean) shows that the pairing vanishes. At a point constraint the error space maps to the kernel, and the remaining vector contributes a multiple of the point representative. At a weight constraint the support splits into the annihilator for the weight cut and the kernel.

* At a join, the lifted vector is a sum and the polynomial satisfies both conditions. Split the vector.
* At a meet, the vector satisfies both conditions and the polynomial is a sum. Split the polynomial. Each summand is still below the common cutoff.

## Test every coefficient below the cutoff

The hypothesis on $U$ bounds the dual weight of $g_v$ by $2eN$ for $v\in U$. The cover of the truncated polynomial space splits each test polynomial into a term from the tree and a term vanishing to the required order at $z$. The tree argument kills the first term after applying the point operator. The point law kills the second. Therefore $E(z)g_v$ lies in the kernel.

Since $E(z)$ has constant coefficient one, [cancellation](DualWeights.lean) puts $g_v$ itself in the kernel. For each $a$ of dual weight strictly below $N'$, this gives $f(\rho_a v)=0$ for every $f$. Linear functionals separate vectors, so $\rho_a v=0$.

The [standalone theorem](LowWeightProjection.lean) takes the degree and linearity laws as hypotheses. [The integration proof](../../Integration/LowWeightProjection.lean) obtains them from the original projections. It also checks that the original constraint tree gives the same subspaces after forgetting the extra structure.
