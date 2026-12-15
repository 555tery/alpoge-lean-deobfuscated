# Dividing at a point and changing its representative

Two inputs at the end of the [local estimate](../../Integration/LocalEstimate.lean) use the same translation. In [P.M48219](Division.lean) the translation moves a point to the origin to divide by a polynomial. In [P.M13441](Transfer.lean) the question is how much of the point the vanishing condition can see.

## Translation and the two cutoffs

Write $T_y Q$ for [translation by a Witt point](Translation.lean). Its coefficient at a multi-index $a$ is the value of the Witt derivative $D_a Q$ at $y$. So the condition

$$
T_y Q \text{ has only weights } > x
$$

says exactly that $D_a Q(y)=0$ for every $a$ of weight **at most** $x$. See [the support criterion](TranslationWeights.lean). In particular the derivative at the cutoff must vanish too.

In slot $l$, the degree of a monomial with exponents $a$ is $\sum_j a(l,j)p^j$. Each Witt coordinate at level $j$ contributes $p^j$ per copy. Ordinary total degree can increase under Witt addition.

Every monomial after translation comes from one whose degree in each slot was at least as large in this weighted sense. The two degrees agree in every slot where the shift vanishes. We use two consequences.

* For nonnegative weights, translating a polynomial of weight at most $x$ preserves that upper bound.
* If the shift vanishes in every slot of nonzero weight, it preserves the lower bound as well. It can still change the polynomial in the remaining slots.

## A finite inverse

Let $F'=T_y F$, $G'=T_y G$ and $c=F(y)\ne 0$. The polynomial $u=1-c^{-1}F'$ has zero constant coefficient. With all slots weighted by one and $n$ an upper bound on their depths, every nonconstant monomial has weight at least $\delta=1/p^n>0$.

Choose a natural number $k>x/\delta$ and form

$$
B=c^{-1}(1+u+\cdots+u^{k-1})G'.
$$

The geometric sum over $0\le i<k$ is empty for $k=0$. We have $F' B=(1-u^k)G'$. Split $B=H'+R$ at weight $x$, keeping equality in $H'$. Then

$$
G'-F'H'=u^kG'+RF'.
$$

The first term has weight at least $k\delta>x$. The second is strictly above $x$ because $R$ is, and multiplying by $F'$ cannot lower its weight. Undo the translation on $H'$ to recover the required quotient $H$. Its weight is still at most $x$.

For example, take one slot of depth one and work at zero. Its only variable $X$ has weight one. With $F=1-X$, $G=1$ and $x=2$, the retained quotient is $1+X+X^2$. The error is $X^3$. Discarding the term $X^2$ as well would leave an error of weight exactly two, which fails the strict bound.

## How much of the center matters?

Over a coefficient ring of characteristic $p$, the first $d$ Witt components of the integer $p^d$ are zero. Therefore $y_l\equiv y'_l\pmod{p^{d_l}}$ gives the same truncated coordinate in slot $l$ of depth $d_l$. For an indicator weight on $T$, it suffices to know this for $l\in T$. Differences outside $T$ do not affect the lower bound. [P.M81580](Congruence.lean) also allows enlarging $T$ after the center changes.

Finally [the two interpretations](Constraints.lean) use $N'=(1-e)N$. On a point constraint the rescaled threshold is $((1-e)\theta-e+e)N=\theta N'$. On a weight constraint it is $((1-e)\gamma+e-e)N=\gamma N'$. The polynomial already belongs to the space of weight strictly below $N'$ in either case.

The [transfer proof](Transfer.lean) follows the tree of constraints. A join of constraints gives an intersection of polynomial subspaces, so both child conditions are needed. A meet gives a sum, so it suffices to map each summand into the target. The [integration proof](../../Integration/LocalArithmetic.lean) checks both interpretations on the original tree.
