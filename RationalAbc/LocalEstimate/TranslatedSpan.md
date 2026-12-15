# Why common vanishing gives a span

The local argument has a hypothesis about polynomials and needs a conclusion about representatives of points. The passage between them is finite-dimensional duality. This is the step [P.M30284](TranslatedSpan.lean) supplies to the [local estimate](../../Integration/LocalEstimate.lean).

## Two weights on the same monomial

For level $j$ in a slot of depth $d$, the ordinary variable weight is $p^{j+1}/p^d$. The [dual variable weight](Duality.lean) is $1/p^j$. At depth two the ordinary weights are $(1/p,1)$ and the dual weights are $(1,1/p)$. Both kinds of weights add across factors of a monomial.

Let $V$ be the space of polynomials of ordinary weight **strictly below** $N$. Every exponent of a monomial in $V$ is bounded because the ordinary variable weights are positive. There are finitely many variables, so [the truncated space is finite-dimensional](Annihilators.lean).

Fix $0<N\le p$. The [duality hypotheses](Duality.lean) give a map $\pi_N$ from polynomials to $V^*$ and a polynomial $E(w)$ for each integer point $w$. The kernel of $\pi_N$ consists of the terms of dual weight **at least** $N$. In particular, the two cutoffs assign equality to the kernel side.

## Test against a polynomial in the coannihilator

Fix a set of slots $T$, a threshold $x$ and a list of points. For each listed $w$, let $A_w$ consist of the polynomials in $V$ whose translates at $w$ have $T$-weight strictly above $x$. Let $B$ consist of polynomials of dual $T$-weight at most $x$.

The point law identifies $\pi_N(E(w)B)$ with $A_w^\perp$. Put $S=\sum_w E(w)B$. A vector $v$ in the coannihilator of $\pi_N(S)$ therefore belongs to every $A_w$. The common vanishing hypothesis says that $v(z)=0$ at the target point $z$.

To test $E(z)$ itself, use all slots and threshold zero. The multiplier $1$ has dual weight zero. The [translation criterion](TranslationWeights.lean) reduces to evaluation at $z$ because only the constant monomial has ordinary weight zero. Hence $\pi_N(E(z))$ kills $v$.

The double annihilator now gives $\pi_N(E(z))\in\pi_N(S)$. Choose $s\in S$ with the same image. The difference $E(z)-s$ belongs to the kernel, proving

$$
E(z)\in S+\{g:\text{every term of }g\text{ has dual weight at least }N\}.
$$

## What the next step needs

The [pairing lemmas](Pairing.lean) apply the point law and its weight analogue to the two kinds of [constraints](Constraints.lean). A further [cancellation lemma](DualWeights.lean) shows that if $u$ has constant coefficient one and $ug$ is in the kernel, then so is $g$. Indeed, a term of $g$ of least weight below $N$ would survive multiplication by $u$. Every other contribution to that coefficient would require a still lighter term of $g$.

These conclusions use the supplied duality laws. Constructing the maps and proving those laws is a separate step in project 11.
