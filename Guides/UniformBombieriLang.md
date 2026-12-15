# Uniform Bombieri–Lang, one cover and three consequences

The key object is a cover of the points by irreducible sets that admit no nontrivial general-type quotient in the sense below. Once you know this cover, you can multiply equations to prove non-density or show that each piece contains at most one point. The two deductions need different hypotheses.

The [project-04 reading edition](../EntryPoints/project-04/UniformBombieriLang.lean#L37-L59) follows `Statements.UniformBombieriLangProved 4–22`. Eleven definition comparisons are reflexive. The final `w823025.w765667` uses a second reflexive equality with a conjunction of three theorem types. In `P.M99965 4–6` the three proofs are projections of `v566686` in `P.M84170 6–7`. This is a source walkthrough of the Alpöge–Anonymous–Claude release. The checks here concern file hashes and locations. They do not independently verify the mathematical inputs or rebuild Lean.

For a first pass, read [the statement](#what-is-uniform) and then [the short deductions](#the-short-deductions-worth-reading-first). Each deduction starts from the same cover.

| Question | Where the proof answers it |
| --- | --- |
| How does one cover give both non-density and a point count? | Compare [the generic points](#which-generic-point-does-each-argument-use), then follow [the product of equations](#one-polynomial-for-the-whole-cover) and [the one-point argument](#why-each-piece-contributes-at-most-one-point). |
| Where does the cover come from? | Start with [the height estimate](#how-regular-ratios-bound-the-height-of-a-specialization). Follow [the obstruction on a fibre power](#how-the-lattice-model-gives-the-obstruction-on-a-fibre-power) to [a separator for one point](#from-an-obstruction-on-a-fibre-power-to-a-single-point-separator). |
| How does the proof control the field of definition? | Look at [coefficient replacement](#how-coefficient-replacement-bounds-the-relation-degree-from-below), [independent field copies](#why-independent-copies-give-the-universal-relation-inclusion) and [descent to the original field](#descending-the-component-and-image-bounds-to-the-original-field). |
| Why can the same bound work for every input of a given size? | Follow [the recursive cut](#how-the-recursive-cut-controls-both-the-number-and-the-degree), [the component bound](#bounding-irreducible-components-via-universal-equations) and [the final estimate](#the-final-common-ackermann-bound). |

## What is uniform?

Read `Statements.UniformBombieriLang 66–74, 86–100`. Fix an algebraically closed field $k$ of characteristic zero and $N\le\sigma$. Choose a set $t\subseteq k$ algebraically independent over $\mathbb Q$ and put $\Omega=\mathbb Q(t)$. Take an intermediate field $K$ between $\Omega$ and $k$ with module rank at most $\sigma$ over $\Omega$. There is no finite size requirement on $t$.

The affine set $X\subseteq k^N$ is the common zero set of a family of polynomials over $k$ of total degrees at most $\sigma$. The family need not be finite. No coefficient height or field discriminant occurs in the final bound. Write $X(K)$ for the points of $X$ with every coordinate in $K$, even if the chosen equations have coefficients outside $K$. Every clause uses the same bound

$$
B=\operatorname{ack}(23,\sigma+1).
$$

- **Uniform.** If `Dominates e X` holds for some $e$, there is a polynomial over $k$ of degree at most $B$ vanishing on $X(K)$ and nonzero at some point of $X$. The witness $e$ may be arbitrarily large.
- **Lang.** Without the dominance assumption, $X(K)$ is covered by at most $B$ irreducible closed subsets $Z$ of $X$. Each is cut out in the ambient space in degree at most $B$, and none satisfies `Dominates e Z` for any $e$. The cover need only contain $X(K)$.
- **Count.** Suppose for every extension $L/k$ and every $\xi\in L^N$ satisfying every polynomial equation over $k$ that holds throughout $X$, the field $k(\xi)$ is of general type over $k$. Then $|X(K)|\le B$.

There is a crucial difference between the generic points in the first clause and the tuples in the third. For `Dominates e X`, the polynomials vanishing at $\xi$ must be **exactly** those vanishing on $X$. There must be $e$ numerators $a_i$ and one denominator $b$, all of degrees at most $e$, for which $W=k(a_i(\xi)/b(\xi):i<e)$ is of general type and strictly larger than the bottom intermediate field. This last test also rules out $b(\xi)=0$, since Lean's division by zero would give only zeros. For `Count` the implication goes one way. It applies to the generic point of every irreducible piece contained in $X$.

The definitions in `Statements.UniformBombieriLang 19–23, 42–48` explain the geometric language. Irreducibility requires relative closedness, nonemptiness and the test that a product vanishing everywhere forces one factor to vanish everywhere. General type requires a finitely generated field extension with a transcendence basis $z_i$, derivations $D_i$ satisfying $D_i(z_j)=\delta_{ij}$, an integer $m>0$ and $g\ne0$. Each of $g,gz_i$ must be regular in the following sense. In every discrete valuation ring $O$ of the field containing the base, the element must be expressible as $a\det(D_i(u_j))^m$ for $a,u_j\in O$.

## How regular ratios bound the height of a specialization

This step is [P.M29257 8–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29257.lean#L8-L53), with reading module [ExceptionalOrBoundedSpecialization](../Edition/P/UniformPoints/E/ExceptionalOrBoundedSpecialization.lean#L14-L59). The first theorem (`w338592`) uses a monotone function $G$ and the projective level estimate of P.M93700. Its inputs include a tuple $x$ of length $M\le g$ generating a general-type field $K/\mathbb Q$, a selected transcendence basis $x\circ T$ of length $n$, and a size-$g$ algebraic relation for every coordinate. Here the integer polynomial has total degree at most $g$ and the sum of the absolute values of its coefficients is at most $2^g$. The specialized tuple $y$ lies in a number field $F$ with degree and absolute discriminant at most $g$. The kernel inclusion $I(x)\subseteq I(y)$ allows $y$ to satisfy additional equations.

**Regular ratios and the projective site (lines 13–27).** The map $T$ is injective because $x\circ T$ is algebraically independent, so $n\le M\le g$. The hypothesis $2^{2^{g+12}}\le m$ therefore gives $2^{2^{n+12}}\le m$ and $m>0$. The call to `exists_regular_independent_ratios` (P.M68881, original `w229921`) gives derivations $D_i$ dual to the chosen transcendence basis, and nonzero regular elements $f_0,\ldots,f_n$ whose ratios $f_i/f_0$ for $1\le i\le n$ are algebraically independent. The next call (original `w257994`) packages these derivations as a basis of the derivation space, with the same values $D_i$.

The site has projective coordinates $(1,x_0,\ldots,x_{M-1})$, with the selected indices shifted by one. This preserves field generation and the chosen transcendence basis. Put $q=m+g+1$. The original coordinates have algebraic relations of size at most $g\le q$, and the added coordinate $1$ has the relation $X_{\mathrm{none}}-1$ of size one. Thus the entire site satisfies the size-$q$ predicate. In particular, the proof does not suppose that $x$ has bounded arithmetic height.

**The local condition (lines 28–36).** For each valuation appearing in the projective estimate, the proof obtains the discrete-valuation condition from the supplied adapted-basis input, using the residue tuple of length $n-1$ and finite generation of $K$. The auxiliary regularity lemma `exists_unit_coords_regular_quotient` (P.M68881, original `w674872`) then supplies coordinates $u_j$ of valuation one and

$$
J_D(u)=\det\bigl(D_r(u_j)/u_j\bigr)_{1\le r,j\le n}\ne0,
\qquad f_i/J_D(u)^m\in O.
$$

Here $O$ is the valuation subring, with multiplicative valuation. In that lemma, the original regular expression is $f_i=a\det(D_r(v_j))_{1\le r,j\le n}^{\,m}$ with $a,v_j\in O$. A coordinate of valuation strictly less than one is replaced by $1+v_j$. A unit coordinate is unchanged. Derivatives remain unchanged, and all resulting coordinates have valuation one. Hence replacing ordinary by logarithmic derivatives does not change the determinant's valuation. Nonvanishing follows from $f_i\ne0$ and $m>0$. The quotient has the valuation of $a$ and belongs to $O$. Back in P.M29257 the determinant of the site's matrix equals $J_D(u)$ by transpose invariance of the determinant and equality of the two derivation families. With the constant form $1$ and exponent zero, this is precisely the local domination condition used by the projective estimate.

**Specialization and elimination of the counting term (lines 37–45).** Apply the projective level estimate with size parameter $q$, one form $B_0=1$, exponent $e_0=0$, and specialized coordinates $(1,y)$. The nonzero-form condition holds because the constant form evaluates to one. The counting term vanishes. At each place, a witness for the constant equation would have to satisfy an impossible condition at index zero. The finite sum over that empty proposition vanishes.

For an integer polynomial in the extended coordinates, substitute $1$ for its first variable to obtain a polynomial over $\mathbb Q$ in the remaining coordinates. The evaluation identity of P.M68881 (original `w754557`) identifies its evaluation with evaluation of the extended polynomial. The kernel inclusion $I(x)\subseteq I(y)$ then transfers any vanishing relation on $(1,x)$ to $(1,y)$. This proves the specialization condition without requiring equality of the kernels.

**The two branches (lines 46–50).** The exceptional branch yields an integer polynomial relation on $y\circ T$ with size parameter $G(q)$. By monotonicity of $G$ and $g+1\ge1$, this is at most the final parameter $G(q+g)(g+1)$. The nonexceptional branch, after removing the counting term, gives the projective height bound

$$
h(1,y)\le G(q+[F:\mathbb Q])\bigl(1+\log|\operatorname{disc}(F)|\bigr).
$$

Each coordinate height $h(y_i)$ is bounded by $h(1,y)$ using the projection to $(y_i,1)$. Since $[F:\mathbb Q]\le g$, $|\operatorname{disc}(F)|\le g$ and $\log r\le r$ for $r\ge0$ in the source's real-log convention, the result is

$$
h(y_i)\le G(m+(g+1)+g)(g+1).
$$

The second theorem (original `w864067`, lines 51–53) takes $m=2^{2^{g+12}}$ and $G(v)=\operatorname{ack}(19,v+5)$, the precise function in the recursive projective level estimate. The resulting alternative uses

$$
C(g)=\operatorname{ack}\bigl(19,2^{2^{g+12}}+(g+1)+g+5\bigr)(g+1).
$$

The final `bound` lemma of P.M68881 proves $C(g)\le\operatorname{ackIterate}(19,100,g)$ by the indexed `Control` arithmetic. This is the growth requirement of `ExceptionalOrBoundedHeight` (P.M16746 26–28). The inputs for regular ratio generation, adapted valuation bases and the recursive projective estimate come from earlier parts of the published proof.


### Choosing a common regular denominator

The height argument needs a transcendence basis of regular ratios with one common denominator. The proof chooses this basis in [P.M68881 88–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L88-L126) (original `w229921`, reading [exists_regular_independent_ratios](../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L93-L131)). Its ratio-generation input is the predicate `w380666` of [P.M45545 12–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45545.lean#L12-L17), [generalTypeRatiosGenerate](../Edition/P/UniformPoints/D/DeterminantControlledRatioFields.lean#L18-L23). It requires finite generation, characteristic zero, relative algebraic closedness of the base, a transcendence basis and dual derivations. It says that, for a general-type extension and $m\ge 2^{2^{n+12}}$, the field generated by all ratios of regular elements of order $m$ is the whole extension.

**Change the base (lines 91–104).** Set $\Omega$ to the relative algebraic closure of $k$ in $K$. The original basis $z$ remains a transcendence basis over $\Omega$. The source supplies finite generation over $\Omega$, relative algebraic closedness, and general type over $\Omega$ by the base-change input. The dual-derivation input supplies derivations $D_i$ over $\Omega$ with $D_i(z_j)=\delta_{ij}$. The ratio-generation predicate is now applicable. To descend regularity to $k$, take a discrete valuation ring $O$ containing $k$. Every element of $\Omega$ is integral over $O$ because it is algebraic over $k$. Integral closedness of $O$ puts that element in $O$. Thus the same local regularity witnesses work for the restricted derivations over $k$.

**Find a nonzero regular element (lines 105–114).** If $n=0$, the element $1$ is regular using the determinant of the empty matrix. If $n>0$ and every regular element were zero, all the generating ratios would vanish. The generated intermediate field would be the bottom field $\Omega$, contradicting the transcendence of $z_0$ over $\Omega$. Choose a nonzero regular element $g$.

**Use one denominator (lines 115–126).** Write $S=\{a\in K:ag\text{ is regular of order }m\}$, with regularity still taken for the derivations over $\Omega$. For every ratio $u/v$ of regular elements, the source rewrites it as

$$
\frac{u}{v}=\frac{u/g}{v/g}.
$$

Both $u/g$ and $v/g$ belong to $S$ since $g\ne0$. The identity also holds when $v=0$, since division by zero in Lean gives zero. This establishes $\Omega(S)=K$ by the preceding ratio-generation result. The algebra generated by $S$ therefore has $K$ algebraic over it, and the source chooses a transcendence basis contained in $S$. Its cardinality equals that of the original basis $z$, so it can be indexed as $(a_i)_{i<n}$. Define $f_0=g$ and $f_{i+1}=a_i g$. Each element is nonzero (basis elements are nonzero), and each is regular of order $m$. Apply the regularity descent above. Finally $f_{i+1}/f_0=a_i$, so the ratios are algebraically independent over $\Omega$ and hence over $k$.

The conclusion keeps the original transcendence basis $z$ for the duality condition on the derivations. The new independent ratios may differ from those coordinates. This is exactly the tuple of regular elements used in P.M29257. The proof uses the ratio-generation theorem and the two earlier inputs rather than deriving the generation bound anew.

### From unit polynomial evaluations to adapted bases

The valuation condition used in the height argument is obtained by [P.M68881 13–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L13-L47) (original `w982965`, reading `adapted_of_unit_polynomial_evaluations`) and [67–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L67-L73) (original `w331963`). Let $K/k$ be a field extension with a transcendence basis $z$ of size $n$, and let $O$ be a valuation subring of $K$ with multiplicative valuation $v$. Suppose $w$ is a tuple of length $r$ with $n\le r+1$, and that

$$
v(P(w))=1\qquad(0\ne P\in k[X_1,\ldots,X_r]).
$$

The first lemma takes a nonzero $\pi\in K$ with $v(\pi)<1$. It proves that the tuple $(\pi,w)$ is a transcendence basis adapted to $O$, with distinguished index `none`. The definition [P.M32657 22–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L22-L23) (original `w220459`) requires valuation strictly less than one at that index and valuation one for every nonzero polynomial not involving it. It does not require $\pi$ to be a uniformizer.

First, $w$ is algebraically independent. A nonzero polynomial relation would force $v(P(w))=0$, contradicting the hypothesis $v(P(w))=1$ (lines 16–20). Every element of the algebra $A=k[w]$ is a polynomial evaluation. Thus $A\subseteq O$ and each nonzero element of $A$ has valuation one. Suppose $\pi$ were algebraic over $A$. The lemma used in lines 22–23 supplies $c\in A\setminus\{0\}$ and $t\in A[\pi]$ with $c=\pi t$ in $K$. The proof verifies $A[\pi]\subseteq O$ by induction over the adjoining operations, using $v(\pi)<1$ and the polynomial representation of elements of $A$ (lines 24–35). Consequently

$$
1=v(c)=v(\pi)v(t)\le v(\pi)<1,
$$

a contradiction. Therefore $\pi$ is transcendental over $A$. The algebraicity witness in line 22 need not be an integrality witness. The option-indexed tuple is now algebraically independent and, since $n\le r+1$, is a transcendence basis. To verify the remaining adaptedness condition, a polynomial avoiding `none` is renamed from the variables indexed by $\operatorname{Fin}(r)$. The polynomial before renaming is nonzero, and renaming preserves its evaluation (lines 40–47).

For the second lemma assume in addition characteristic zero, finite generation of $K/k$, and $O\ne K$. Choose $a\notin O$. It is nonzero and $v(a)>1$, so $\pi=a^{-1}$ has $v(\pi)<1$. Apply the preceding lemma and then the earlier adapted-basis input [P.M32657 44–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L44-L47) (original `w866873`). Its first conclusion, `RelativeDerivation k O`, says that $O$ is a discrete valuation ring containing the image of $k$. This is how P.M29257 obtains the valuation condition before using the unit-coordinate regular quotient. The earlier theorem thus supplies discreteness even though the initial valuation subring was arbitrary.

### Packaging the dual derivations as a basis

The other auxiliary step is [P.M68881 74–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68881.lean#L74-L86) (original `w257994`, reading `exists_basis_eq_derivations`). Assume characteristic zero. The frame hypothesis [P.M32657 11–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L11-L14) supplies finite generation, the transcendence basis $z$ and dual derivations $D_i(z_j)=\delta_{ij}$. To prove linear independence over $K$, evaluate a relation $\sum_i c_iD_i=0$ at $z_j$, giving $c_j=0$. To prove spanning, apply the earlier derivation expansion (`v113546`) with the identity algebra map. For any $k$-derivation $\delta:K\to K$ and every $a\in K$,

$$
\delta(a)=\sum_i\delta(z_i)D_i(a).
$$

The source first checks evaluation of a finite sum of scaled derivations by induction on the finite set (lines 76–79), then uses the expansion and extensionality of derivations to identify $\delta$ with $\sum_i\delta(z_i)D_i$. The basis constructed from independence and spanning has $D_i$ as its $i$th basis vector. These equalities are needed when the projective height estimate uses the determinant in its chosen derivation basis. See [the reading lemmas](../Edition/P/UniformPoints/R/RegularRatiosAndEffectiveHeightTools.lean#L18-L91).

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $g$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

### How the height input reaches the three conclusions

The intermediate assembly in [P.M93940 20–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L34) is a chain of applications of earlier theorems. Its single explicit height input in the final declaration is `w085426 : v805736`, the alternative of [P.M16746 26–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L26-L28) (reading name `ExceptionalOrBoundedHeight`). The table traces how this height alternative enters the final point count. It lists direct calls within P.M93940 only.

| Original declaration (line) | Reading name | Direct dependencies within P.M93940 |
| --- | --- | --- |
| `w969305` (20) | `lattice_model_of_height_bound` | height input |
| `w682375` (21) | `eventually_uniform_of_local_bounds` | none |
| `w226404` (22) | `general_type_specialization` | none |
| `w739165` (23) | `dominance_of_parameter_relations` | `w226404` |
| `w714944` (24) | `connected_projection_consequence` | none |
| `w188317` (25) | `good_reduction_bound` | none |
| `w421287` (26) | `bounded_subfield_presentation` | `w714944`, `w188317` |
| `w299770` (27) | `opposite_bracket_centralizes_negative` | none |
| `w986313` (28) | `bounded_general_type_point_tuple` | `w421287`, `w299770` |
| `w638255` (29) | `point_bound_of_lattice_model` | `w986313`, `w421287`, `w969305` applied to the height input |
| `w897703` (30) | `dominated_chart_bound` | `w682375`, `w739165`, `w638255` applied to the height input |
| `w230295` (31) | `component_and_image_bounds` | none |
| `w043545` (32) | `period_representation_of_chart_bounds` | `w897703` applied to the height input, `w230295` |
| `w615590` (33) | `point_bound_of_period_representation` | `w043545` applied to the height input, `w230295` |
| `w056387` (34) | `uniform_lang_and_count_bounds` | `w615590` applied to the height input |

A row marked “none” uses results from earlier modules. The Lean result types explain the role of each step, which can be hard to see from the names alone.

Line 28 proves `GeneralTypeSubfieldOfFiberPower` (P.M16746 54–56): a bounded array in a fibre realizes the common relations of arrays in that fibre, and its coordinates together with the parameters generate a field containing a nontrivial general-type subfield. Line 29 uses that result, the bounded presentation of line 26 and the lattice-model result of line 20 to obtain `PolynomialObstructionOnFiberPower` (P.M16746 57–59). The resulting polynomial is nonzero on one array and vanishes on all arrays satisfying the rational specialization conditions. The height input first enters this part of the proof through line 20.

Line 30 then combines the generic-point principle, dominance transfer, and the obstruction to obtain the bounded separator for equations with coefficients in the field generated by independent parameters. Line 32 applies the recursive cover theorem to that separator and the component bound. Line 33 applies the finite-extension assembly to the resulting cover and the same component-and-image bound. Its result still takes the two general-type inputs required by P.M16746 67. Line 34 supplies those inputs explicitly (original `w287517` and `v440608`; reading names `ratio_generation_certificate` and `power2`). This completes the conjunction of the three conclusions.

See the [reading assembly](../Edition/P/UniformPoints/U/UniformLangAndCountingAssembly.lean#L25-L39).

### How the height dichotomy gives a polynomial on the model

The first arrow of the assembly is [P.M09286 9–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09286.lean#L9-L26), original `v663616`, reading name `shearedGrading`. The result is the predicate `LatticeModel` ([P.M16746 29–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L29-L30)). For a bounded tuple $w:\sigma\to K$ whose generated field over $\overline{\mathbb Q}$ is of general type and not the bottom intermediate field, it provides a polynomial $P$ over $\overline{\mathbb Q}$ outside the evaluation kernel of $w$. This polynomial vanishes at every tuple $y$ with coordinates in the designated exceptional field at $g$ and with evaluation kernel containing that of $w$. The size bound controls both total degree and coefficients.

Let $C$ be the function supplied by the height dichotomy. The exact choices at lines 10–13 are

$$
h=U(40,g+g),\qquad b=C(h)+h,\qquad B(g)=U(4,b).
$$

Here $U(i,s)$ is the iterated growth function in the proof. The proof constructs the bound on $B(g)$ using [P.M69354 59–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L59-L61), namely $U(i,s)\le\operatorname{ackIterate}(7,21i,s)$, and the given bound on $C$. The indexed `Control` composition and addition rules yield the required bound $\operatorname{ackIterate}(19,100^2,g)$, without requiring monotonicity of $C$.

There are three auxiliary results in [P.M73880 63–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73880.lean#L63-L118).

* Lines 63–89 (`v452872`, `transportModel`) give a general-type rational model $E/\mathbb Q$ generated by a tuple $x$, with selected transcendence basis $x\circ T$ and bounded algebraic descriptions at $h$. The basis has $n+1$ coordinates. Transcendence degree zero would force the original generated field to be the bottom field because $\overline{\mathbb Q}$ is algebraically closed. For $e:\operatorname{Fin}(|\sigma|)\simeq\sigma$, the tuple $w\circ e\circ T$ is algebraically independent over $\overline{\mathbb Q}$. If $\ker(\operatorname{ev}_w)\subseteq\ker(\operatorname{ev}_y)$ over $\overline{\mathbb Q}$ and $\phi\circ y'=y\circ e$, the model lemma gives the corresponding inclusion of the rational evaluation kernels for $x,y'$.
* Lines 91–110 (`v122109`, `one2`) construct a **single** polynomial outside the evaluation kernel of $w$ that vanishes whenever the selected coordinates of $y$ satisfy an exceptional relation at budget $b$, or the first selected coordinate satisfies the bounded-element predicate at $U(1,b)$. In the relation branch the proof maps the nonzero integer polynomial into $\overline{\mathbb Q}$. In the bounded-element branch it uses the linear polynomial $y(f(0))-X_0$, where $f=e\circ T$. Algebraic independence of $w\circ f$ ensures that renaming either relation to the full coordinate set cannot put it in the evaluation kernel of $w$. The bounded prime-ideal input supplies a common polynomial divisible by each such renamed relation. This explains why the polynomial can be chosen before the specialization $y$.
* Lines 112–118 (`w086941`, `binaryEquiv`) provide a number field $F$ and an embedding $\phi:F\to\overline{\mathbb Q}$ such that every element of the exceptional field at $g$ has a preimage under $\phi$. Both the degree and absolute discriminant of $F$ are at most $U(1,g)$. For $c\ge g$, an element of $F$ of logarithmic height at most $c$ maps to an element satisfying the bounded-element predicate at $U(1,c)$. The source uses the normalized height identity with the factor $1/[F:\mathbb Q]$.

Return now to P.M09286 14–26. The inequalities $g\le h$ and $U(1,g)\le h$ allow the height dichotomy to be applied to $x$ and the lifts $y'$ of the specialization. Its relation branch transports the exceptional relation through $\phi$ and enlarges the budget from $C(h)$ to $b$. Its height branch bounds every coordinate of $y'$, but the polynomial from `one2` needs only the coordinate $y'(T(0))$. The bounded-element result with $c=b$ therefore gives exactly the other branch of `one2`. Both branches imply that the already chosen $P$ vanishes at $y$ while $P(w)\ne0$. This is the arithmetic input used at P.M93940 20 and 29.

See the [reading assembly](../Edition/P/UniformPoints/L/LatticeModelAssembly.lean#L14-L31) and [rational model lemmas](../Edition/P/UniformPoints/R/RationalModelsAndExceptionalLoci.lean#L69-L124).

### Why the admissible specializations generate the same field

The connected-family input is [P.M72054 8–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72054.lean#L8-L46) (original `w764216`, reading [connected_family_arithmetic_of_inputs](../Edition/P/UniformPoints/C/ConnectedFamilyArithmeticAssembly.lean#L13-L51)). Its target is [P.M16746 38–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L38-L41). Let $k$ be algebraically closed of characteristic zero, $L/k$ a finitely generated extension and $Z$ a nonempty irreducible closed algebraic set. Each tuple $w(q)$, indexed by $\operatorname{Option}(\sigma)$, consists of ratios of linear combinations of a fixed family $\beta_l\in L$ with coefficients taken from $q\in Z$. The distinguished coordinate of the tuple is indexed by `none`. This coordinate is distinct from the denominator common to all ratios.

The admissible parameters are those with nonzero common denominator, nonzero specialization $R_q$ of the relation polynomial, algebraically independent coordinates $w(q)\circ\operatorname{some}$, and $\deg_{\mathrm{none}}R\le d_q$, where $d_q$ is the minimal polynomial degree of $w(q)_{\mathrm{none}}$ over the field generated by the remaining coordinates. The relation is required to vanish for every point of $Z$ with nonzero denominator. If the field generated at one admissible point $p$ is of general type, the conclusion is that every other admissible point generates that same subfield of $L$.

#### The tensor-specialization lemmas used by the connected-family argument

The tensor arguments underlying the assembly in P.M72054 distinguish
three operations: evaluation of polynomial parameters, extension of the
coefficient field, and taking ratios in a field after evaluating.
The following is the chain of auxiliary proofs in P.M84306 66–189.
Keep the independent-base-extension hypothesis supplied by P.M72054 11–12;
it is not a consequence of the fact that a parameter is generic.

**Evaluation and contraction.** In [P.M84306 65–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L65-L82),
let $P$ be a commutative $k$-algebra, $F,L,L'$ fields with the scalar
tower $k\to F\to L'$, and let $e:P\to F$ and $j:L\to L'$
be $k$-algebra homomorphisms.
Write $T=P\otimes_k L$ and $E_{e,j}:T\to L'$ for the algebra map
`w456816` (reading `tensorEval2`).
The lift of the two commuting algebra homomorphisms has the rule
$$
E_{e,j}(r\otimes a)=e(r)\cdot j(a).
$$
The product here uses the image of $F$ in $L'$.
For a $k$-linear functional $\ell:L\to k$, the contraction
$C_\ell:T\to P$ is `v325187`, the composition of the tensoring of
$\ell$ on the right with the identification $P\otimes_k k\simeq P$.
Thus $C_\ell(r\otimes a)=\ell(a)r$.

Suppose that $\ell':L'\to F$ is $F$-linear and
$\ell'(j(a))=\ell(a)$, with the latter scalar mapped into $F$.
The commuting identity in `w665591` is
$$
\ell'(E_{e,j}(x))=e(C_\ell(x)).
$$
For a pure tensor this follows by pulling $e(r)$ outside $\ell'$,
using the displayed compatibility on $a$, and commuting the scalar
with $e(r)$ in $F$. The additive case follows from the linearity of
both maps; the tensor induction proves it for every $x$.

The direction of the zero test in `w666408` does not require such
extensions of the functionals. Choose a $k$-basis $(b_i)$ of $L$ and
write $x=\sum_i v_i\otimes b_i$ with finitely supported $v_i\in P$.
The coordinate functional $\ell_i$ of this basis has
$C_{\ell_i}(x)=v_i$; in the source this is the single surviving term
of the finitely supported sum.
If $e(C_\ell(x))=0$ for all $\ell$, then $e(v_i)=0$ for each index
in the support, and
$$
E_{e,j}(x)=\sum_i e(v_i)j(b_i)=0.
$$
This tests the tensor evaluation, rather than claiming that $x=0$
in the tensor product.

**Extending linear functionals.** The hypothesis `ld` of
[P.M84306 83–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L83-L91) says that every $k$-linearly
independent family in $L$ remains $F$-linearly independent after $j$.
In particular the map from the free $F$-vector space on the chosen
$k$-basis $(b_i)$ to $L'$, sending its standard vectors to $j(b_i)$,
is injective. The source chooses an $F$-linear left inverse $g$;
no finite-dimensionality of $L/k$ is required for this step.
For any $\ell:L\to k$, form the $F$-linear map
$$
\ell'=\operatorname{lincomb}_F((\ell(b_i))_i)\circ g,
$$
where each coefficient $\ell(b_i)$ is mapped into $F$.
Since $g(j(b_i))$ is the $i$-th standard vector,
$\ell'(j(b_i))=\ell(b_i)$ in $F$. Equality on the original basis
gives equality on all of $L$, proving `ext`.
This is how the proof obtains the compatible $\ell'$ used above;
it does not try to extend an arbitrary ring homomorphism.

**A matrix with a nonzero generic determinant.**
In [P.M84306 92–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L92-L107), let
$s:P\to k$ be a $k$-algebra homomorphism satisfying $e(r)=0\Rightarrow s(r)=0$ for all $r$.
For a finite family $t_b\in T$, assume that the specialized
vectors $E_{s,\mathrm{id}}(t_b)$ are linearly independent over $k$.
Here the field of parameter values at specialization is $k$,
and the target of the specialized evaluation is $L$.
A left inverse of the linear-combination map for these vectors
provides $k$-linear functionals $\lambda_a:L\to k$ such that
$$
\lambda_a(E_{s,\mathrm{id}}(t_b))=\delta_{ab}.
$$
Extend them by the preceding lemma to $\lambda'_a:L'\to F$.
The matrix used in the proof has entries in the parameter ring:
$$
M_{ab}=C_{\lambda_a}(t_b)\in P.
$$
The contraction identity for the specialized evaluation gives
$s(M_{ab})=\delta_{ab}$, so $s(M)=I$.
If $\det(e(M))=0$, the identity for mapping determinants implies
$e(\det M)=0$. The kernel implication then gives
$s(\det M)=0$, contrary to $\det(s(M))=1$.
Consequently $e(M)$ is an invertible matrix over $F$.

Given a relation $\sum_b c_b E_{e,j}(t_b)=0$ with $c_b\in F$,
apply $\lambda'_a$ for every $a$. The contraction identity yields
$$
\sum_b e(M_{ab})c_b=0.
$$
This is the matrix-vector equation used in the final Lean step;
invertibility makes all $c_b$ zero. It proves `v430934`:
independence at a single specialization lifts to the generic
evaluation under the stated kernel implication and `ld`.
The proof does not require the specialization to be injective.

**Equality of vanishing tests.** Now let $\mathcal S$ be a set
of $k$-algebra maps $s:P\to k$ and impose the stronger hypothesis
in [P.M84306 108–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L108-L113):
$$
e(r)=0\quad\Longleftrightarrow\quad
(\forall s\in\mathcal S,\ s(r)=0).
$$
The source lifts this equivalence from $P$ to $T$ in `v657442`.
For the forward implication assume $E_{e,j}(x)=0$.
Each functional $\ell$ on $L$ has an extension $\ell'$ by `ext`,
so $e(C_\ell(x))=\ell'(0)=0$.
For every $s\in\mathcal S$ the hypothesis therefore gives
$s(C_\ell(x))=0$ for every $\ell$.
Apply the zero test `w666408` with $s$ and the identity on $L$:
$E_{s,\mathrm{id}}(x)=0$.
For the reverse implication start with vanishing of all specialized
evaluations. The contraction identity, now with $\ell'=\ell$,
gives $s(C_\ell(x))=0$ for all $s\in\mathcal S$ and all $\ell$.
The reverse direction of the hypothesis gives $e(C_\ell(x))=0$,
and the zero test at $e,j$ gives $E_{e,j}(x)=0$.
In particular, fixing $s_0\in\mathcal S$ and a tensor $b$ with
$B_{s_0}=E_{s_0,\mathrm{id}}(b)\ne0$ gives
$B_\eta=E_{e,j}(b)\ne0$ by the forward implication.
The latter is `v164908`; the proof only needs one nonvanishing
specialization of the common denominator.

**Polynomial independence of ratios.**
In [P.M84306 114–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L114-L128), write
$A_i=E_{s_0,\mathrm{id}}(a_i)$ and
$A'_i=E_{e,j}(a_i)$ for $a_i\in T$.
Assume polynomial independence at $s_0$ of a finite coefficient family
$(c_n)\subset L$ relative to $(A_i/B_{s_0})_i$.
The monomial characterization from P.M84306 45–54 identifies
this condition with linear independence over $k$ of the family
indexed by $(n,\alpha)$, with $\alpha$ a finitely supported
nonnegative exponent function:
$$
c_n\prod_i(A_i/B_{s_0})^{\alpha_i}.
$$
The source checks an arbitrary finite set $D$ of these indices.
Set $d=\max(\{0\}\cup\{|\alpha|:(n,\alpha)\in D\})$. The finite supremum is zero when $D$ is empty.
For each $(n,\alpha)\in D$ take the tensor
$$
t_{n,\alpha}=
\left(\prod_i a_i^{\alpha_i}\right)b^{d-|\alpha|}
(1\otimes c_n).
$$
The exponent $d-|\alpha|$ is nonnegative by the supremum bound,
and no inverse in the parameter ring or tensor product is used.
For any field-valued evaluation $E$ of the tensor product with
$E(b)\ne0$, the common-denominator computation in lines 118–122 gives
$$
E(t_{n,\alpha})=
E(b)^d\left(\prod_i(E(a_i)/E(b))^{\alpha_i}\right)
E(1\otimes c_n).
$$
Indeed the product of the denominator powers is
$E(b)^{\sum_i\alpha_i}$, so after multiplication by $E(b)^d$
the remaining exponent is exactly $d-|\alpha|$.
At $s_0$ the scalar $E(b)^d$ is nonzero, so the hypothesis on the
monomial family makes the evaluated tensors independent.
Apply the determinant lemma using the kernel implication at $s_0$.
At the generic evaluation the same formula has scalar $B_\eta^d$
and coefficient $j(c_n)$. Independence of the multiplied family
implies independence of the unmultiplied family.
Since the finite set $D$ was arbitrary, the monomial criterion
gives `w072722`, polynomial independence over $F$ of $(j(c_n))$
relative to $(A'_i/B_\eta)_i$. This works with every finite
coefficient family, not just the family consisting of $1$.

**A relation that survives where the denominator vanishes.**
For $R\in P[X_i]$, the lemma `rel` in
[P.M84306 129–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L129-L147) assumes
$$
R_s\big((E_{s,\mathrm{id}}(a_i)/E_{s,\mathrm{id}}(b))_i\big)=0
$$
for all $s\in\mathcal S$ at which the denominator is nonzero.
Here $R_s$ maps the coefficients by $s$.
It proves the analogous relation with coefficients mapped by $e$.
To see the treatment of exceptional specializations, first follow
the induction on $R$. It constructs a natural exponent $N$ and
$x\in T$ such that, for every field-valued evaluation of the stated
form $\theta$ with $\theta(b)\ne0$,
$$
\theta(x)=R_\theta((\theta(a_i)/\theta(b))_i)\theta(b)^N.
$$
The notation $R_\theta$ here means mapping coefficients through
the parameter map into the field of parameter values, before
evaluation in the target field.
For a constant $r$, choose $N=0$ and $x=r\otimes1$.
For two polynomials with pairs $(N,x)$ and $(N',x')$, their sum
is represented by $(N+N',xb^{N'}+x'b^N)$.
For the product of a polynomial by $X_i$, replace $(N,x)$ by
$(N+1,xa_i)$; evaluation cancels the new denominator using
$\theta(b)\ne0$.
Thus the induction chooses one pair before any evaluation and does
not assume the exponent equals the total degree of $R$.

The tensor to which the vanishing equivalence is applied is
$x b$, not $x$. At any $s$ with denominator zero this tensor
evaluates to zero because of its last factor.
At every other $s$ the relation hypothesis and the induction
identity give zero for the first factor.
Hence $E_{e,j}(xb)=0$.
Substituting the induction formula at the generic point gives
$$
R_e((A'_i/B_\eta)_i)\,B_\eta^{N+1}=0.
$$
Since $B_\eta\ne0$, the first factor is zero.
This is the reason the relation is transported without imposing
a nonvanishing denominator at every point of the parameter set.

**Descent of subfield membership.**
In [P.M84306 148–177](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L148-L177), let $C$ be an
intermediate field of $L/k$. The further hypothesis on $e$
is that each element of $F$ is a quotient $e(r)/e(r')$ of
images of elements of $P$.
The input is $E_{e,j}(a)/B_\eta\in F(j(C))$.
The aim of `v509008` is to show that
$E_{s_0,\mathrm{id}}(a)/B_{s_0}\in C$.
A representation of the generic ratio by a rational expression
does not by itself permit evaluation at $s_0$, because its
new denominator may vanish there.

The source uses the subring
$$
H=\bigcap_{s:P\to_k k} E_{s,\mathrm{id}}^{-1}(C)\subseteq T,
$$
with the intersection over all $k$-algebra maps, not only
$\mathcal S$. Each $r\otimes c$ for $r\in P$, $c\in C$ is in $H$,
since $s(r)c\in C$ for every such $s$.
The subfield generated by $E_{e,j}(H)$ therefore contains
the scalars from $F$: use the quotient hypothesis and the
two tensors $r\otimes1,r'\otimes1$.
It contains every $j(c)$ by using $1\otimes c$.
Consequently it contains the entire field $F(j(C))$.
As the image of $H$ is already a subring, its subfield closure
consists of quotients of its elements. This produces $u,v\in H$
such that
$$
E_{e,j}(a)/B_\eta=E_{e,j}(u)/E_{e,j}(v).
$$
Lean's field division is total, so the proof checks
$E_{e,j}(v)=0$ separately: then the generic numerator $E_{e,j}(a)$
is zero because $B_\eta\ne0$, and the tensor vanishing equivalence
gives $E_{s_0,\mathrm{id}}(a)=0$. The specialized ratio is then zero.

In the other case, cross multiplication gives
$E_{e,j}(ub-av)=0$, so for every $s\in\mathcal S$ write
$$
U_s B_s=V_s A_s
$$
where $U_s,V_s,A_s,B_s$ are the specialized evaluations of
$u,v,a,b$, respectively. By the construction of $H$,
$U_s,V_s$ belong to $C$ even at points where $V_s=0$.
Choose a $C$-linear functional $\mu:L\to C$ with
$\mu(B_{s_0})=1$, using the nonzero value of the original
denominator. Regard its composite with the inclusion $C\to L$
as a $k$-linear endomorphism $f$ of $L$.
Tensoring $f$ on the right gives a $k$-linear endomorphism
$f_T$ of $T$. For every specialization the pure-tensor rule
and linearity give
$$
E_{s,\mathrm{id}}(f_T(x))=\mu(E_{s,\mathrm{id}}(x))
$$
with the right-hand side included in $L$.
Applying $\mu$ to $U_sB_s=V_sA_s$ uses the fact that both
multipliers are in $C$, and gives
$U_s\mu(B_s)=V_s\mu(A_s)$.
Combining the two identities gives
$$
V_s\big(\mu(A_s)B_s-\mu(B_s)A_s\big)=0.
$$
In the source this is a linear combination of the two
equalities; no division by $V_s$ at a specialization is made.
The tensor $v(f_T(a)b-f_T(b)a)$ thus vanishes at all
$s\in\mathcal S$. Transfer the vanishing to $e,j$.
Here, and only here, cancel the nonzero $E_{e,j}(v)$.
The remaining tensor $f_T(a)b-f_T(b)a$ has zero generic
evaluation, and hence vanishes at $s_0$.
At $s_0$ the normalization of $\mu$ now gives
$$
\mu(A_{s_0})B_{s_0}=A_{s_0}.
$$
Dividing by the original nonzero $B_{s_0}$ proves
$A_{s_0}/B_{s_0}=\mu(A_{s_0})\in C$.
In particular the argument never required $V_{s_0}\ne0$.
This supplies the membership implication used in P.M72054 40–44.

**The generic evaluation on the polynomial parameter ring.**
Finally, [P.M84306 179–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L179-L189), `gen`,
constructs the parameter field when $P=k[X_\pi]$.
For a nonempty set $Z\subseteq k^\pi$, suppose that vanishing
of a product on $Z$ implies vanishing of one factor on $Z$.
Let $I$ be the vanishing ideal of $Z$.
Nonemptiness makes $1\notin I$, and the product test proves
that $I$ is prime. The residue field of $I$ is the fraction
field of the domain $P/I$.
Take $\eta_i$ to be the image of $X_i$ in that residue field.
The natural algebra map from $P$ is evaluation at $\eta$ by
the uniqueness of polynomial evaluation.
Its kernel is exactly $I$, hence
$$
R(\eta)=0\quad\Longleftrightarrow\quad
R(q)=0\text{ for every }q\in Z.
$$
Every element of the residue field is a quotient of two elements
of $P/I$, and both lift to polynomials in $P$ by surjectivity
of the quotient map. It follows that every element of $F$ is
a quotient of two evaluations at $\eta$.
The first property supplies the vanishing test and the second
supplies the quotient hypothesis in the preceding descent argument.
The source does not choose a point of $Z$ over $k$ that has this
generic kernel; the new tuple has its coordinates in the residue
field. In P.M72054 10–13 the irreducible-family hypotheses give
the inputs to `gen`, and the independent-base-extension input
provides the compatible $j$ and `ld`.

See the [reading tensor operations and determinant argument](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L71-L113),
[vanishing tests and ratio independence](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L114-L134),
[relation and membership descent](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L135-L183),
and [generic parameter construction](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L185-L195).

#### Applying the tensor lemmas to the family

**The generic tuple and its relations (lines 10–34).** Choose a generic parameter $\eta$ of $Z$ in its function field $F$ using the earlier generic-point lemma. An independent base extension supplies an embedding $j:L\to L'$ compatible with $F$. In the tensor product $k[X_\pi]\otimes_k L$, use the elements $a_o=\sum_l X_{i(o,l)}\otimes\beta_l$. Evaluating at $q$ with the identity on $L$ recovers the specialized linear combinations. Evaluating at $\eta$ with $j$ gives the generic ones. Form the generic ratio tuple $w'$ using the same denominator position. The tensor independence lemma transfers polynomial independence of any finite coefficient family at an admissible point to the corresponding family at the generic point. Taking the family consisting of $1$ gives algebraic independence of $w'\circ\operatorname{some}$. The nonzero relation at $p$ forces $R_\eta\ne0$, since a coefficient vanishing at the generic point vanishes on all of $Z$. Clearing denominators in the relation gives $R_\eta(w')=0$. The degree lemma in P.M84306 12–26 gives integrality of $w'_{\mathrm{none}}$ over the generic coordinate field and its minimal polynomial degree $d_\eta\le\deg_{\mathrm{none}}R$.

**Descend the generic field (lines 35–38).** The supplied general-type specialization input applies to $p$ and $\eta$. The generic relation is nonzero, the generic parameter generates $F$, and $d_\eta\le\deg_{\mathrm{none}}R\le d_p$. The resulting general-type field over $F$ is then descended by the subfield descent input. Thus there is a subfield $C\subseteq L$ over $k$ such that $F(w')=F(j(C))$ in $L'$. Both inputs are earlier results used by the assembly.

**Prove equality at each admissible point (lines 39–46).** Membership of each generic ratio in $F(j(C))$ descends to membership of each specialized ratio in $C$ by the tensor specialization lemma. Hence $k(w(q))\subseteq C$. For the opposite inclusion put $E_q=k(w(q)\circ\operatorname{some})$. If a finite family in $C$ is linearly independent over $E_q$, algebraic independence of the coordinate tuple converts this to polynomial independence of that family. The tensor lemma lifts it to polynomial independence at $\eta$, hence linear independence over $E_\eta=F(w'\circ\operatorname{some})$. The lifted family lies in $F(w')$, so its size is at most $d_\eta$, by [P.M84306 27–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L27-L34). In particular its size is at most $d_q$. The equality lemma in [P.M84306 35–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L35-L40) now bounds the rank of $C/E_q$ by $d_q=[k(w(q)):E_q]$ and turns the inclusion into equality. Applying this result to both admissible parameters gives $k(w(p))=C=k(w(q))$.

### Transferring general type back from a specialization

The input in P.M16746 (the predicate now named `GeneralTypeFromSpecialization`) is proved by [P.M31477 6–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31477.lean#L6-L15), original `w352298`. It concerns two field towers $k\subseteq F\subseteq L$ and $k\subseteq F'\subseteq L'$ in characteristic zero. The tuples $\eta,p$ generate $F,F'$ over $k$, and $w,w'$ generate $L,L'$ over their respective base fields. Write $I(\eta)$ and $I(p)$ for their polynomial evaluation kernels over $k$. The input is $I(\eta)\subseteq I(p)$, not equality.

The two field presentations use a common polynomial $R$ in the variables indexed by $\operatorname{Option}(\sigma)$, with coefficients in the parameter polynomial ring over $k$. After evaluation at $\eta$ and $p$, it vanishes at $w$ and $w'$, respectively. The coordinates with index `some` are algebraically independent over the corresponding base field. The specialized polynomial is nonzero, and its distinguished-variable degree before specialization satisfies

$$
\deg_{\mathrm{none}} R
\le
\deg\operatorname{minpoly}_{F'(w'_{\mathrm{some}})}(w'_{\mathrm{none}}).
$$

The degree condition controls the distinguished coordinate. Under these hypotheses the conclusion transfers general type of $L'/F'$ to $L/F$, in the reverse direction to specialization.

**The common polynomial step.** In P.M87110, original `w802733` (211–279) and `fin` (354–389), write $R$ as a polynomial in the distinguished variable with coefficients depending on the remaining generators and the parameters. Let $e$ be the supplied degree bound. The specialized univariate polynomial is nonzero, has the distinguished specialized coordinate as a root, and has degree at most $e$. The minimal-degree hypothesis gives the reverse inequality. Thus its degree is exactly $e$.

Under the valuation assumptions of these lemmas, all original coefficients are integral and the coefficient of degree $e$ is a unit, since its specialized evaluation is nonzero. The integral-root argument `w642268` (33–56) then puts the original distinguished coordinate in the valuation ring. If it were outside, multiplying the polynomial equation by the inverse coordinate to the power $e$ would express the unit leading coefficient as a sum of elements of valuation strictly less than one.

For another polynomial relation vanishing after specialization, evaluate its coefficients in the field generated by the specialized remaining coordinates. Divide it by the specialized defining polynomial. The remainder also vanishes at the distinguished specialized coordinate and has strictly smaller degree; if nonzero it would contradict minimality. Hence the remainder is zero. The residue-field embedding on the coefficient field transfers this divisibility identity, so the original evaluation reduces to zero. In `fin`, the Gauss valuation formula handles the independent coordinates. A selected transcendence basis of the specialized combined generators, whose nonzero polynomial evaluations have valuation one, gives the reverse implication. For the entire combined tuple $\xi=(w_{\mathrm{none}},w_{\mathrm{some}},\eta)$ and specialized tuple $\xi'$, the resulting statement is

$$
\xi_j\in O,\qquad
v_O(Q(\xi))<1\ \Longleftrightarrow\ Q(\xi')=0
$$

for every polynomial $Q$ over $k$. The valuation is multiplicative.

**Equal parameter kernels.** The assembly splits on the reverse kernel inclusion. In the equality branch, [P.M87110 422–443](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L422-L443) (original `w549969`) uses the top valuation subring of $L$, where valuation less than one is equivalent to being zero. Algebraic independence verifies the Gauss formula for this trivial valuation. The preceding polynomial step therefore identifies the kernels of the *combined* tuples. The field-lifting lemma `lift'` (10–31) embeds $L'$ into $L$, matching all its generators. It first factors the polynomial evaluation map through the generated algebra and then lifts to its fraction field. The base-change/descent lemma `w839274` (58–88) applies with target base $F$. The images of the specialized parameters lie in $F$, and the image of $L'$ together with $F$ contains the generating tuple $w$, as required. This yields general type of $L/F$.

**Strict parameter inclusion.** In [P.M87110 512–548](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L512-L548) (original `w191938`), choose indices $Y$ for a transcendence basis among the specialized parameters and set $k_2=k(\eta_j:j\in Y)$. Those original coordinates are independent too, by the forward kernel inclusion. The lemma `w150478` constructs a finitely generated $k_2$-subalgebra $A\subset F$ and a nonzero $a\in A$ whose inverse does not belong to $A$. More precisely, it extends parameter specialization to a valuation subring, chooses a finite generating set of $I(p)$, and takes $a$ to be an original evaluation of a generator with maximal valuation among those generators. The strict inclusion ensures this maximum is nonzero in the value group. It adjoins the ratios of the original evaluations of the generators to $a$, as well as the parameters and $a$ itself. The chosen valuation ring $V$ contains $k_2$ and every generator of $A$. Thus $A\subseteq V$, while $v_V(a)<1$ forces $a^{-1}\notin V$ and hence $a^{-1}\notin A$.

The valuation-extension input now supplies an adapted valuation ring containing $A$ with $v(a)<1$. Every specialized polynomial relation has original evaluation of valuation less than one, by the construction of $A$. Nonzero polynomials in the selected independent parameters have valuation one, since their values belong to the coefficient field $k_2$. Algebraicity of the specialized parameters over the selected basis supplies the reverse implication, giving the exact equivalence for parameter polynomials, not just one inclusion.

In P.M87110 445–510 (original `w277558`), extend this valuation to $L$ by the Gauss formula on the independent coordinates of $w$. The common polynomial step gives the equivalence for the combined generators. A local residue map into a field $S$ now yields a $k$-embedding $L'\to S$ matching specialized generators with residues. The adapted-basis inputs identify the remaining base coordinates and the independent fibre coordinates in the residue field. Compatibility of the residue embeddings for $F$ and $L$ makes the images of the specialized parameters algebraic over the field generated by the remaining base residues; the independent fibre residues lie in the image of $L'$. The base-change/descent lemma proves the required general type statement for this residue extension. Finally the supplied `GeneralTypeBasisSpecialization` input lifts that statement back to $L/F$.

The two branches use the same distinguished-variable degree hypothesis. Only the strict branch needs a nontrivial adapted valuation and the final lifting input. The proof supplies both from earlier theorems. Compare the [reading assembly](../Edition/P/UniformPoints/G/GeneralTypeSpecializationAssembly.lean#L11-L20) and the [reading specialization lemmas](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L427-L553).

### Specialization of the coefficient field and the Gauss valuation

The strict-inclusion case uses the finitely generated $k_2$-subalgebra in [P.M87110 96–151](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L96-L151) (original `w150478`). The auxiliary field $k_2\subseteq F$ must satisfy a specific compatibility condition: for every $c\in k_2$ there must be parameter polynomials $r,s$ over $k$ with
$$
s(p)\ne0,\qquad c\,s(\eta)=r(\eta).
$$
It is not enough to assume merely that $k_2/k$ has the same transcendence degree as $F'/k$.

To obtain the condition in the application, [P.M87110 519–533](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L519-L533) chooses $k_2=k(\eta_j:j\in Y)$, where $(p_j)_{j\in Y}$ is a transcendence basis of $F'/k$. Any relation on the selected original coordinates can be renamed along $Y\hookrightarrow\pi$ to a relation on $\eta$ and then transported to $p$. Independence of the selected specialized coordinates proves independence of the selected original ones.
Express an element of $k_2$ as a quotient of polynomial evaluations in these coordinates. If its denominator evaluates to zero in $F$, Lean's division convention makes the quotient zero, and the proof replaces the numerator and denominator by $0,1$. Otherwise the denominator polynomial is nonzero. Independence of the specialized selected coordinates makes its specialized evaluation nonzero too. Rename both polynomials along $Y\hookrightarrow\pi$ to obtain the required $r,s$.

**Realize the specialization by a local map.** Since $I(\eta)\subseteq I(p)$, evaluation at the specialized parameters factors through the subring $k[\eta]\subseteq F$. The target used in lines 103–109 is the algebraic closure of $F'$; its embedding of $F'$ preserves nonvanishing. The valuation-extension input applied to the resulting homomorphism gives a valuation subring $V$ of $F$ and a map extending the prescribed evaluation on $k[\eta]$, with kernel detected by valuation strictly less than one. Thus for each parameter polynomial $P$,
$$
v_V(P(\eta))<1\quad\text{if }P(p)=0,\qquad
v_V(P(\eta))=1\quad\text{if }P(p)\ne0.
$$
The second conclusion uses both integrality of $P(\eta)$ and the nonzero image under the extending map. For $c\in k_2$, apply valuation to $c\,s(\eta)=r(\eta)$ with $s(p)\ne0$. The denominator has valuation one and $r(\eta)$ has valuation at most one, so $c\in V$. This is why the fraction condition on $k_2$ was required.

**Choose generators of the specialized kernel.** The polynomial ring in the finite parameter set is Noetherian. Choose a finite generating set $G$ of $I(p)$. If all $g(\eta)$ for $g\in G$ were zero, then the entire ideal $I(p)$ would be contained in $I(\eta)$, contrary to strict inclusion. Hence the finite family of their valuations has a nonzero maximum. Choose $g_0$ attaining it and put $a=g_0(\eta)$. Then
$$
0<v_V(a)<1,\qquad
v_V(g(\eta)/a)\le1\quad(g\in G).
$$
The $k_2$-subalgebra generated by these elements is
$$
A=k_2[\{\eta_j\}_j,a,\{g(\eta)/a:g\in G\}].
$$
All its generators and its coefficient field lie in $V$, and $a^{-1}$ does not. In particular $a^{-1}\notin A$, which supplies the hypothesis of the later adapted-valuation theorem.

The conclusion of `w150478` quantifies over *any* valuation subring $O_F$ containing $A$ with $v_{O_F}(a)<1$, not only the initial ring $V$. At such a ring every generator $g\in G$ satisfies
$$
v_{O_F}(g(\eta))=v_{O_F}(a)\,v_{O_F}(g(\eta)/a)<1.
$$
Every polynomial evaluation at $\eta$ is integral since $A$ contains the coordinates and the base field. The set of polynomials whose evaluations have valuation strictly less than one is closed under sums and multiplication by arbitrary parameter polynomials. The source applies induction on the ideal span of $G$ to conclude that every $P\in I(p)$ evaluates with valuation strictly less than one. This conclusion uses the ratios in $A$; extending an arbitrary valuation containing just the parameters and $a$ would not justify it.
See [reading `exists_specialization_subalgebra`](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L101-L156).

**The reverse implication on polynomial kernels.** The helper [P.M76575 127–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76575.lean#L127-L144), original `inj`, is used twice in P.M87110. In its general setting let $x,x'$ be the original and specialized tuples, with all entries of $x$ in a valuation ring containing $k$. Let $f$ select coordinates such that every entry of $x'$ is algebraic over the algebra $B=k[x'\circ f]$. Assume that specialized zero relations have original valuation less than one, and that every nonzero polynomial in the selected original coordinates evaluates to a unit.

Suppose $P(x')\ne0$ despite $v(P(x))<1$. Algebraicity of the specialized entries over $B$ implies algebraicity of $P(x')$ by polynomial induction. The algebraicity lemma for a nonzero element gives a nonzero $b\in B$ and $t\in B[P(x')]$ such that $P(x')t=b$. Express $b=Q(x'\circ f)$ with $Q$ a nonzero polynomial. Express $t=T(x')$ by induction on the generated algebra, using renaming for coefficients from $B$. The polynomial $PT-\operatorname{rename}_f Q$ vanishes at $x'$, so
$$
v(P(x)T(x)-Q(x\circ f))<1.
$$
Since $T(x)$ is integral, $v(P(x)T(x))<1$ too. Subtract the two terms and use the sum inequality to obtain $v(Q(x\circ f))<1$, contradicting the unit hypothesis for $Q$. This proves the reverse implication without having to assume equality of the evaluation kernels over the original field.

In P.M87110 534–548, the adapted-valuation input produces $O_F$, a basis $t$ over $k_2$ and a distinguished index $i$, with $A\subseteq O_F$ and $v(a)<1$. Nonzero evaluations on the selected original coordinates $\eta|_Y$ are nonzero elements of the field $k_2\subset O_F$. Their inverses belong to the same field and hence also to the ring, giving valuation one. Apply `inj` with $f:Y\hookrightarrow\pi$: algebraicity of $p$ over its selected basis supplies its algebraicity hypothesis, while the finitely generated $k_2$-subalgebra supplies the forward vanishing implication. This yields the exact parameter equivalence required by `w277558`.

### Constructing the adapted valuation from the noninvertible element

The valuation-existence input in the strict-specialization argument is proved in [P.M03224 1–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M03224.lean#L1-L8), original `v964276`, by forwarding its hypotheses to P.M43963. This is the construction used on the algebra $A$ of parameter evaluations and ratios in P.M87110 539, with $a^{-1}\notin A$. It is separate from the proof that an already adapted valuation is discrete.

**A center at a prime ideal.** For a ring homomorphism $\psi:B\to K$ to a field and a prime ideal $\mathfrak p$ of $B$ containing its kernel, [P.M43963 9–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L9-L16) constructs a valuation ring containing the image of $B$. The image of every element outside $\mathfrak p$ is nonzero, so $\psi$ extends to the localization $B_{\mathfrak p}$. Apply the local-ring factorization theorem to that map into $K$. It supplies a valuation ring and a local homomorphism $B_{\mathfrak p}\to O$ through which the field-valued map factors. Locality identifies the units on both sides. Since a localized element coming from $b\in B$ is a unit exactly when $b\notin\mathfrak p$, the result is
$$
\psi(b)\in O,\qquad v_O(\psi(b))=1\iff b\notin\mathfrak p.
$$
The construction does not require the original ring homomorphism to be injective.

**Choose a prime using the constant coefficient of a minimal polynomial.** In [P.M43963 18–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L18-L54), suppose $D=k[X_j:j\in\sigma]$ embeds in $K$, $a\ne0$ is integral over $D$, and $a^{-1}\notin D[a]$. Let $f$ be the minimal polynomial of $a$ over the integrally closed domain $D$. Write $f(T)=Tq(T)+c$ with $c=f(0)$ and $q=\operatorname{divX}f$. The polynomial $f$ is monic and divides every polynomial in $D[T]$ vanishing at $a$.
If $c=0$, evaluating the displayed identity would give $q(a)=0$ since $a\ne0$. The minimal-polynomial divisibility theorem and $\deg q<\deg f$ then imply $q=0$, contradicting $f\ne0$. Thus $c\ne0$. If $c$ were a unit of $D$, then
$$
a^{-1}=-c^{-1}q(a)\in D[a],
$$
also impossible. Factor this nonzero nonunit in the polynomial ring and choose an irreducible divisor $P$ of $c$. The ideal $(P)$ is prime.
Take the inverse image $\mathfrak p$ of $(P)$ under the constant-coefficient homomorphism $D[T]\to D$. For any polynomial $g$ with $g(a)=0$, minimal-polynomial divisibility gives $f\mid g$ and hence $c\mid g(0)$. Since $P\mid c$, this places $g$ in $\mathfrak p$. Thus the evaluation map $D[T]\to K$ at $a$ has kernel contained in $\mathfrak p$, which is precisely the hypothesis of the preceding center lemma.
In the resulting ring $O$, all images of $D$ are integral, and an element of $D$ maps to a unit exactly when it is not divisible by $P$. The polynomial $T$ belongs to $\mathfrak p$, so its evaluation $a$ lies in $O$ but is not a unit. Consequently $v_O(a)<1$.
There is an index $i$ with $\deg_{X_i}P>0$: otherwise $P$ would be constant, hence either zero or a unit, contrary to irreducibility. If a nonzero polynomial $Q$ does not involve $X_i$, then $P$ cannot divide it, since divisibility would imply
$$
0=\deg_{X_i}Q=\deg_{X_i}P+\deg_{X_i}(Q/P)>0.
$$
Here additivity of the degree applies to nonzero polynomial factors. Thus all nonzero polynomial evaluations involving only the other coordinates have valuation one. This is the output of `v537254`, before any replacement of the basis coordinate.

**Noether normalization and the whole finite-type algebra.** In [P.M43963 88–123](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L88-L123), original `mid`, let $B$ be a finite-type $k$-algebra faithfully embedded in $K$, with $K$ algebraic over $B$, and suppose $a$ lies in the image of $B$ but $a^{-1}$ does not. Noether normalization gives an injective integral algebra map from a polynomial ring into $B$. Its variables map to a transcendence basis of $K/k$ because the two subsequent extensions are algebraic. Its index set therefore has the cardinality of the given transcendence basis indexed by $\sigma$; the source reindexes by a bijection to get $D=k[X_j:j\in\sigma]$.
Every element of $B$ is integral over the image of $D$. In particular $a$ is integral over it, and $D[a]\subseteq B$ ensures $a^{-1}\notin D[a]$. Apply the preceding minimal-polynomial argument to obtain $O,i$. Then $B\subseteq O$ because $O$ is integrally closed in $K$ and every element of $B$ satisfies a monic polynomial with coefficients in $D\subseteq O$. This is the reason the proof controls the entire finite-type algebra, not only the polynomial subring produced by normalization.
Let $u$ be the tuple of images of the variables of $D$ and replace $u_i$ by $a$. The lemma [P.M43963 58–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L58-L86), original `v469795`, gives independence of this replacement directly. The other coordinates remain independent, and all nonzero elements of their generated $k$-algebra have valuation one, by the polynomial-variable support condition. If $a$ were algebraic over that algebra, the nonzero-element relation lemma would give $ab=c\ne0$ with $b$ integral in $O$ and $c$ in the algebra of unit evaluations. This contradicts $v(a)<1$. Independence of the replacement, together with the cardinality of the original basis, gives a transcendence basis of $K/k$. The distinguished coordinate has valuation less than one, and evaluations of polynomials avoiding that coordinate are unchanged. Hence the replacement is adapted.

**Make the intermediate extension algebraic without inverting the element.** For the original finite-type algebra $A\subseteq K$ there need not be an algebraic extension $K/A$. In [P.M43963 125–146](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M43963.lean#L125-L146), original `v044035`, choose a transcendence basis $w$ of $K$ over $A$. It is finite because independence over $A$ implies independence over $k$ and the original transcendence basis of $K/k$ is finite. Put $B=A[w]$. This is finite type over $k$, and $K$ is algebraic over it by the choice of $w$.
If $a^{-1}\in B$, express it as $p(w)$ for a polynomial over $A$. Then evaluation of $C(a)p-1$ at $w$ is zero, where $C(a)$ denotes the constant polynomial with value $a$. Independence over $A$ gives the polynomial identity $C(a)p=1$. Apply the constant-coefficient map to obtain $a\,p(0)=1$ in $A$. This would imply $a^{-1}\in A$, a contradiction.
Consequently adjoining $w$ has not inverted $a$. Apply `mid` to $B$ to obtain the adapted valuation containing $B$ and satisfying $v(a)<1$. In particular it contains $A$. This proves the full valuation-existence input in P.M03224 without an extra algebraicity assumption on the original $A\subseteq K$. See [reading prime centers and normalization](../Edition/P/AdditionalResults/V/ValuationRingsCenteredOnNonUnits.lean#L15-L60), [reading basis replacement and assembly](../Edition/P/AdditionalResults/V/ValuationRingsCenteredOnNonUnits.lean#L64-L152), and [reading input theorem](../Edition/P/AdditionalResults/B/BetweennessFromValuationCenters.lean#L11-L13).

### Extending the parameter valuation to the full tuple

The lemma [P.M87110 189–209](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L189-L209) (original `w991125`) first handles the independent fibre coordinates $y=w\circ\mathrm{some}$. In the Gauss valuation extension the value of a polynomial in $y$ with coefficients in $F$ is the maximum of the valuations of its nonzero coefficients. For $b\in k[Y_\sigma,X_\pi]$, identify it with $B\in(k[X_\pi])[Y_\sigma]$ by the sum-variable algebra equivalence. Evaluating the parameter coefficients gives
$$
B_\eta(Y)=\sum_\alpha B_\alpha(\eta)Y^\alpha,\qquad
B_p(Y)=\sum_\alpha B_\alpha(p)Y^\alpha.
$$
The sum-variable evaluation identity identifies their evaluations at $y,y'$ with the two evaluations of $b$. Since $y'$ is independent over $F'$, the second evaluation vanishes exactly when all $B_\alpha(p)=0$.
By the Gauss formula, $v(B_\eta(y))<1$ exactly when each coefficient of $B_\eta$ has valuation less than one. In checking this for an arbitrary exponent $\alpha$, the source splits into membership and nonmembership in the support after evaluating at $\eta$. In the former case the coefficient value is bounded by the maximum, and in the latter case its value is zero. Apply the exact parameter equivalence to every coefficient polynomial. This proves
$$
v(b(y,\eta))<1\iff b(y',p)=0.
$$
The reverse implication uses finiteness of the polynomial support and the fact that the maximum of finitely many values strictly below one is still strictly below one, including the empty support.

**Rearrange the common relation without increasing its degree.** In [P.M87110 298–312](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L298-L312), `hat R` means the univariate polynomial over $k[Y_\sigma,X_\pi]$ obtained by separating `none` from the other coordinates of $R$ and flattening the two remaining polynomial index sets. The option-variable equivalence gives the degree in the separated variable, and mapping coefficients along the sum-variable equivalence does not increase it:
$$
\deg(\widehat R)\le\deg_{\mathrm{none}} R.
$$
The evaluation identities at lines 300–308 show that the new univariate polynomial vanishes at the distinguished coordinate on both sides after evaluating its coefficients at $(y,\eta)$ and $(y',p)$, respectively.
To check nonvanishing on the specialized side, first evaluate the parameter coefficients in $F'$. The polynomial is nonzero by hypothesis. Separate the distinguished variable by the option equivalence, which is injective. Evaluating its remaining coefficient polynomials at $y'$ is injective by algebraic independence. Hence the specialized univariate polynomial is nonzero; no assertion of independence of the full tuple $w'$ is used.

**The correct coefficient field for division.** In [P.M87110 323–333](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L323-L333), a polynomial $f\in L'[T]$ with coefficients in $k(y',p)$ lifts coefficientwise to the field $F'(y')$. This follows because every generator of $k(y',p)$ lies in $F'(y')$. Its lift is nonzero if $f$ is nonzero, has the same degree by injectivity of the field inclusion, and has $w'_{\mathrm{none}}$ as a root if $f$ does. Therefore the assumed bound on the minimal-polynomial degree over $F'(y')$ is a lower bound on the degree of any such nonzero $f$. This is the exact input passed to the general univariate argument at line 365, even though that argument phrases its minimality hypothesis using coefficients in $k(y',p)$.

**Why matching evaluation kernels gives the field embedding.** The precise construction is [P.M87110 10–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L10-L31), original `lift'`. Suppose $x$ generates a field $L_0$ over $k$ and $w$ is a tuple in another field $S$. Let $C=k[x]$ be the generated subalgebra. Evaluation at $x$ is a surjection from the polynomial ring onto $C$: every element of $C$ belongs to the range of this evaluation map. Assume the two evaluations have identical kernels.
The inclusion $I(x)\subseteq I(w)$ makes the evaluation at $w$ factor through $C$ by the surjective algebra-homomorphism lifting lemma. Call the resulting map $h:C\to S$. For $b\in C$ with $h(b)=0$, choose a polynomial $P$ with $P(x)=b$. The defining property of the lift gives $P(w)=0$. The reverse inclusion $I(w)\subseteq I(x)$ implies $P(x)=0$, hence $b=0$. This is the injection proof in lines 19–23.
It is injectivity, not merely the existence of the algebra map, that permits extension to the fraction field: every nonzero denominator in $C$ has nonzero image under $h$. Since $\operatorname{Frac}(C)=k(x)=L_0$, the fraction-ring lifting lemma gives a $k$-embedding of $L_0$ into $S$.
For a generator $x_j$, its image under the fraction-ring inclusion is the element represented by evaluation of the variable polynomial $X_j$ in $C$. The extension agrees with $h$ on that element and $h(X_j(x))=X_j(w)=w_j$. The final composition in line 31 identifies the top intermediate field with $L_0$ via the given generation equality. The conclusion is therefore an embedding matching each specified coordinate, not simply an isomorphism of abstract fields of equal transcendence degree.
In the common-polynomial argument this lemma is used on the tuple without the distinguished coordinate before division; in the final specialization argument it is used on the full combined tuple after both directions of the kernel comparison have been proved. The two applications have different domains and the second is not needed to justify the first. Compare [reading `lift'`](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L15-L36).

**Transport the quotient identity, not a choice of roots.** For [P.M87110 226–279](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L226-L279) put $\zeta=(y,\eta)$ and $\zeta'=(y',p)$. The leading-coefficient argument already puts $\theta=w_{\mathrm{none}}$ in $O$. Choose the residue field $S$ and local map $\varphi:O\to S$ over $k$ from the residue-field lemma. The preceding Gauss equivalence and compatibility of polynomial evaluation with $\varphi$ identify the kernel of evaluation at $\zeta'$ with the kernel at $\varphi(\zeta)$. By `lift'` there is a $k$-embedding
$$
g:k(\zeta')\longrightarrow S,\qquad g(\zeta'_i)=\varphi(\zeta_i).
$$
The coefficient polynomials can be evaluated integrally on the original tuple, giving $\psi:k[\mathbf X]\to O$. The source verifies $\varphi\circ\psi=g\circ\operatorname{ev}_{\zeta'}$, where the second evaluation is regarded as taking values in $k(\zeta')$. Thus for every polynomial $T$ in the distinguished variable with coefficients in $k[\mathbf X]$,
$$
\varphi(T(\theta,\zeta))=g(T_{\zeta'})(\varphi(\theta)).
$$
Here $g$ on the right acts on the coefficients of the univariate polynomial, not on the distinguished specialized coordinate.

Let $r',q'\in k(\zeta')[T]$ be the specialized polynomials corresponding to the common relation and an arbitrary further specialized relation. Both vanish at $\theta'$. The common relation $r'$ is nonzero and cannot be constant because it has a root. Euclidean division gives $q'=r'h+u$ with $u=0$ or $\deg u<\deg r'$. Evaluation at $\theta'$ gives $u(\theta')=0$. If $u\ne0$, the minimal-degree hypothesis forces $e\le\deg u$, while $\deg r'\le e$, impossible. Thus $q'=r'h$.
Apply the coefficient embedding $g$ to this identity and evaluate at $\varphi(\theta)$. The evaluation of $g(r')$ is zero by the common original relation and the compatibility formula. Hence the evaluation of $g(q')$ is zero. Locality of the residue map gives valuation strictly less than one for the original further relation. There is no need to define $g(\theta')$ before proving this step; doing so would presuppose the desired full-tuple kernel comparison.

**Complete the full-tuple equivalence.** In [P.M87110 374–389](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L374-L389), nonvanishing of the specialized common relation makes the full tuple $w'$ dependent over $F'$. Since its `some` coordinates are independent and the full tuple generates the extension, the distinguished coordinate is algebraic over $F'(y')$. Thus $y'$ is a transcendence basis of $L'/F'$. Combine it with the selected basis $p|_Y$ to obtain a basis of $L'/k$ contained in the combined tuple.
Every nonzero polynomial in these selected specialized coordinates is nonzero upon evaluation. Its renamed evaluation in the corresponding original coordinates is integral. If that evaluation had valuation less than one, the Gauss equivalence for $(y,\eta)$ would imply the specialized evaluation was zero, a contradiction. Hence every such original basis-polynomial evaluation has valuation one.
The reverse-implication helper `inj` now applies to the full combined tuples, taking this combined transcendence basis as the selected subtuple and the univariate argument as the forward implication. It supplies the remaining direction in `fin`. See [reading Gauss and univariate lemmas](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L194-L284) and [reading rearrangement and assembly](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L303-L394).

### The compatible residue embeddings and the final general-type transfer

The base-change helper [P.M87110 58–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L58-L88), original `w839274`, is used in both branches. It starts with a $k$-embedding $g:L'\to S$ and an independently specified field $N\subseteq S$. Assume $F'$ is generated over $k$ by $p$, and the images of both $k$ and $p$ under the given maps are algebraic over $N$. Also assume $S/N$ is finitely generated and $S$ is algebraic over $N(g(L'))$. The claim is that general type of $L'/F'$ implies general type of $S/N$.

The proof equips $S$ with its $F'$-algebra structure by composing the original inclusion $F'\to L'$ with $g$. This makes $g$ an $F'$-embedding. Inside $S$ form
$$
M=g(F')N.
$$
This is an intermediate field over the newly specified copy of $F'$, not an assertion that $F'\subseteq N$. The images of $k$ and all generators of $F'$ are algebraic over $N$, so the entire image of $F'$ belongs to the relative algebraic closure of $N$ in $S$. The field $M$ is contained in that algebraic closure as well. Hence $M/N$ is algebraic.
The extension $S/M$ is finitely generated because $S/N$ is, and it is algebraic over $M(g(L'))$ because the latter field contains $N(g(L'))$. The supplied general-type base-change result gives general type of $S/M$. For descent from $M$ to $N$ the source uses the identity embedding of $S$ and the equality
$$
\operatorname{trdeg}_N S
=\operatorname{trdeg}_N M+\operatorname{trdeg}_M S
=\operatorname{trdeg}_M S.
$$
The general-type descent theorem therefore gives general type of $S/N$. This separates the two imported results and exhibits the algebraic base extension on which their consecutive use depends.

**Equality of parameter relations.** In [P.M87110 422–443](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L422-L443), original `w549969`, the top valuation ring is used with the following explicit verification of the Gauss condition. A nonzero element and its inverse both belong to the top ring, so its valuation is one. For the zero polynomial the Gauss maximum over the empty support is zero, and the evaluation is zero. For a nonzero polynomial in the independent tuple $y$, its evaluation is nonzero; every support coefficient is also nonzero, so both sides of the Gauss formula are one. The equal parameter kernels give the parameter equivalence for this ring. Applying `fin` then gives equality of the full combined evaluation kernels.
The embedding `lift'` is applied to the full specialized generators. Generation over $k$ follows from generation of $F'$ by $p$ and of $L'$ over $F'$ by $w'$, by first including all base-field elements and then the fibre generators (P.M87110 313–320, 416–419). The resulting $g:L'\to L$ has $g(p_j)=\eta_j$ and $g(w'_o)=w_o$, with the field inclusions understood. With $N=F$, the base-change helper applies: $F(g(L'))=L$ because it contains every $w_o$, and the images of the parameters already belong to $F$. There is no nontrivial residue specialization in this branch.

**Compatibility of the two residue fields.** In the strict branch, the map of valuation rings need not be an inclusion of rings in the same field. In [P.M87110 335–349](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L335-L349), let $O_F$ be the preimage of $O$ under $F\to L$. Take local maps $\varphi_F:O_F\to S_F$ and $\varphi:O\to S$ to fields, with $\varphi_F$ surjective. A local map to a field kills exactly the nonunits: a unit cannot map to zero, and locality implies that an element whose image is a unit is a unit itself. In a valuation ring this is precisely the equivalence between zero image and valuation strictly less than one.
If $b\in\ker\varphi_F$, its valuation is strictly less than one in $O_F$. Equivalence of the restricted valuation with the original one gives the same strict inequality for its image in $O$, and thus $\varphi(b)=0$. Surjectivity and this kernel inclusion give the unique induced field homomorphism
$$
\iota:S_F\longrightarrow S,\qquad
\iota(\varphi_F(b))=\varphi(b)\quad(b\in O_F),
$$
where the embedding $O_F\to O$ is understood on the right. The map is injective because it is a unital homomorphism of fields. In the application both local maps agree with the corresponding structure maps on $k_2$, so the identity also makes $\iota$ a $k_2$-embedding. This is the residue compatibility used in lines 494–506.

**The combined adapted basis.** In [P.M87110 454–477](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L454-L477) the adapted basis $t$ of $F/k_2$ has distinguished index $i$. The Gauss extension of its valuation to $L$ along $y=w\circ\mathrm{some}$ gives a ring $O$ whose preimage in $F$ is $O_F$. Each $y_s$ has valuation one by applying the Gauss formula to the coordinate polynomial $X_s$. The polynomial $R_\eta$ is nonzero: if all its coefficients vanished, the forward parameter-kernel inclusion would make all coefficients of $R_p$ vanish. Since $R_\eta(w)=0$, the tuple $w$ is dependent over $F$. Thus $y$ is a transcendence basis of $L/F$, by the option-basis lemma P.M87110 288–294. The tower-basis theorem now makes $(t,y)$ a transcendence basis of $L/k_2$.
To prove adaptedness of $(t,y)$, take a nonzero polynomial over $k_2$ avoiding the distinguished variable of $t$. The renaming lemma [P.M76575 294–313](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76575.lean#L294-L313) rewrites it as a nonzero polynomial in $y$ and the coordinates of $t$ other than $i$. In this argument the nonzero polynomial before renaming is guaranteed by injectivity of the variable inclusions. Regard it as a polynomial in $y$ with coefficients in the polynomial ring in those remaining $t$ coordinates. All the coefficient evaluations belong to $O_F$, and at least one nonzero coefficient polynomial has valuation one by adaptedness of $t$. The unit-coefficient version of the Gauss formula (P.M87110 398–404) makes the full evaluation a unit. The distinguished coordinate still has valuation less than one because the valuation restricts to $O_F$. This proves adaptedness without applying the base adaptation theorem to an arbitrary larger basis.

**The base and generation hypotheses in the residue field.** Write $\bar t_j=\varphi(t_j)$ for $j\ne i$, and $\bar y_s=\varphi(y_s)$. The adapted-basis input identifies $(\bar t_{j\ne i},\bar y)$ as a transcendence basis of $S/k_2$ and gives finite generation of that field. Let $N=k_2(\bar t_j:j\ne i)\subseteq S$. The full kernel equivalence, combined with compatibility of polynomial evaluation and reduction, gives the embedding $g:L'\to S$ with
$$
g(p_j)=\varphi(\eta_j),\qquad g(w'_o)=\varphi(w_o).
$$
For the base-change helper it remains to prove algebraicity of $g(p_j)$ over $N$. Apply the adapted-basis input separately to $O_F$ and its residue field $S_F$. The residual field $S_F$ is algebraic over the field generated by $k_2$ and the residues of the nondistinguished $t$ coordinates. In particular each $\varphi_F(\eta_j)$ is algebraic over it. The compatible embedding $\iota$ maps that coefficient field into $N$, by its identity on $k_2$ and the identities on each residual coordinate. Transport the algebraic relation along $\iota$ to deduce algebraicity of $\iota(\varphi_F(\eta_j))=g(p_j)$ over $N$.
For the other algebraicity condition, $N(g(L'))$ contains all the $\bar t_{j\ne i}$ because they belong to $N$, and all the $\bar y_s$ because they are images of the independent fibre generators under $g$. Thus it contains the entire residual transcendence basis over $k_2$, so $S$ is algebraic over it. This is the use of the residual basis at lines 491 and 507–510.
The helper gives general type of $S/N$; the final imported specialization result [P.M57935 8–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57935.lean#L8-L12), original `w860388`, applies to the adapted combined basis, the surjective local map and the chosen nondistinguished residues. Its conclusion is general type of $L/F$. It is a separate earlier input of `w277558`, not a consequence of the kernel equivalence alone. Compare [reading base change](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L63-L93) and [reading residue specialization](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L450-L515).

### Why an adapted basis gives a discrete valuation and a residual basis

The adapted-basis input invoked at P.M87110 454 and 477 is the theorem [P.M80735 59–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80735.lean#L59-L76), original `w102785`. It uses the definition P.M32657 22–23 with a finite transcendence basis $u$ of the finitely generated extension $K/k$ and a distinguished coordinate $u_i$. The assumptions say $v(u_i)<1$ and that every nonzero polynomial not involving $i$ evaluates to a unit. They do not assert that the given valuation is discrete. The following dimension argument supplies that conclusion and the description of the residue field.

**Remove the distinguished variable from a relation.** In [P.M45332 9–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L9-L50), `split` decomposes any polynomial $P$ as
$$
P=X_i Q+\operatorname{rename}(R)
$$
with $R$ a polynomial indexed only by the coordinates other than $i$. The proof is by polynomial induction, distributing addition and splitting multiplication by a variable according to whether that variable equals $i$. The separate evaluation lemma puts every polynomial value in $O$ when the coordinates and base scalars belong to $O$.
Suppose $u_i\ne0$, $x_j\in O$ for a finite family, and
$$
\sum_j P_j(u)x_j=0,\qquad P_{j_0}\ne0.
$$
Apply the decomposition to every $P_j$. Then
$$
\sum_j R_j(u_{l\ne i})x_j=-u_i\sum_jQ_j(u)x_j.
$$
If some $R_j\ne0$, the right-hand sum after removing $u_i$ is integral. Therefore the valuation of the left-hand side is at most $v(u_i)$, as required by `v040221`.
If every $R_j=0$, cancel the nonzero $u_i$ in the relation to obtain $\sum_j Q_j(u)x_j=0$. The coefficient $Q_{j_0}$ is nonzero and is a proper divisor of $P_{j_0}$ by the nonunit $X_i$. The source applies well-founded induction on this divisibility relation for the fixed index $j_0$. This handles the possibility that arbitrarily many powers of the distinguished variable initially divide the coefficients, without choosing a bound on their degrees.
For a single element $x_0=1$, this lemma proves algebraic independence of $u$ whenever $u_i\ne0$, $v(u_i)<1$ and all nonzero polynomials in the other variables have valuation one (P.M45332 52–58). Indeed a nonzero polynomial relation would give a nonzero $R_0$ with $1=v(R_0(u_{l\ne i}))\le v(u_i)<1$.

**Replace the distinguished coordinate.** In [P.M80735 22–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80735.lean#L22-L57) the injective variable inclusion of the complement of $i$ identifies its nonzero polynomial evaluations with unit evaluations from the adaptedness hypothesis. Constants and coordinate variables show that $k\subseteq O$ and all $u_j\in O$. Now replace $u_i$ by any $\pi\ne0$ of valuation less than one. The other coordinates are unchanged. The preceding independence criterion proves independence of the new tuple; it has the same size as the original transcendence basis and hence is also a basis. A polynomial avoiding $i$ has the same evaluation before and after the replacement, as the evaluation congruence on its variable set proves. This yields adaptedness for the new tuple, with the same distinguished index. No uniformizer hypothesis on $\pi$ is needed for this lemma.

**Use finite degree to obtain short valuation relations.** Let $d=[K:k(u)]$. The extension is finite because $K/k$ is finitely generated and $K/k(u)$ is algebraic. For $n=d+1$, any $n$ elements $x_j$ of $O$ are linearly dependent over $k(u)$. Linear independence over the coordinate algebra $k[u]$ would imply linear independence over its fraction field $k(u)$, so the same family is dependent over $k[u]$. This provides polynomial coefficients $P_j$, at least one nonzero, satisfying the relation above.
The lemma `dim` in [P.M45332 60–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L60-L79) applies `v040221` and obtains, for every such family, coefficients in the remaining variables satisfying
$$
\exists j\ (R_j\ne0),\qquad
v\!\left(\sum_jR_j(u_{l\ne i})x_j\right)\le v(u_i).
$$
The constant $n$ depends on the field degree for the particular chosen basis. It need not be a single degree bound for every replacement of $u_i$.

**Finiteness of value intervals.** The value group of the valuation associated to the subring is equipped with a surjective valuation map. In [P.M45332 81–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L81-L102), suppose infinitely many values satisfy $v(u_i)<\gamma\le1$. Choose $n$ distinct such values and elements $x_j$ with precisely these values. The elements are integral, so the relation from `dim` applies. Among indices with $R_j\ne0$, choose an index $a$ with maximal $v(x_a)$. Each nonzero coefficient evaluation has valuation one, while every zero coefficient has valuation zero. Therefore $R_a(u_{l\ne i})x_a$ has strictly larger valuation than every other summand. The equality clause in the nonarchimedean sum lemma gives
$$
v\!\left(\sum_jR_j(u_{l\ne i})x_j\right)=v(x_a)>v(u_i).
$$
This contradicts the relation bound. Thus the interval is finite.
Given an arbitrary $t\ne0$ with $v(t)<1$, first replace $u_i$ by $t$ using P.M80735 46–57 and repeat this argument for the replaced basis. This proves finiteness of $\{\gamma:v(t)<\gamma\le1\}$ for every such $t$; the use of replacement is essential to the quantifier in `w630540`.

**Principal ideals and a uniformizer.** Given a subset $T\subseteq O$ with a nonzero element $x$, [P.M45332 104–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L104-L129) chooses an element of maximal value in $T$. If $v(x)=1$, choose $x$. Otherwise restrict to elements with value at least $v(x)$: their values lie in a finite interval including its lower endpoint, so there is a maximum. For a nonzero ideal of $O$, apply this to its underlying set. An element of maximal value divides every element of the ideal inside $O$, by the valuation-ring divisibility criterion. Hence every nonzero ideal is principal, and the zero ideal is principal as well. Since the nonzero element $u_i$ is a nonunit, the ring is not a field. This proves the discrete-valuation-ring conclusion of `w630540`.
Apply the same maximum argument to the set of elements with valuation strictly less than one. The maximizing element is nonzero because its value is at least $v(u_i)>0$. It satisfies exactly the uniformizer predicate of P.M32657 24: nonzero, valuation less than one, and maximal value among all elements of value less than one. Replacement by this element preserves adaptedness. The proof of the additional Jacobian determinant bound (P.M32657 45 and P.M38759 95) in P.M80735 72–74 uses the earlier theorem P.M80735 9–17 and the one-dimensional valuation lemma there; the specialization argument uses neither that estimate nor a new derivation choice.

**A finite extension of the residual rational function field.** For a surjective local homomorphism $\varphi:O\to S$ over $k$, write $\bar u_j=\varphi(u_j)$ for $j\ne i$. Polynomial induction in [P.M45332 131–167](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L131-L167) verifies that evaluating any polynomial in these residues is the image of its integral evaluation at the original tuple. Nonzero polynomials at the original remaining coordinates evaluate to units, which cannot map to zero. Hence the residues are algebraically independent over $k$.
Use the relation supplied by `dim` for $n=d+1$ integral elements. Its valuation is at most $v(u_i)<1$. If $S$ had an independent family of $n$ elements over $k(\bar u_{j\ne i})$, surjectivity would lift it to such integral elements $x_j$. Reduction of the relation gives
$$
\sum_j R_j(\bar u_{l\ne i})\varphi(x_j)=0.
$$
At least one coefficient is nonzero by the independence of the residues and the nonzero-polynomial condition on the relation. This contradicts the supposed independence. Thus $[S:k(\bar u_{j\ne i})]<n$, in particular this extension is finite.
The field generated by the residues is finitely generated over $k$, so $S/k$ is finitely generated as well, and algebraicity over that generated field upgrades the independent residue tuple to a transcendence basis. This proves the last clause of P.M32657 44–47 used in the specialization argument for both $O_F$ and $O$. See [reading relation, valuation and residue arguments](../Edition/P/AdditionalResults/A/AdaptedBasesAndDiscreteValuations.lean) and [reading adapted-basis assembly](../Edition/P/AdditionalResults/V/ValuationAdaptedBasisProperties.lean#L28-L82).

### Following the earlier residue-to-general-type theorem

The last input of the specialization proof is itself assembled from earlier results. In P.M57935 13 and [P.M27670 7–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27670.lean#L7-L8), the theorem `w448930` obtains the predicate P.M57935 8–12 from adapted-basis properties, stability of general type under base change, descent of general type, and `FieldExtensionTransfer`. It calls `w265582` in P.M68301 rather than proving a new property of an arbitrary specialization. The following details explain this dependency and the role of finite generation in the call.

**Comparison inside a common ambient field.** The comparison uses [`mid` in P.M68301 25–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L25-L51) and [`swap` in P.M68301 127–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L127-L133). In `swap` both $k_1$ and $k_2$ have characteristic zero. Let $K_1/k_1$ and $K_2/k_2$ embed into $E$ with a common coefficient field $F\subseteq E$ containing the images of both bases. The embeddings are compatible with the specified coefficient maps. Assume $K_2/k_2$ is finitely generated, a tuple $y$ is a transcendence basis of $K_2/k_2$ and its image is a transcendence basis of $E/F$. Assume also that $f_2(y)$ is contained in $f_1(K_1)$, and $f_1(K_1)$ is contained in $F(f_2(K_2))$.
Set $T=F(f_2(K_2))$ and restrict both embeddings to $T$. A finite generating set of $K_2/k_2$ maps to a generating set of $T/F$, so that extension is finitely generated. The basis $f_2(y)$ lies in $F(f_1(K_1))$; consequently $T$ is algebraic over $F(f_1(K_1))$. The equality of basis cardinalities gives
$$
\operatorname{trdeg}_F T=\operatorname{trdeg}_{k_2}K_2.
$$
The first imported general-type theorem transfers general type from $K_1/k_1$ to $T/F$, using algebraicity over the image-generated field. The second descends it to $K_2/k_2$, using generation of $T$ by $F$ and the image of $K_2$ and the displayed equality of transcendence degrees. These are the two separate applications in `swap`; the mere existence of two embeddings in $E$ does not suffice.

**Remove the nondistinguished base variables.** In [P.M68301 257–309](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L257-L309), original `w265582`, write $k\subseteq\Omega\subseteq R$ for the tower, $t$ for the base transcendence basis of $\Omega/k$, $i$ for its distinguished index, and $y$ for the fibre coordinates. The adaptedness of $(t,y)$ gives the finite-generation conclusion and the residual transcendence basis in $S$. Introduce
$$
k_1=k(\bar t_j:j\ne i)\subseteq S,\qquad
k_2=k(t_j:j\ne i)\subseteq\Omega.
$$
The residues $\bar t_j$ and $\bar y$ together form an independent tuple over $k$. For a quotient $P(t_{j\ne i})/Q(t_{j\ne i})$ with $Q\ne0$, the denominator has valuation one and the numerator is integral. The zero-polynomial denominator branch gives zero under the field division convention. Hence the whole field $k_2$ maps into $O$, and reduction defines a field embedding of $k_2$ in $S$ over $k$. Its image lies in $k_1$, because the image of each generator is the corresponding residue. The proof constructs the algebra structures explicitly from this map; it does not identify the original base variables with their residues inside $R$.
The tuple $\bar y$ is a transcendence basis of $S/k_1$: independence follows by separating the independent combined residual tuple into the two blocks, and algebraicity follows from the full residual basis. It is also a basis of $S/k_2$ for the newly defined coefficient map. Independence restricts from $k_1$ to $k_2$, while algebraicity follows because the residues of all nondistinguished base coordinates are already images of $k_2$.
Apply `swap` with the common coefficient field $k_1$ and both ambient embeddings the identity of $S$. The two transcendence-basis statements and finite generation show that general type of $S/k_1$ implies general type of $S/k_2$.

**Reduce to a single base parameter.** The lemma [P.M68301 56–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L56-L82), original `v255836`, proves independence of a tuple formed from integral lifts of independent residues and one nonzero element $a$ of valuation less than one. First the polynomial evaluation identity under reduction implies that every nonzero polynomial in the lifts evaluates to a unit. If $a$ were algebraic over their generated algebra, the nonzero-element algebraicity lemma would give $a b=c\ne0$, with $b$ in the algebra obtained by adjoining $a$ and $c$ in the original generated algebra. Since the algebra of the lifts and $a$ lie in $O$, $b\in O$. The value of $ab$ is less than one, whereas $c$ is a unit, a contradiction.
Apply this with base $k_2$ and $a=t_i$. The tuple $(t_i,y)$ is independent over $k_2$. Algebraicity of $R$ over its generated field follows from the original basis $(t,y)$: all the omitted $t_j$ lie in $k_2$. Thus it is a transcendence basis of $R/k_2$. Likewise $y$ is a transcendence basis of $R/\Omega$, by independence of $(t,y)$ and the fact that $\Omega$ is algebraic over $k(t)$ (P.M68301 187–193). In particular the distinguished coordinate is the only remaining base parameter over $k_2$. It is killed by the local residue map. These are the basis and vanishing hypotheses of `v579514` in lines 200–256, now with $k_2$ in place of $k$.

**Descend the finite set of required lifts to algebraic-number coefficients.** For the one-parameter argument, temporarily use $k$ for its coefficient field, write $a$ for the distinguished parameter, and retain the independent tuple $y$. The residual extension $S/k$ is finitely generated. Choose a finite generating set $G$ and integral lifts $b_g$ by surjectivity of the residue map. The field $R$ is algebraic over $k(a,y)$. The lemma [P.M68301 83–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L83-L95), original `v804236`, chooses a transcendence basis of $k/\mathbb Q$ and combines it with $(a,y)$. The finite-character property of algebraic dependence applied to the finite set of lifts produces a finite subfamily $s$ from that basis of $k/\mathbb Q$ such that every $b_g$ is algebraic over the algebra generated by $(a,y,s)$ over $\mathbb Q$.
The lemma in lines 96–98 gives independence of $(a,y,s)$ over the algebraic-number field once the indicated embeddings into a common characteristic-zero field have been fixed. It uses independence of $s$ over $\mathbb Q$ and independence of $(a,y)$ over $k$, then extends the base by an algebraic extension of $\mathbb Q$. This is why the auxiliary algebraic-number coefficient field does not destroy independence.

Pass to $E=\overline R$, and use [P.M68301 99–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L99-L103) to extend the valuation-ring map to a valuation subring $V$ of $E$ with a homomorphism $\xi:V\to\overline S$. The zero kernel test is $\xi(b)=0$ exactly when $v_V(b)<1$. This is obtained by applying the original valuation-extension theorem to the image of $O$ in $E$; in particular no surjectivity of $\xi$ onto all of $\overline S$ is assumed.
Inside $E$ put
$$
\Omega_1=\overline{\mathbb Q}(a,s),\qquad
L_1=\Omega_1(y,b_g:g\in G).
$$
Here $\overline{\mathbb Q}$ denotes the specified embedded algebraic-number field. The relative algebraic closure $F$ of $\Omega$ in $E$ contains $\Omega_1$: it contains $a,s$ and the algebraic-number field, whose elements are algebraic over $\Omega$. The tuple $y$ is independent over $F$, hence over $\Omega_1$. The finite-lift algebraicity statement implies $L_1/\Omega_1(y)$ is algebraic. Therefore $y$ is a transcendence basis of $L_1/\Omega_1$ and also of $F(R)/F$. The displayed generators show finite generation of $L_1$ over $\overline{\mathbb Q}$.
Restrict $\xi$ to the preimage valuation ring of $L_1$. Each generator of $G$ in $S$ remains in its image after embedding into $\overline S$, because its lift was included in $L_1$. The original coefficient map is respected on the chosen $s$, and the distinguished parameter is killed. The construction in P.M68301 205–256 supplies precisely the data for `low`, after which `swap` transfers general type of $L_1/\Omega_1$ back to $R/\Omega$ via the common field $F$ inside $E$.

**Apply the remaining field-extension input.** In [P.M68301 135–184](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L135-L184), the auxiliary field $L_1$ has the combined basis $(a,s,y)$ over the embedded algebraic-number field. The nondistinguished coordinates have images in $\overline S$ given by $s$ and the independent residual tuple $\bar y$. Their joint independence over that algebraic-number field follows from the same tower independence argument. A polynomial avoiding $a$ thus evaluates to a unit, by P.M68301 56–70; the nonzero parameter $a$ has value less than one. This gives adaptedness of the displayed combined basis.
Take the actual residue field $S_1$ of the restricted valuation ring. The map to $\overline S$ factors through a field embedding $\rho:S_1\to\overline S$ because its zero kernel is the maximal ideal. The adapted-basis theorem gives finite generation of $S_1$ and the transcendence basis formed by the residues of $s$ and $y$. Set $C=\overline{\mathbb Q}(\bar s)\subseteq S_1$ with the residue-field coefficient structure. Its image under $\rho$ lies in the relative algebraic closure $F_S$ of $k$ inside $\overline S$; the images of the $\bar s$ are the chosen $s\in k$. The image of the tuple of residual $y$ coordinates is the tuple $\bar y$ in $S$, which is a basis over $k$, and is a basis over $F_S$ in the algebraic closure by algebraic base extension.
Every element of $S$ belongs after embedding to $F_S(\rho(S_1))$, since $k$ lies in $F_S$ and all generators in $G$ have lifts in the restricted valuation ring. Apply `swap` to $S/k$ and $S_1/C$, with common coefficient field $F_S$, to deduce general type of $S_1/C$. The supplied `FieldExtensionTransfer` input now gives general type of $L_1/\Omega_1$ from this residual assertion and the adapted basis. This is the call at P.M68301 164. In particular the field-extension input remains a genuine earlier theorem in the dependency chain; the finite coefficient descent does not replace it.
See [reading residue-to-general-type argument](../Edition/P/AdditionalResults/G/GeneralTypeDescentAlongValuations.lean#L133-L315) and [reading assembly](../Edition/P/AdditionalResults/G/GeneralTypeDescentAssembly.lean#L12-L13).

### Selecting a point on a prescribed minimal prime

The auxiliary input `MinimalPrimeBoundedPoints` (P.M16746 42–43) is used at P.M93940 25–26 to obtain bounded subfield generators. Its proof is [P.M02556 173–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L173-L230), original `v044035`. Let $K$ be an uncountable algebraically closed field over $\overline{\mathbb Q}$. Take finite index sets $\iota,\pi$ for the parameters and points with $|\iota|+|\pi|\le s$. The set $S\subseteq K^\iota\times K^\pi$ must be invariant under the bounded vanishing tests of P.M33179 27–28. If two tuples have the same vanishing polynomials among those over $\overline{\mathbb Q}$ satisfying `productCoeff s`, either both belong to $S$ or neither does.

Fix $\kappa\in K^\iota$ and write $A=\{p:(\kappa,p)\in S\}$. In this paragraph $I(p)$ is the kernel of evaluation at $p$ for polynomials over $K$. For each minimal prime $\mathfrak q$ of the vanishing ideal of $A$, the conclusion chooses **one** point $p\in A$ with $\mathfrak q\subseteq I(p)$. Each coordinate $p_l$ has a bounded polynomial relation over the parameters, with a witness of nonvanishing when just the distinguished variable is changed. The conclusion does not require $I(p)=\mathfrak q$.

The component-isolating lemma [P.M02556 55–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L55-L77) (original `v709014`) uses the fibre-ideal bound $B=U(9,s)$. For each other minimal prime $\mathfrak r$, choose a polynomial of degree at most $B$ in $\mathfrak r\setminus\mathfrak q$. If every bounded-degree generator of $\mathfrak r$ belonged to $\mathfrak q$, minimality would force equality. For $\mathfrak r=\mathfrak q$, use $1$. Their product $f$ has degree at most $D=B^2$, is outside $\mathfrak q$, and hence is nonzero somewhere on $A$. If $f(p)\ne0$ for $p\in A$, a minimal prime contained in $I(p)$ must be $\mathfrak q$, since the factor for any other minimal prime would vanish. This proves the required inclusion.

#### The bounded-section construction and the non-freeness test

Here are the auxiliary steps behind the use of the bounded-section
lemma in P.M02556 173–230. Write $k_0=\overline{\mathbb Q}$,
$\mathcal P_h(J)$ for the polynomials on a finite index set $J$
satisfying the original size predicate `productCoeff h`,
and $z\sim_h z'$ for agreement on their vanishing tests.
A set invariant under this equivalence is called a section-defect
set at $h$ in the source. This condition concerns bounded tests,
not equality of the full polynomial evaluation kernels.

**Operations on bounded tests (P.M02556 14–18, 36–41).**
The lemma `w392549` restricts the relation $z\sim_h z'$
along an injective coordinate map $i:J\to J'$.
For a test $P$ on $J$, its renaming along $i$ has the
same size bound, using $1\le h$.
The evaluation of the renamed polynomial at $z$ is the
evaluation of $P$ at $z\circ i$, and likewise for $z'$.
Consequently the inverse image of a section-defect set
under this coordinate restriction is again invariant at $h$
(`w099961`). The complement is invariant by symmetry
of the equivalence (`w413520`).
For $h\ge2$, the coordinate equality $z_i=z_j$ is itself
an invariant condition (`w873941`): the polynomial
$X_i-X_j$ has degree at most one, and its coefficients are
among $0,1,-1$. The source verifies the size predicate also
when $i=j$, in which case the polynomial is zero.

**Free coordinates and the finite exceptional set.**
In [P.M02556 19–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L19-L35), a coordinate $l$ of $z$
is free at $h$ if every $P\in\mathcal P_h(J)$ vanishing at $z$
still vanishes at every replacement of the $l$-th value.
The definition only speaks about tests that are zero at $z$.
To preserve the other tests, the source uses `v852754`.
For a fixed polynomial $P$ with $P(z)\ne0$, specialize
all variables other than $X_l$ at the coordinates of $z$,
and leave $X_l$ as the univariate indeterminate $Y$.
Call the resulting polynomial over $K$ $Q_P(Y)$.
Composition of the two evaluations gives
$
Q_P(a)=P(z[l\leftarrow a]).
$
In particular $Q_P(z_l)=P(z)\ne0$, so $Q_P$ is nonzero.
Its zero set is finite.
If the family of size-$h$ tests is finite, form the set
$
E_l=\bigcup_{\substack{P\in\mathcal P_h(J)\\P(z)\ne0}}
\{a\in K:Q_P(a)=0\}.
$
It is a finite union of finite root sets.
For a replacement $a\notin E_l$, any test previously nonzero
stays nonzero, by the definition of $E_l$.
Any test previously zero stays zero by freeness.
Thus the full bounded equivalence $z\sim_h z[l\leftarrow a]$
holds outside $E_l$.
This is the lemma `w196953.fin`.
The exceptional set depends on the tuple and the coordinate;
the source requires neither a uniform list of exceptions
nor an explicit cardinal bound on this set.

**Finiteness even when the isolating polynomial varies.**
The following observation in [P.M02556 43–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L43-L53),
`v939934`, is used after projection in the final argument.
For an arbitrary set $A\subseteq K^J$ with finite $J$, put
$
D_A(f)=\{x\in A:f(x)\ne0\},\qquad
\mathfrak a=\{f\in K[X_J]:D_A(f)\text{ is finite}\}.
$
The source equips $\mathfrak a$ with the structure of an ideal:
$D_A(0)$ is empty, $D_A(f+g)$ lies in
$D_A(f)\cup D_A(g)$, and $D_A(cf)$ lies in $D_A(f)$
for any polynomial multiplier $c$.
The polynomial ring in the finite variable set is Noetherian.
Take a finite generating set $f_1,\ldots,f_m$ of $\mathfrak a$.
A point $p\in A$ outside every $D_A(f_i)$ has evaluation
kernel containing all the generators, hence all of $\mathfrak a$.
It cannot have $f(p)\ne0$ for any $f\in\mathfrak a$.
Consequently
$
\{p\in A:\exists f,\ p\in D_A(f),\ D_A(f)\text{ finite}\}
\subseteq\bigcup_{i=1}^m D_A(f_i).
$
The right-hand side is finite.
Notice that $A$ need not itself be finite or closed,
and the polynomial certifying membership on the left may
vary with the point.

**A bounded tuple of free natural constants.**
In [P.M02556 88–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L88-L121), fix a parameter tuple
$x:\sigma\to K$, an auxiliary index set $\tau$, and suppose
that the size-$h$ test family on $\sigma\sqcup\tau$ contains
at most $N$ polynomials. The goal of `w623496` is to choose
$b:\tau\to\mathbb N$ with each $b_l\le Nh$,
such that all the auxiliary coordinates of $(x,b)$ are free
at $h$ simultaneously.
Here and below a natural constant is mapped into $K$.

For each test $P$, use partial evaluation
$
R_P(Y)=P(x,Y)\in K[X_\tau].
$
The composition identity in lines 93–95 gives
$R_P(y)=P(x,y)$ for every $y$.
The total degree of $R_P$ is at most the original total degree:
in each monomial, substituting a constant for a parameter
variable replaces its contribution to degree by zero, while
leaving each remaining variable's exponent unchanged.
Applying the degree bounds to the finite monomial sum
gives $\deg R_P\le\deg P\le h$.

Discard the tests with $R_P=0$ as polynomials and take
$
H(Y)=\prod_{\substack{P\in\mathcal P_h(\sigma\sqcup\tau)\\R_P\ne0}}
R_P(Y).
$
This product is nonzero because the coefficient ring is a field.
Its total degree is at most $Nh$ by the number of retained tests
and the bound on each factor.
In particular, its degree in each variable is at most $Nh$.
The map from natural numbers into $K$ is injective:
$K$ contains $k_0$ and has characteristic zero.
The grid $\{0,1,\ldots,Nh\}^\tau$ therefore has $Nh+1$
distinct values available for each coordinate.
If $H$ vanished everywhere on this product of finite sets,
the polynomial evaluation lemma used at line 112 would give
$H=0$, since every individual variable degree is smaller
than the size of its corresponding set.
This contradiction chooses a tuple of natural constants
$b$ at which $H$ is nonzero.

Now if a size-$h$ test vanishes at $(x,b)$ and its partial
evaluation $R_P$ were nonzero, it would be a factor of $H$
vanishing at $b$. Thus $R_P=0$ as a polynomial.
Any replacement of one auxiliary coordinate still has the
same parameter tuple $x$, so the test continues to vanish.
This gives the claimed freeness for every auxiliary coordinate
with one common choice of $b$.
The proof does not choose the constants successively using
the exceptional sets of the previous lemma.

**Projecting predicates and transporting freeness.**
For [P.M02556 124–134](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L124-L134) the field is also
algebraically closed. The equivalence-extension input
allows a witness $w$ attached to one tuple $z$ to be
replaced by a witness $w'$ attached to $z'$:
under the total coordinate-count bound,
$
z\sim_{U(9,h)}z'
\quad\Longrightarrow\quad
(z,w)\sim_h(z',w')
$
for some $w'$ and each given $w$.
Thus projection of a section-defect set at $h$ is invariant
at $U(9,h)$ (`w796031`).

The freeness predicate itself is invariant at $U(9,h)$
when $|J|+1\le h$ (`w032519`).
To see the direction of the argument, let $z$ be free
at coordinate $l$ and $z\sim_{U(9,h)} z'$.
Take a test $P$ of size $h$ vanishing at $z'$, and an arbitrary
replacement $w=z'[l\leftarrow a']$.
By weakening the bounded equivalence, $P(z)=0$.
Apply equivalence extension in the direction from $z'$ to $z$
with the single extra value $a'$.
It gives an extra value $a$ at $z$ and equivalence at $h$
of the two enlarged tuples $(z',a')$ and $(z,a)$.
The injection from $J$ into $J\sqcup\{\ast\}$ that sends $l$
to the new index and every other coordinate to its old index
restricts this equivalence to
$
z'[l\leftarrow a']\sim_h z[l\leftarrow a].
$
Freeness of $z_l$ gives $P(z[l\leftarrow a])=0$.
Transfer the vanishing through the last equivalence to $w$.
This is why the proof needs one extra index rather than simply
applying the old equivalence to arbitrary replacements.

The cardinality estimate `w361913` comes from the supplied
polynomial-closure-properties input with the second index set
empty: if $|J|\le h$, then
$|\mathcal P_h(J)|\le U(1,h)$.
This input supplies the finite test family used in the
following construction.

**Sections with maximal coordinate constraints.**
The lemma `v537254` in [P.M02556 136–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L136-L168)
starts with $S\subseteq K^{\sigma\sqcup\tau}$ invariant at $h$
and the inequality $|\sigma|+2|\tau|+2\le h$.
For $I\subseteq\tau$, define a set of triples by
$
T_I=\{(y,b,p):(y,p)\in S,\ p_l=b_l\text{ for }l\in I\}.
$
The map dropping the middle coordinate block is an injective
reindexing of the retained coordinates.
The equalities $p_l=b_l$ are bounded tests, so $T_I$ is
invariant at $h$ by the preceding closure lemmas.
Its projection
$
D_I=\{(y,b):\exists p,\ (y,b,p)\in T_I\}
$
is invariant at $U(9,h)$.
The source constructs $G_I\subseteq T_I$ by adding two conditions:
every $b_l$ in $(y,b)$ is free at $U(9,h)$, and
$(y,b)\notin D_{I\cup\{l\}}$ for every $l\notin I$.
The second condition is maximality of the set of imposed
equalities for that fixed pair $(y,b)$.

All three conditions defining $G_I$ transfer under
equivalence at $U(18,h)$.
For the first condition weaken the tests to $h$.
For freeness use the just-proved freeness invariance at
$U(9,U(9,h))$, bounded by $U(18,h)$.
For the maximality conditions use the complement of each
projected set $D_{I\cup\{l\}}$, invariant at $U(9,h)$,
and restrict the full triple to its first two blocks.
These are the three components of the first conclusion of
the lemma, at lines 150–154.

Fix $(y,b,p)\in G_I$.
For every $l$, freeness and finiteness of the test family
give a finite exception set $E_l$ as above, at $U(9,h)$.
Consider any point $p'$ of the section
$
A_I(y,b)=\{p':(y,p')\in S,\ p'_j=b_j\text{ for }j\in I\}.
$
The source proves $p'_l\in E_l\cup\{b_l\}$ for every $l$.
Suppose instead that $p'_l\notin E_l\cup\{b_l\}$.
Then $l\notin I$.
Replace the middle value $b_l$ by $p'_l$, writing the
new middle tuple as $b'$.
Freeness outside the exception set gives
$(y,b)\sim_{U(9,h)}(y,b')$.
All equalities for indices in $I$ are still satisfied by $p'$,
since none of them uses the changed coordinate.
The extra equality at $l$ holds by construction.
Thus $(y,b')\in D_{I\cup\{l\}}$ with witness $p'$.
Invariance of this projection transfers membership back to
$(y,b)$, contradicting the defining maximality of $G_I$.
Therefore
$
A_I(y,b)\subseteq\prod_{l\in\tau}(E_l\cup\{b_l\}).
$
The product is finite. This proves the finite-section
conclusion without assuming that the original fibre of $S$
at $y$ is finite.

For the existence conclusion, suppose $y$ has a witness in $S$.
Use the bounded-natural-constants lemma at $U(9,h)$
on the pair $(y,b)$.
The cardinal bound on the tests is $U(1,U(9,h))=U(10,h)$,
so the selected constants satisfy
$b_l\le U(10,h)U(9,h)$.
Choose an inclusion-maximal $I$ among the finite subsets
of $\tau$ for which $D_I$ contains $(y,b)$.
The empty set is feasible because the fibre is nonempty.
A witness $p$ for the maximal set then belongs to $G_I$,
by the already established freeness and maximality.
This is the existence part at lines 164–168.

**Why the final free-coordinate contradiction uses the original section.**
The point-selection theorem starts by isolating the chosen minimal
prime with a nonzero polynomial $f$ of degree at most $D$.
At [P.M02556 79–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L79-L86), `v010477` writes
$f$ with coefficients indexed by the box
$\Lambda=\tau\to\operatorname{Fin}(D+1)$.
Every monomial in its support lies in this box since each
exponent is bounded by the total degree.
The map from the box into finitely supported exponents is
injective, and assigning the original coefficient to each
box entry (zero off the support) gives the identity
$
f(p)=\sum_{w\in\Lambda}c_w\prod_jp_j^{w_j}.
$
In lines 178–196 the coefficients are treated as variables.
The count $|\Lambda|\le(D+1)^s$ and the sum of exponents
at most $sD$ control the monomials
$C_w\prod_jX_j^{w_j}$ in the enlarged coordinate ring.
The polynomial-closure input bounds the entire sum at
$g=U(1,2(D+1)^s+sD+2s+2)$.
Consequently nonvanishing of the sum is an invariant
condition at $g$, and the finite-section construction applies
to the enlarged family.

The chosen section point has fixed original parameters
$\kappa$, fixed natural constants $b$, and a coefficient
tuple for $f$. In [P.M02556 201–218](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L201-L218)
the source projects a set with variables consisting of the
distinguished value $a$, the pair $(\kappa,b)$, the coefficient
array $c$, and a prospective point $p'$.
The injective coordinate map in lines 204–208 forgets $a$
and puts the retained coordinates into the order
$((\kappa,c),b,p')$ required by $G_I$.
The condition is membership in $G_I$ together with
$a=p'_l$.
Since $G_I$ is invariant at $U(18,g)$, this condition is
also invariant there, using the coordinate equality lemma.
Projection onto $(a,\kappa,b)$ is invariant at
$U(9,U(18,g))\le U(27,g)$.

Suppose the distinguished value $p_l$ were free at $U(27,g)$
in the tuple $(p_l,\kappa,b)$.
The finite exceptional set lemma would give the same
bounded tests for every replacement $a$ outside a finite set.
Projection invariance would therefore produce, for every
such $a$, some coefficient array $c'$ and point $p'$ with
$p'_l=a$ and $((\kappa,c'),b,p')\in G_I$.
The coefficient array is permitted to vary with $a$.
The point $p'$ lies in the fixed section
$
A=\{x:(\kappa,x)\in S,\ x_j=b_j\text{ for }j\in I\}
$
of the original family, and the polynomial given by $c'$
is nonzero at $p'$.
The finite-section conclusion for the enlarged family
says precisely that the part of $A$ on which that polynomial
is nonzero is finite.
By `v939934`, only finitely many points of $A$ can belong
to any finite principal open of $A$.
Their $l$-th coordinate values form a finite set.
This contradicts infinitude of $K$, because every $a$
outside the finite exception set was obtained in this way.
It is not sufficient to apply finiteness to a single
coefficient array: the Noetherian-ideal argument above
is needed for the union over the varying arrays.

Negate the freeness predicate. The witness is a size-$U(27,g)$
polynomial $P$ vanishing at $(p_l,\kappa,b)$, together with
a tuple differing only in the distinguished coordinate
at which $P$ does not vanish.
In lines 221–230 the polynomial substitution sends the
distinguished variable to $X_{\mathrm{none}}$,
the original parameter variables to $X_{\mathrm{some}(i)}$,
and the middle variables to constants $b_j$ in $k_0$.
The size bound on each $b_j$ is $U(10,g)U(9,g)$.
The polynomial-closure substitution bound gives the
new size $U(1,U(27,g)+U(10,g)U(9,g)+1)$.
Composition of evaluation with substitution preserves
both the vanishing at $(p_l,\kappa)$ and the nonvanishing
at the replacement distinguished value.
This yields the separating witness of the original
minimal-prime theorem.

See the [reading free-coordinate and finite-open lemmas](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L20-L59),
[monomial box and bounded constants](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L85-L127),
[projection and finite sections](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L130-L174),
and [point selection and substitution](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L179-L236).

#### Applying the finite sections to the chosen component

In lines 176–200 the proof writes $f$ using a bounded monomial array and treats its coefficients as extra parameters. Apply the bounded-section lemma [P.M02556 136–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L136-L168) to the enlarged family with the condition $f(p)\ne0$. With

$$
g=U(1,2(D+1)^s+sD+2s+2),
$$

it supplies an index subset $I$, natural constants $b_l\le U(10,g)U(9,g)$ and a point $p$ on the selected section. Its section in the enlarged fibre, where the coordinates indexed by $I$ equal $b_l$, is finite. The chosen point still satisfies $f(p)\ne0$, so the inclusion above applies.

For each $l$, lines 201–218 show that the distinguished value $p_l$ is not free for the bounded relations at $U(27,g)$ with the parameters $(\kappa,b)$ fixed. Here free means that every bounded polynomial vanishing at the tuple would continue to vanish after replacing that coordinate by any value. If it were free, all but finitely many replacements would have the same bounded relation tests, by P.M02556 19–35. The projected section condition transfers to these replacements. Each would then occur as the $l$-th coordinate of a point of the fixed section of the original fibre lying in some finite principal open of that section. By [P.M02556 43–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L43-L53), only finitely many such points exist, even though the witnessing principal open may vary. Indeed the polynomials with finite nonzero locus on a set form an ideal, and finitely many generators suffice by Noetherianity. This contradicts infinitude of $K$.

Negating freeness produces a bounded polynomial vanishing at $p_l$ but not at some other distinguished value. In lines 219–230 substitute the constants $b_l$ and keep the parameter variables and distinguished variable. The evaluation identity for this substitution preserves both witnesses. The polynomial-size bound becomes

$$
C(s)=U(1,U(27,g)+U(10,g)U(9,g)+1).
$$

The estimates in [P.M99382 9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99382.lean#L9-L23) give $C(s)\le\operatorname{ackIterate}(7,100^3,s)$. The intermediate indexed bound for $g$ is `Control 7 300 s`, the three subsequent bounds have indices $900,900,901$, and the final composition yields the stated common bound. The bound applies to the chosen point on each minimal prime. Other points of the fibre may have larger degree.

See the [reading proof](../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L179-L236) and [growth assembly](../Edition/P/UniformPoints/G/GradeFunctionGrowthBounds.lean#L14-L28).

### Bounded coefficients for the generators of a general-type subfield

The output of [P.M89462 12–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89462.lean#L12-L32) (original `w352420`, reading `subfield_param_main`) is the predicate `BoundedSubfieldGenerators` in P.M16746 44–46. For a generic tuple $\xi$ of the parameter fibre, let $W$ be a general-type intermediate field contained in $K(\xi)$. The conclusion represents $W$ by at most $N+1$ ratios of evaluations of polynomials over $K$, with a common denominator nonzero at $\xi$. It bounds not only the degrees of those polynomials but the algebraic descriptions of their coefficients over the original parameters $\kappa$.

The proof first applies [P.M87057 74–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L74-L90) (original `v040221`) to replace the ambient field by $K(\xi)$. The same evaluations, regarded in this smaller field, have exactly the original vanishing relations. The restriction of $W$ is isomorphic to $W$ over $K$, so the base-change input transfers its general-type property. The resulting generators lift back along the inclusion into the original ambient field. The remainder of the assembly therefore works with $K(\xi)=L$.

The parameterization lemma P.M87057 178–241 (original `v537254`) supplies finite sets of monomials $V,\tau$, a number $d\le N$, and a coefficient tuple $p_0$. The ratios represented by $p_0$ generate $W$. For any coefficient tuple $p$ in the same bounded polynomial-equivalence class as $p_0$ with $\kappa$ fixed, the lemma supplies a nonzero common denominator, a nonzero defining relation with the distinguished-variable degree bound, and independent coordinates indexed by `some`. The assembly uses the budgets

$$
b=\operatorname{ackIterate}(7,12,s),\qquad
u=U(27,b),\qquad
B=\operatorname{ackIterate}(7,100^4,s).
$$

The combined parameter count and both monomial degree bounds are at most $b$. In lines 21–24 the source uses the indexed `Control` arithmetic to show $b\le B$, $C(u)\le B$, and $2\le B$, where $C$ is the bounding function supplied by the minimal-prime input (P.M16746, original `w681509`). No monotonicity of $C$ is needed.

In lines 25–29, choose a minimal prime $q$ of the vanishing ideal of the bounded equivalence class in the coefficient variables such that $p_0$ lies in its zero locus. This zero locus is irreducible by P.M87057 67–72. The minimal-prime input gives another tuple $p$ in the class, with $q\subseteq I(p)$, and with every coordinate of $p$ satisfying `BoundedAlgebraicOver` at $C(u)$. Thus $p$ and $p_0$ both lie in the chosen irreducible zero locus. The admissibility and defining-relation lemmas verify the hypotheses of `ConstancyOfGeneralTypeSubfields` on this locus. The ratios for $p$ still generate $W$. Thus the replacement bounds the coefficients while preserving the subfield itself.

Finally [P.M87057 40–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L40-L65) converts the coefficient arrays into actual polynomials. For an array $c$ indexed by $V$, the polynomial is

$$
A_c(X)=\sum_{\alpha\in V}c_\alpha X^\alpha.
$$

Its evaluation is exactly the linear combination of the monomial values at $\xi$ used in the ratio presentation. Its total degree is at most the monomial degree bound, and its coefficients are the given entries on $V$ and zero outside $V$. The lemma `fin` uses an embedding $\operatorname{Option}(\operatorname{Fin}d)\hookrightarrow\operatorname{Fin}(N+1)$ and a surjective inverse function to repeat numerator indices if necessary, without changing the range of the ratios. The denominator index remains `none` in the outer option. This preserves its nonvanishing.

In P.M89462 30–32 the coefficient predicate is instantiated at $B$. For zero coefficients the source uses the polynomial $X_{\mathrm{none}}$, which takes the value zero at zero and one at one. For the other coefficients the proof enlarges their supplied algebraic bound from $C(u)$ to $B$. Hence all coefficients, including those absent from the support, satisfy the required predicate. The field equality from the irreducible family is composed with the equality from `fin` to finish the assembly. See the [reading assembly](../Edition/P/UniformPoints/S/SubfieldParametrizationAssembly.lean#L18-L38) and [coefficient conversion and field restriction](../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L46-L96).


### How coefficient replacement bounds the relation degree from below

The parameterization step cited above is [P.M87057 178–241](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L178-L241), original `v537254`, reading `normalize_with_positions`. The argument requires an algebraically closed field $K$ over $\overline{\mathbb Q}$, a compatible extension $L/K$, a tuple $\xi$ generic for the fibre at $\kappa$ in the sense of the full polynomial-vanishing equivalence over $K$, and $K(\xi)=L$. The size hypothesis is $|\iota|+N\le g$, and the number $d$ of independent ratios is at most $N$. The earlier bounded-rational-basis and minimal-relation inputs give ratios generating the general-type subfield and bounded defining relations for algebraically dependent tuples with an independent subtuple.

**Adjoining the same generic coordinates (lines 124–147).** First, specializing the parameter variables of the equations $T$ at $\kappa$ gives polynomials in the fibre coordinates with total degree at most the original bound (original `v036057`). Write $\sim_h$ for agreement on vanishing of every polynomial over $\overline{\mathbb Q}$ satisfying `productCoeff h`. Under its variable-count and size hypotheses, `equiv_append_generic_point` (original `w124429`) proves

$$
(\kappa,p)\sim_{U(9,g)}(\kappa,p')
\quad\Longrightarrow\quad
(\kappa,p,\xi)\sim_g(\kappa,p',\xi).
$$

In one direction the equivalence-extension input gives a tuple $x$ over $K$ for the second parameter array, such that the joint arrays with $\xi$ and $x$ agree at size $g$. The renamed equations of $T$ vanish at $(\kappa,\xi)$ by genericity and therefore vanish at $(\kappa,x)$. For a size-$g$ polynomial vanishing at $(\kappa,p',\xi)$, first specialize its parameter and coefficient variables at $(\kappa,p')$. Genericity over $K$ says that this specialized polynomial vanishes at every point of the fibre, in particular at $x$. The equivalence on the joint arrays transfers that relation back to $(\kappa,p,\xi)$. Exchange $p,p'$ for the converse. This step does not assert that the two full relation ideals are equal.

**Clearing denominators within the size bound (lines 150–176).** For a coefficient array $p$, define $a_o(p,\xi)=\sum_{\ell\in V}p_{o,\ell}\xi^\ell$. The denominator is $a_{\mathrm{none}}$ and the ratios are $w_i=a_{\mathrm{some}(i)}/a_{\mathrm{none}}$. In the application $\sigma=\operatorname{Option}(\operatorname{Fin}(d))$. The outer `none` labels the common denominator. The numerator for the distinguished ratio is indexed by `some(none)`. Let $R_p$ be the polynomial with coefficients given by the second block of $p$ and monomial index set $\tau$. Suppose both monomial degree bounds are at most $D$, and the total variable and auxiliary index counts satisfy the inequality at line 151. The polynomial-representation lemmas of P.M87057 20–34 give a representation of each $a_o$ at size $U(4,g)$ and of the expression

$$
H(p,\xi)=\sum_{\gamma\in\tau}p_\gamma
\left(\prod_i a_{\mathrm{some}(i)}^{\gamma_i}\right)
a_{\mathrm{none}}^{D-\sum_i\gamma_i}
$$

at size $U(9,g)$. The exponent in the last factor is nonnegative by the monomial degree bound. If $a_{\mathrm{none}}\ne0$, this is exactly $a_{\mathrm{none}}^D R_p(w)$. Therefore, by applying the preceding joint-array lemma at size $U(9,g)$, agreement of the parameter arrays at size $U(18,g)$ transfers nonvanishing of the denominator and vanishing of the relation. It also transfers nonvanishing of $R_p$. If every new coefficient in $\tau$ were zero, the corresponding coordinate-polynomial tests would force every old coefficient to be zero. This is the three-part conclusion of `v159054` (reading `transfer_ratio_relation`).

**Detecting independence by the distinguished-variable degree (lines 91–120).** If a dependent tuple has principal evaluation kernel generated by $R$, then $R\ne0$ and $R$ vanishes at the tuple (`nz`). If the coordinates indexed by `some` are independent, the degree of $R$ in the distinguished coordinate `none` is positive (`v585129`). Otherwise the polynomial could be renamed from the independent coordinates alone. Conversely, `independent_and_degree_ge_of_relation_bounds` (original `v777704`) assumes that the whole tuple is dependent and every nonzero vanishing polynomial of degree at most $D$ has distinguished-variable degree at least a positive integer $e$. Its additional input provides a principal relation of total degree at most $D$ for each dependent reindexing $w\circ f$ whose `some` coordinates are independent, where $f:\operatorname{Option}(\operatorname{Fin}(m))\to\operatorname{Option}(\operatorname{Fin}(d))$ is arbitrary, with the distinguished-variable degree equal to the source's minimal-relation degree. To prove independence of the original `some` coordinates, induct on the length of an injectively chosen subfamily. At the first dependent subfamily the input supplies a relation. Rename its variables injectively into the original `some` indices. This relation is nonzero, vanishes, and has degree at most $D$, but has distinguished-variable degree zero. This contradicts $e>0$. Finally apply the input to the whole tuple to bound its minimal-relation degree below by $e$.

**Putting the bounds together (lines 185–241).** For the original rational generators the source takes

$$
c=(g+2)^{2^{N+16}},\qquad D=(N+1)(c+2)^N.
$$

The monomial sets for the numerators and denominator lie in the degree-$c$ box $V$, and a principal relation $R$ has total degree at most $D$. The proof bounds $c,D$ and the cardinalities of the monomial boxes by $y=\operatorname{ackIterate}(7,9,g)$ using the indexed growth estimates. The larger budget $G=\operatorname{ackIterate}(7,12,g)$ accommodates the coefficient arrays and an additional relation support of cardinality at most $y$. The original coefficient array $p_0$ consists of the ratio-polynomial coefficients in $V$ and the coefficients in $\operatorname{supp}R$. It realizes exactly the original ratios and the relation $R$.

The transfer lemma now uses $G$ as its budget and $y$ as its clearing exponent (line 209). The cutoff for the test relations $Q$ remains $D$.

Take $p'$ with $(\kappa,p_0)\sim_{U(27,G)}(\kappa,p')$. The transfer lemma first gives the new nonzero denominator and new nonzero vanishing relation. Set $e=\deg_{\mathrm{none}}R>0$. To use the independence criterion, consider any nonzero polynomial $Q$ of total degree at most $D$ vanishing at the new ratios. Extend the bounded equivalence to the coefficients of $Q$ (lines 233–237), obtaining coefficients on the same monomial index set $\operatorname{supp}Q$ for a polynomial $Q_0$ at the original ratios. The preceding transfer lemma ensures that $Q_0\ne0$ and that it vanishes there. Its distinguished-variable degree is at most that of $Q$, since no monomial outside $\operatorname{supp}Q$ was introduced. The original evaluation kernel is the principal ideal $(R)$, so $Q_0=RH$ for some nonzero $H$. Additivity of the degree in the distinguished variable gives

$$
e=\deg_{\mathrm{none}}R\le\deg_{\mathrm{none}}Q_0
\le\deg_{\mathrm{none}}Q.
$$

The criterion now gives independence of the new `some` coordinates and the required lower bound on the minimal-relation degree of the new whole tuple. The universal relation polynomial built from $\operatorname{supp}R$ has distinguished-variable degree at most $e$. Thus it satisfies the degree condition used by the subsequent constancy theorem. No equality of full kernels for the coefficient arrays or of their specialized relation polynomials is needed. Compare the [reading independence and transfer lemmas](../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L97-L182) and the [parameterization assembly](../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L184-L247).

### From bounded ratios to a bounded general-type presentation

The next two assembly inputs connect bounded generators to the fibre-power obstruction. The first is [P.M05357 10–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05357.lean#L10-L95), original `w033404` (reading [height_basis_change_of_bounds](../Edition/P/UniformPoints/T/TraceHeightBoundAssembly.lean#L15-L100)). Its target P.M16746 47–53 is a bounded presentation of a positive-transcendence-degree general-type subfield of $R/\Omega$. Here $k$ has characteristic zero and $\Omega$ is relatively algebraically closed in $R$. The starting ratios $w_i$ generate a nontrivial general-type subfield of $L/F$, where $F$ is an algebraic closure of $\Omega$ and $j:R\to L$ is the supplied compatible embedding. The hypotheses give $L=F(j(R))$ and $\operatorname{trdeg}_F L=\operatorname{trdeg}_\Omega R$. The ratios lie in the field generated over $\Omega$ by $j(R)$ and $\omega\in F$. The tuple $z$ is a transcendence basis of $R/k$ with the additional height and primitive-element data in the hypothesis. Write $H(k,z,b,x)$ for the source's valuation height predicate at exponent $b$.

**Trace generators (P.M05357 20–45).** Each of $\omega$, the ratios $w_i$, and the images of the generators $e_i$ of $\Omega/k$ satisfies a nonzero polynomial relation over the coordinates $j(z)$ of total degree at most $s$. The leading-coefficient lemma gives integrality over $k(j(z))$, minimal polynomial degree at most $s$, and a nonzero multiplier $j(\phi_a)$ with both $j(\phi_a)$ and $j(\phi_a)a$ satisfying $H$ at exponent $s$. The multiplier can be taken in $j(R)$ since $k(j(z))\subseteq j(R)$. Apply this also to $\omega$, with multiplier $\phi_1$.

The trace lemma [P.M67306 30–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L30-L107), original `w911475`, extends the embeddings of $\Omega(\omega)$ in $F$ to maps $\alpha_a$ of $L$ fixing $j(R)$. There are at most $s$ such embeddings. Their distinct values on $\omega$ are roots of the supplied nonzero polynomial of degree at most $s$. For $m<s$, form elements $c_{i,m}$ of $R$ satisfying

$$
j(c_{i,m})=\sum_a\alpha_a(\omega^m w_i),
$$

where $\omega$ denotes its image in $L$ on the right. Existence follows by expressing the summands in the simple algebraic extension of $j(R)$ and using the trace of powers of $\omega$. Lagrange interpolation on the distinct conjugates of $\omega$ expresses each $\alpha_a(w_i)$ in the $F$-linear span of the $j(c_{i,m})$. Thus the compositum of the conjugate subfields over $F$ is exactly $F(j(\Omega(c)))$. The lemma also proves that not all $c_{i,m}$ are algebraic over $\Omega$, using the nontriviality of $F(w)$ and algebraic closedness of $F$. The general-type base-change input applies to each conjugate subfield. The supplied compositum input and descent input then show that $D=\Omega(c)$ itself is of general type.

**A single bounded multiplier (P.M05357 46–66).** Height predicates transfer across the embeddings in the argument, by P.M67306 12–28. For a trace generator, multiply by $\phi_1^m\phi_{w_i}$. Its height and the height of its product with $c_{i,m}$ are bounded by $sm+s\le s^2+s+1$, using the sum formula and the fact that the conjugate maps fix $j(R)$. Use each generator’s own multiplier for $e_i$, the supplied $\phi_0$ for the original primitive element and $1$ for each coordinate of $z$. The common-multiplier lemma in [P.M86469 9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L9-L15) takes the product of the nonzero multipliers. There are at most $s+s^2+(s+1)$ entries in the combined tuple, so the uniform exponent is

$$
b=(s+s^2+(s+1))(s^2+s+1).
$$

The multiplier itself and all scaled entries satisfy $H$ at exponent $b$.

**A bounded equation for the descended field (P.M05357 67–95).** The relative-generator lemma [P.M86469 51–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L51-L74) selects a transcendence basis $u$ of $D/\Omega$ from the trace generators and a primitive element $\theta$ in the $k$-linear span of the $e_i$ and $c_{i,m}$ in $D$. The tuple consisting of $\theta$, the given basis $t$ of $\Omega/k$, and $u$ generates $D$ over $k$. The combined basis $(t,u)$ has size $q+d\le s$ by the transcendence degree of $R/k$. The inequality $d>0$ follows from the nonalgebraic trace generator. If $\phi$ is the common multiplier, the height bound applies to $\phi\theta$ by closure of the height submodule under linear combinations (P.M05357 83–87). The source also scales the original primitive element of $R$ by a nonzero element of $k(z)$, preserving generation and bounding its height at exponent $s^2+s$. Now the bounded-relation lemma [P.M86469 23–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L23-L50) applies to the algebraically dependent tuple $(\theta,t,u)$ and gives a nonzero vanishing polynomial $P$ over $k$. Its degree and the number of basis coordinates satisfy

$$
q+d+\deg P
\le s+(s+1)s\bigl(2(s+1)b+(s^2+s)s+1\bigr)^s
\le \operatorname{ackIterate}(7,100^2,s).
$$

The last inequality is the separate growth lemma P.M86469 75–78. This is the bounded presentation, with the field equality inside $R$ as well as the degree bound.

### The valuation and trace estimates inside the bounded presentation

Here are the intermediate arguments behind the bounded presentation in P.M05357. Throughout this subsection put $F_0=k(z)$ when $z$ is a transcendence basis of a characteristic-zero extension $K/k$. In the trace-descent application the ambient field, the parameter field and its algebraic closure play different roles; the notation $F_0$ here is only for the rational function field of a height calculation.

**The height submodule and pullback of valuations.** In [P.M82018 13–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L13-L17), $H(k,z,c,a)$ is the assertion $v_O(a)\le h_z(O)^c$ for every valuation subring $O$ of $K$ containing the image of $k$. Here $h_z(O)$ is the maximum of one and the valuations of all coordinates of $z$. In [P.M63374 14–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L14-L35), the ultrametric sum inequality and the fact that scalars from $k$ have valuation at most one give the height submodule.
In particular, a finite sum of elements of the same height exponent retains that exponent; it does not incur a factor equal to the number of summands. Products, on the other hand, add the exponents. A polynomial of total degree at most $c$ evaluated at $z$ belongs to this submodule at exponent $c$, by expanding into monomials and applying the product estimate and closure under scalar multiplication.

The maximum $h_z(O)$ is attained at $1$ or a coordinate $\beta=z_i$, and the chosen $\beta$ is nonzero. For an embedding $f:K\to L$ over $k$, [P.M67306 12–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L12-L28) (original `w428092`) compares valuations on $L$ and on the preimage valuation subring $f^{-1}O$ of $K$ through the equivalence
$$
v_{f^{-1}O}(a)\le v_{f^{-1}O}(b)
\iff a/b\in f^{-1}O
\iff v_O(f(a))\le v_O(f(b)),\qquad b\ne0.
$$
This comparison does not identify the value groups of the two valuations. Using the chosen $\beta$ and the comparisons with $1,z_i$, the proof finds $v_O(f(\beta))=h_{f(z)}(O)$. Apply the comparison to $b=\beta^c$. The condition of containing $k$ is also invariant under taking this preimage. One implication of the height equivalence now holds for every $O$ on $L$; the converse uses the extension theorem for valuation subrings to realize every valuation subring on $K$ as such a preimage. Thus
$$
H(k,f(z),c,f(a))\iff H(k,z,c,a).
$$
This is the precise reason that the trace-height proof may move estimates between the smaller field and its embeddings without changing their exponents. See the [reading proof](../Edition/P/UniformPoints/E/EmbeddingInvarianceAndConjugateFields.lean#L17-L33).

**A multiplier from a vanishing polynomial.** The lemma `lead` in [P.M63374 60–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L60-L88) starts with a nonzero polynomial $P$ of degree at most $c$ in one distinguished variable and a tuple of algebraically independent coordinates $u$; assume $P(a,u)=0$. Separate that variable to write
$$
P(T,U)=\sum_i P_i(U)T^i,\qquad q(T)=\sum_i P_i(u)T^i\in k(u)[T].
$$
The map $P_i\mapsto P_i(u)$ is injective by independence of $u$, so $q\ne0$. The proof verifies $q(a)=0$ by polynomial induction through the option-indexed variable equivalence. Put $d=\deg q$ and $r=P_d(u)$.
The coefficient-degree estimates and the height-submodule argument give $H(k,u,c,P_i(u))$ for all $i$, including $r$. Moreover $r\ne0$ and the minimal polynomial of $a$ over $k(u)$ has degree at most $d\le c$.

To prove $H(k,u,c,ra)$, fix a valuation $v=v_O$ containing the base field. If $v(a)\le1$ the result follows from the bound on $r$. In the other branch the identity
$$
ra^{d+1}=-\sum_{i<d}P_i(u)a^{i+1}
$$
and $v(a)\ge1$ imply
$$
v(ra)v(a)^d\le h_u(O)^c v(a)^d.
$$
The factor $v(a)^d$ is positive, so cancellation gives the bound. The source uses this argument rather than bounding $v(a)$ by itself; the multiplier must be in $k(u)$ so that multiplication by it preserves simple field generation. Compare [reading `lead`](../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L65-L93).

**The finite-dimensional space behind the trace-height estimate.** We next use the hypotheses of [P.M63374 92–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L92-L143): $[K:F_0]\le s$, a primitive element $b$ of $K/F_0$ with $H(k,z,c',b)$, and the valuation-to-degree input. That input implies that any element of $F_0$ satisfying $H(k,z,h,-)$ equals a polynomial evaluation at $z$ of degree at most $h$; the proof treats a zero element and an empty coordinate set separately before invoking the input at second exponent zero.

In the proof of `v800205`, choose the power basis $1,b,\dots,b^{d-1}$ of $K/F_0$, where $d=[K:F_0]$. The $k$-linear map
$$
T(a)=\bigl(\operatorname{Tr}_{K/F_0}(ab^i)\bigr)_{0\le i<d}
$$
takes values in $F_0^d$ (in Lean the coordinates are embedded in $K$). It has zero kernel by nondegeneracy of the trace pairing: if the trace against every power-basis vector vanishes, it vanishes against every element of $K$, hence $a=0$. The characteristic-zero hypothesis is used for this pairing.

For $a$ satisfying $H(k,z,c,a)$, the product $ab^i$ satisfies the height condition with exponent $h=c+c's$ since $i<d\le s$. To bound its trace the proof uses the minimal-polynomial coefficient estimate in [P.M82018 58–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L58-L76). If $m_a(X)$ denotes the minimal polynomial of the element under consideration, of degree $r$, this gives
$$
v_O((m_a)_j)\le h_z(O)^{h(r-j)}
$$
for $j\le r$. In particular the next-to-leading coefficient has height exponent at most $h$.
The trace is the negative of this coefficient multiplied by $[K:F_0(a)]$, with $a$ here denoting the element whose trace is taken. That positive integer has valuation at most one in every valuation ring. Thus the trace has height exponent $h$, and because it belongs to $F_0$, it is a polynomial in $z$ of degree at most $h$.

All these trace values therefore lie in the $k$-span of the evaluations of the exponent box with each exponent at most $c+c's$. This span has dimension at most $(c+c's+1)^{|\iota|}$, where $\iota$ indexes $z$. The product of $d$ copies has dimension at most $s(c+c's+1)^{|\iota|}$. Applying the injective trace map to any finite independent family $(a_\lambda)$ of height exponent $c$ proves
$$
|\{\lambda\}|\le s(c+c's+1)^{|\iota|}.
$$
This uses the span of the whole exponent box as an upper bound, rather than asserting that its monomials all have total degree at most $c+c's$. See [reading `card_linear_independent_height_le`](../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L119-L148).

**Producing the conjugate fields without assuming the ratios are fixed.** The trace-descent lemma [P.M67306 30–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L30-L107) uses the finite set $A$ of embeddings of $\Omega(\omega)$ in its algebraic closure $F$ over $\Omega$. Extend each embedding to $F$, and then use the supplied extension property to obtain $\alpha_a:L\to L$ fixing $j(R)$. Put $\rho_a=a(\omega)\in F$. The $\rho_a$ are pairwise distinct by extensionality on the power basis of the simple extension. Their images in $L$ are roots of the given nonzero polynomial; hence $|A|\le s$.
For any $x\in\Omega(j(R),\omega)=j(R)(\omega)$, express $x$ as a polynomial in $\omega$ with coefficients in $j(R)$; this is possible since $\omega$ is algebraic. For a term $j(r)\omega^\ell$,
$$
\sum_{a\in A}\alpha_a(j(r)\omega^\ell)
=j(r)\sum_{a\in A}\rho_a^\ell
=j(r)\operatorname{Tr}_{\Omega(\omega)/\Omega}(\omega^\ell)
$$
with the indicated embeddings into $L$. This belongs to $j(R)$. By linearity the same holds for $x$. In particular this proves the existence of $c_{i,m}\in R$ for the elements $\omega^m w_i$ used in the assembly; it does not require a prior trace map from all of $L$ to $R$.

For each $b\in A$, use the Lagrange interpolation polynomial $\ell_b\in F[T]$ with values $\ell_b(\rho_a)=\delta_{ab}$. Its degree is $|A|-1<s$. Inserting the sums defining the trace generators into
$$
\sum_{m=0}^{s-1}[\ell_b]_m\,j(c_{i,m})
=\sum_{a\in A}\ell_b(\rho_a)\alpha_a(w_i)
=\alpha_b(w_i)
$$
gives the necessary membership in the $F$-linear span of the images of the trace generators. Terms beyond the degree of $\ell_b$ are zero, not additional conjugates.

For the field equality, one inclusion follows by induction on the field generated by the $w_i$ over $F$: the conjugate maps send $F$ into $F$ and each conjugated generator belongs to that span. For the reverse inclusion, every summand of $j(c_{i,m})$ is the image under some $\alpha_a$ of an element $\omega^m w_i$ of $F(w)$, hence belongs to the compositum of the conjugate fields. Adjoining all the trace generators over $\Omega$ and then extending to $F$ gives the same compositum.

If all $c_{i,m}$ were algebraic over $\Omega$, each $j(c_{i,m})$ would be integral over $F$, and the interpolation formula would make $\alpha_b(w_i)$ integral over $F$ for the embedding corresponding to the canonical inclusion of $\Omega(\omega)$. Transitivity of integrality through $F/\Omega$, followed by reflection through the injective map $\alpha_b$, shows $w_i$ algebraic over $\Omega$ and then over $F$. Since $F$ is algebraically closed, this contradicts nontriviality of $F(w)$. This gives a nonalgebraic trace generator, the precise input needed for positive relative transcendence degree. See [reading `exists_conjugates_and_generators`](../Edition/P/UniformPoints/E/EmbeddingInvarianceAndConjugateFields.lean#L35-L112).

### Why the height-space estimate produces a bounded relation

The relation lemma in the last part of the bounded-presentation argument, [P.M86469 23–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L23-L50) (original `w793289`), is not just a count of monomials in the dependent tuple. Its length can be smaller than the transcendence degree of the ambient field, so the proof first supplements it by independent coordinates.

**Choosing a complement.** The helper [P.M75217 32–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L32-L54) (original `v072991`) applies to a finite field-generating tuple $x$ of $K/k$, a dependent tuple $l$ of length $t$, and $n=\operatorname{trdeg}_k K$. Put $R_0=k[l]$, the subalgebra rather than its fraction field. The algebra generated by $x$ over $R_0$ has $K$ algebraic over it since the field generated by $x$ over $k$ is all of $K$. Choose a transcendence basis $y$ over $R_0$ from the coordinates of $x$, of size $m$. Its independence over $k$ gives $m\le n$.
If $t+m\le n$, then the concatenated tuple $(l,y)$ has at most $n$ entries and $K$ is algebraic over the subalgebra it generates. The criterion for an algebraically spanning finite tuple of size at most the transcendence degree makes $(l,y)$ independent. Its subtuple $l$ would be independent, a contradiction. Hence the source obtains $r=n+1-m\le t$, and in particular $t+m\ge n+1$. The complement lies in the original field-generating tuple $x$; arbitrary new coordinates with unbounded height would not suffice.

**Box independence and the product family.** In [P.M75217 7–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L7-L17), the lemma `box` proves that the monomials with all exponents at most $e$ in a tuple of length $t$ are linearly independent if no nonzero polynomial of total degree at most $te$ vanishes there. A linear relation would define such a polynomial; its coefficients are the given linear-combination scalars because distinct exponent functions map injectively to distinct monomials. For the independent tuple $y$ this applies for every $e$, now over $R_0$. Products of the independent monomials in $l$ over $k$ and those in $y$ over $R_0$ are independent over $k$: regard the first family as elements of $R_0$ and use linear independence of scalar products, as in the auxiliary [P.M75217 23–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L23-L30).

**Clearing all denominators with one scalar.** Let $\phi\ne0$ satisfy $H(k,z,c,\phi)$ and the same height bound for every $\phi l_i$ and $\phi x_j$. For any coordinate $w$ in one of these tuples and $0\le a\le e$, the identity $\phi^e w^a=\phi^{e-a}(\phi w)^a$ yields a bound at exponent $ce$. Thus for $|\tau|\le s_0$ the auxiliary lemma [P.M86469 16–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L16-L22) gives
$$
H\left(k,z,s_0ce,\left(\prod_{i\in\tau}\phi^e\right)\prod_{i\in\tau}w_i^{a_i}\right).
$$
The scalar multiplier is independent of the exponents $a_i$, so multiplying the entire independent family by it preserves independence. Apply this to $l$ and $y$ separately, using $t\le s+1$ and $m\le n\le s$. The product family then has height exponent at most $2(s+1)ce$.

**The numerical contradiction.** Put
$$
B=2(s+1)c+c's+1,\qquad e=sB^s.
$$
Suppose there were no nonzero relation of degree at most $(s+1)e$ vanishing at $l$. The first box is independent because its monomials have total degree at most $te\le(s+1)e$. The second box and the product construction give $(e+1)^{t+m}$ independent elements at the common height exponent. The trace-space estimate gives
$$
(e+1)^{n+1}\le (e+1)^{t+m}
\le s\bigl(2(s+1)ce+c's+1\bigr)^n.
$$
The quantity in parentheses is at most $B(e+1)$, since all factors are nonnegative. Cancel the positive factor $(e+1)^n$ and use $1\le B$ and $n\le s$:
$$
e+1\le sB^n\le sB^s=e.
$$
This is impossible. Therefore the desired polynomial exists with the exact degree bound $(s+1)sB^s$. The proof does not require the dependent tuple to have length $n+1$; the independent complement is what recovers the extra exponent in the dimension comparison. The [reading dependence lemma](../Edition/P/UniformPoints/B/BoundedAlgebraicDependence.lean#L28-L55) calls the [reading complement and box lemmas](../Edition/P/UniformPoints/D/DependentElementsRelationDegree.lean#L13-L60) for this purpose.

### Why the minimal-polynomial coefficient estimate is uniform in the valuation

The estimate used in the trace-space argument is itself a valuation-extension argument in [P.M82018 40–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L40-L76), rather than a choice of a single extension of a valuation. Write $F_0=k(z)$, suppose $[K:F_0]$ is finite, and retain the height predicate above.

**The integral-coefficient criterion.** In original `w315074`, for a subfield $F\subseteq K$ and a valuation subring $O$ of $K$, assume that $a$ lies in every valuation subring $V$ of $K$ containing the image of $O\cap F$. Then $a$ is integral over $O\cap F$. Indeed, if it were not, the integral closure of $O\cap F$ in $K$ would not contain $a$. The separation theorem for an integrally closed subring gives a valuation subring $V$ containing that integral closure but not $a$. This $V$ contains the required base ring, a contradiction. Since $O\cap F$ is a valuation subring of $F$, its fraction field is $F$ and it is integrally closed. The source compares the minimal polynomial of the integral element over the ring with the minimal polynomial over its fraction field. Thus
$$
(m_{a,F})_i\in O\cap F\quad\text{for all }i.
$$
This use of integrality concerns every extension valuation containing the base ring; the membership of $a$ in the initially chosen $O$ alone would not give the coefficient conclusion.

**Rescaling before using the criterion.** Fix $O$ containing $k$ and choose $\beta$ from $\{1\}\cup\{z_i\}$ so that $\beta\ne0$ and $v_O(\beta)=h_z(O)$. Let $r=\beta^c\in F_0^\times$ and $a'=a/r$. The minimal-polynomial formula for scaling roots gives, with $d=\deg m_{a',F_0}=\deg m_{a,F_0}$,
$$
(m_{a,F_0})_i=r^{d-i}(m_{a',F_0})_i
$$
for $0\le i\le d$. Coefficients at larger indices vanish. To bound the coefficient of the scaled element, the proof considers any $V$ with $O\cap F_0\subseteq V$. For $x\in F_0$ with $v_O(x)\le h_z(O)$ the quotient $x/\beta$ belongs to $O\cap F_0$. Thus
$$
v_V(x)\le v_V(\beta).
$$
Taking $x=1$ and $x=z_i$ yields $h_z(V)\le v_V(\beta)$. Also $V$ contains $k$. The original height condition on $a$ now implies $v_V(a)\le v_V(\beta)^c$, so $a'\in V$.
The integral-coefficient criterion applies to $a'$ and gives $v_O((m_{a',F_0})_i)\le1$. Multiplying back by $r^{d-i}$ proves the claimed estimate
$$
v_O((m_{a,F_0})_i)\le h_z(O)^{c(d-i)}.
$$
The proof works with the multiplicative valuation groups; no archimedean absolute values, logarithms or numerical choices of extensions of $O$ enter the bound. See [reading `minpoly_coeff_mem_of_mem_all_extensions` and `scalar_descends`](../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L46-L82).

**Evaluating shifted coefficient polynomials.** The companion lemma `ev` in [P.M82018 78–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L78-L91) takes $q\in F_0[X]$ with $q_i=n_i(m_{a,F_0})_{i+1}$, for natural integers $n_i$. For $i+1\le d$, the valuation of the term $q_i a^i$ is bounded by
$$
h_z(O)^{c(d-i-1)}h_z(O)^{ci}
=h_z(O)^{c(d-1)}
$$
because $n_i$ belongs to every valuation subring. For $i+1>d$ the term is zero. The sum inequality and $d\le [K:F_0]$ give $H(k,z,c[K:F_0],q(a))$. Both $m_{a,F_0}/X$ with its constant term discarded (the polynomial `divX`) and the formal derivative of the minimal polynomial have the required shifted coefficients, with $n_i=1$ and $n_i=i+1$, respectively.

**A bounded nonzero scalar from the base field.** If $a\ne0$, the constant coefficient of its minimal polynomial is nonzero. In [P.M82018 93–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L93-L103) the source sets
$$
r=-(m_{a,F_0})_0,\qquad
\psi=(\operatorname{divX}m_{a,F_0})(a).
$$
Evaluating $m_{a,F_0}=X\operatorname{divX}m_{a,F_0}+(m_{a,F_0})_0$ at $a$ gives $r=\psi a$. The preceding two coefficient estimates show
$$
r\ne0,\qquad H(k,z,c[K:F_0],\psi),\qquad
H(k,z,c[K:F_0],r).
$$
This is the result `v111333` (reading `exists_bounded_multiple_in_adjoin`). In particular, the base-field multiple used in P.M05357 comes from the constant coefficient of a minimal polynomial, and is not an arbitrary denominator introduced without a height estimate.

### Where a bounded polynomial guarantees an étale generator

The same scalar calculation controls the exceptional polynomials in the height and basis-change arguments. For [P.M82018 108–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L108-L117) assume characteristic zero, $z$ nonempty and algebraically independent, and $[K:F_0]\le s$. If $a\ne0$ and $H(k,z,c,a)$, the scalar $r$ just obtained lies in $F_0$ and satisfies $H(k,z,cs,r)$. Applying the valuation-to-degree input to $r$ gives a polynomial $p\in k[X_i]$ with $r=p(z)$ and $\deg p\le cs$; it is nonzero because $r$ is nonzero.
For a valuation subring $O$ containing $k$ and all $z_i$, one has $h_z(O)=1$. Thus $v_O(a)\le1$ and $v_O(\psi)\le1$. If moreover $v_O(p(z))=1$, then
$$
1=v_O(\psi)v_O(a)
$$
forces $v_O(a)=1$. This is the unit criterion `w225675`, reading `norm2`. The condition $v_O(p(z))=1$ says that $p(z)$ has nonzero residue. Mere nonvanishing in $K$ would allow $p(z)$ to lie in the maximal ideal.

**The polynomial ensuring the derivative is a unit.** In [P.M82018 119–135](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L119-L135), let $\theta$ generate $K/F_0$ and suppose some $\phi\ne0$ has $H(k,z,s,\phi)$ and $H(k,z,s,\phi\theta)$. Apply the nonzero scalar lemma to $\phi$, obtaining $r=\psi\phi\in F_0^\times$ with $\psi$ of height exponent at most $s^2$. Then the element
$$
t=r\theta=\psi(\phi\theta)
$$
also generates $K/F_0$ and satisfies $H(k,z,s^2+s,t)$. For the minimal polynomial $\chi$ of $t$, characteristic zero gives $\chi'(t)\ne0$. The shifted-coefficient estimate bounds its height by $(s^2+s)s$. Apply the unit criterion to this derivative to obtain $p\ne0$ with
$$
\deg p\le (s^2+s)s^2.
$$
At a valuation containing all coordinates of $z$ with $v_O(p(z))=1$, the minimal-polynomial coefficient estimate for $t$ puts all coefficients of $\chi$ in $O$. The polynomial is monic, it vanishes at $t$, and its evaluated derivative has valuation one. These are exactly the four clauses of the source's `IsEtaleGenerator` predicate. The earlier `derivationPreservationEtaleAdjoin` theorem (the argument `eta` here) extends preservation of the valuation ring from $F_0$ to $F_0(t)=K$. This conclusion applies to the given $\mathbb Z$-derivation, not just to a newly chosen derivation.

**Making finitely many other elements units at the same place.** In [P.M82018 137–156](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L137-L156), assume also a finite set $S$ of at most $s$ nonzero elements of $K$, with a multiplier of exponent $s$ for each element as for $\theta$. For $a\in S$, apply the unit criterion both to its multiplier $\phi_a$ and to $\phi_a a$, obtaining polynomials $p_a,q_a$ of degree at most $s^2$ each. At a valuation containing $z$, every polynomial evaluation over $k$ lies in $O$; therefore if the evaluation of a product is a unit then the evaluation of each factor is a unit. This is the divisibility lemma P.M82018 34–38. Consequently $v_O(p_a(z)q_a(z))=1$ implies $v_O(\phi_a)=v_O(\phi_a a)=1$, hence $v_O(a)=1$.
Multiply all $p_aq_a$ and the polynomial controlling $\chi'(t)$. The polynomial ring is a domain, so the resulting polynomial is nonzero. Its total degree is at most
$$
(s^2+s)s^2+2s^3=s^4+3s^3\le(s+2)^4.
$$
The last inequality is the explicit natural-number identity in line 156, with difference $5s^3+24s^2+32s+16$. At every valuation whose ring contains the coordinates of $z$ and where this product evaluates to a unit, each component polynomial evaluates to a unit. This simultaneously gives derivation preservation and unit values for every member of $S$. Compare [reading `norm2`, `exists_poly_derivation_extends`, `reduction_main`](../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L114-L162).

### Changing the transcendence basis with a bounded presentation

A related use of the same trace-space argument is [P.M63374 144–209](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L144-L209). It retains the original generators rather than assuming that two transcendence bases have comparable heights without proof.

**The relation lemma for a full-size tuple.** In `rel`, let $n=|\iota|\le s$ and take a tuple $w$ indexed by $\operatorname{Option}(\iota)$, so its length is $n+1$. Suppose $\phi\ne0$ and the height conditions hold at exponent $c$ for $\phi$ and every $\phi w_i$. Retain the primitive generator $b$ with height exponent $c'$ and the finite-degree bound $s$. In contrast with P.M86469 23–50, no independent complement is required, because the original tuple already has $n+1$ entries. Put
$$
B_1=(s+1)c+c's+1,\qquad e_1=sB_1^s.
$$
If no nonzero relation of degree at most $(s+1)e_1$ vanishes at $w$, the exponent box gives $(e_1+1)^{n+1}$ independent monomials. Multiplication of every monomial by $\prod_i\phi^{e_1}$ preserves independence. Its height exponent is at most $(s+1)ce_1$, so the same trace-space estimate gives
$$
(e_1+1)^{n+1}\le s((s+1)ce_1+c's+1)^n
\le sB_1^n(e_1+1)^n.
$$
Cancellation would imply $e_1+1\le sB_1^n\le e_1$. This is the precise degree estimate used in the basis-change proof; the doubled contribution $2(s+1)c$ in P.M86469 belongs to the separate complement argument.

**A primitive element from a linear span.** The lemma [P.M63374 36–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L36-L54) first notes that a finite family generating $K$ over $k$ also generates it over a larger intermediate field $F$; if $K/F$ is algebraic, this is a finite extension. The second lemma finds a primitive element over $F$ in the $k$-linear span of such a family. To see why the span suffices, fix the canonical embedding $i_0:K\to\overline K$ over $F$. Each different $F$-embedding $\sigma$ has a proper equalizer subspace on that span: otherwise it would agree with $i_0$ on every member of the generating family, and then agree on $K$ by field-generation induction. Since $k$ is infinite and there are finitely many embeddings, their proper equalizer subspaces do not cover the span. An element outside all of them separates $i_0$ from every other embedding. The characteristic-zero primitive-element criterion implies that this element generates $K/F$. This argument gives a primitive element in a linear span, not the bounded integer weights of P.M19827 72–118.

In the application let $F_z=k(z)$ and $F_u=k(u)$ for the two given transcendence bases. Write $\theta_0$ for the original primitive element. The hypotheses give $[K:F_z]\le s$, a nonzero multiplier $\phi$ for $\theta_0$ and a nonzero multiplier $\psi$ for all $u_i$, with both multipliers and their indicated products of $z$-height exponent $s$. The finite field-generating family is $\{\theta_0\}\cup\{z_i\}$. Both extensions are algebraic because the two tuples are transcendence bases. The displayed family generates $K$ over each base field, so finite generation makes both extensions finite.

**A bound on every member of the original linear span.** The scalar lemma applied to $\phi$ replaces $\theta_0$ by a nonzero $F_z$-multiple which still generates over $F_z$ and has $z$-height exponent $s^2+s$. If $a$ lies in the $k$-linear span of the original generating family, then $H(k,z,s+1,\phi a)$ follows from the height submodule: the term $\phi\theta_0$ has exponent $s$, and each $\phi z_i$ has exponent at most $s+1$. The common nonzero multiplier for the tuple $(a,u)$ is $\phi\psi$. Its height and that of all its products with the tuple are at most $s+1+s$:
$$
(\phi\psi)a=(\phi a)\psi,\qquad
(\phi\psi)u_i=\phi(\psi u_i).
$$
Apply the full-size relation lemma with $c=s+1+s$ and $c'=s^2+s$. It gives a nonzero polynomial vanishing at $(a,u)$ with total degree at most
$$
M=(s+1)s\bigl((s+1)(s+1+s)+(s^2+s)s+1\bigr)^s.
$$
The independence of $u$ allows the leading-coefficient lemma to be used with respect to $u$, not $z$. Hence for every such $a$ there is $r_a\in F_u^\times$ with
$$
H(k,u,M,r_a),\qquad H(k,u,M,r_a a),\qquad
\deg m_{a,F_u}\le M.
$$
This establishes the key statement in P.M63374 191–200.

**Choose the new generator and control its exceptional polynomial.** Select a primitive element $t$ over $F_u$ from the original span, by the equalizer argument above. Its minimal-polynomial degree is the extension degree $[K:F_u]$, so $[K:F_u]\le M$. Replace $t$ by $\theta_1=r_t t$ for the multiplier from the key statement; then $\theta_1$ still generates over $F_u$ and has $u$-height exponent at most $M$.

The lemma [P.M63374 104–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L104-L113) applies the shifted-coefficient estimate to the derivative of the minimal polynomial of such a generator. Its derivative value has height exponent at most $M[K:F_u]$. The nonzero scalar lemma again produces a nonzero element of $F_u$ equal to this value times a bounded factor. The valuation-to-degree input represents this scalar as $p(u)$ for $p\ne0$ of total degree at most $M[K:F_u]^2\le M^3$. With all $u_i$ in a valuation subring containing $k$ and $v_O(p(u))=1$, the derivative is a unit and the minimal-polynomial coefficients are integral, exactly as in the preceding unit argument. Thus the new generator and its minimal polynomial satisfy the étale-generator condition at all such places. Unlike the unit criterion in P.M82018 108–117, this proof invokes the version of the valuation-to-degree lemma which also handles an empty basis.

**Recover bounded descriptions of the old basis.** Apply the key statement to each original $z_i$, and multiply its nonzero multipliers $r_{z_i}$ to get $\lambda=\prod_i r_{z_i}$. The product inequality gives the exponent $nM\le sM$ for $\lambda$. To bound $\lambda z_i$, split off $r_{z_i}$ from the product and use the height estimate for $r_{z_i}z_i$; the other $n-1$ factors have exponent $M$. Thus $H(k,u,sM,\lambda z_i)$ for every $i$ as well. This gives the original coordinates' new bounded presentation in the form required by the theorem. The growth lemma P.M63374 174–176 bounds the combined budget $M^3+sM$ by $\operatorname{ackIterate}(6,100,s)$. The degree and multiplier bounds are obtained separately before that combination. See [reading `rel` and `exists_bounded_basis_change`](../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L149-L214).

**The primitive element used in the descended field.** To relate the preceding linear-span construction to P.M05357, the auxiliary lemma [P.M86469 51–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L51-L74) works with $D/\Omega/k$, where $\Omega=k(e)$, $D=\Omega(c_i)$ and $t$ is a transcendence basis of $\Omega/k$. Select $u$ as a transcendence basis of $D/\Omega$ from the finite family $(c_i)$. The combined tuple $(t,u)$ is a transcendence basis of $D/k$ by the tower theorem.
The proof first verifies the field equality $D=k(e,c)$ by induction on the adjoining operations in $\Omega(c)$, using generation by $e$ to include every scalar from $\Omega$. As the extension of $k(t,u)$ to $D$ is algebraic and finitely generated, it is finite. Apply the primitive-element-in-span lemma with the family $(e,c)$ and base $k(t,u)$ to obtain $\theta$ in its $k$-span satisfying
$$
D=k(t,u)(\theta)=k(\theta,t,u).
$$
This verifies the generation equality, not merely algebraicity of $D$ over the displayed field. In P.M05357 67–95 the previously chosen common multiplier controls all members of this span, hence $\theta$ too; and the positive transcendence degree follows from the nonalgebraic trace generator. The resulting relation for $(\theta,t,u)$ is the application of the complement version of the relation lemma above, with the exact budget of P.M86469 75–78. See [reading `exists_relative_generators_and_primitive`](../Edition/P/UniformPoints/B/BoundedAlgebraicDependence.lean#L56-L83).

### Using that presentation to choose a bounded generic fibre power

The second assembly is [P.M41029 13–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41029.lean#L13-L33), original `w058720` (reading [effective_descent_of_trace_bound](../Edition/P/UniformPoints/E/EffectiveDescentInputAssembly.lean#L18-L38)). The conclusion in P.M16746 54–56 gives a tuple of points of the parameter fibre whose full relation ideal over $\overline{\mathbb Q}$, including the parameters, is contained in that of every other tuple of the same length in the fibre, and whose generated field contains a nontrivial general-type subfield.

The assembly begins with the dominance witness for the fibre and the bounded-generator result above it (P.M89462). First show that the given subfield lies in the field $K(\xi)$ generated by the generic fibre coordinates. Then obtain the bounded polynomial ratios with nonzero denominator. Let $c=C_1(s)$ be the bound for that result. The growth lemma [P.M19827 550–560](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L550-L560) chooses budgets $B,g,G$ satisfying

$$
\begin{aligned}
(s+2)(c+1)^s+s&\le B,\\
U(10,U(65,2s+2)+c+2)&\le g,\\
(g+2)^B+2B+g+1&\le G.
\end{aligned}
$$

The lemma also bounds $\operatorname{ack}(8,C+1)$ by $\operatorname{ackIterate}(8,100,s)$ whenever $C\le\operatorname{ackIterate}(7,100^2,U(3,G)+2)$. This implication holds for each such $C$ without assuming either bounding function is monotone.

In P.M41029 25–30 the preparatory field and relation lemmas construct the fields $\Omega,F,R,M$ and the presentation data needed by P.M05357. The leading-coefficient lemma supplies the primitive-element multiplier. The assembly invokes the trace-height result at $U(3,G)+2$, obtaining $D$, a basis of positive size, and its bounded equation. In lines 31–32 it uses the general-type algebraic-cover input via [P.M19827 533–549](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L533-L549), with the number of copies $\operatorname{ack}(8,C+1)$ for the presentation bound $C$.

The earlier fibre-power lemma [P.M19827 145–181](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L145-L181), original `fin`, constructs independent copies of the finitely generated field over $\Omega$. Their compositum is countable and embeds in the uncountable algebraically closed ambient field $K$. The independent copies of the positive-size relative transcendence basis of $D$ remain algebraically independent. Let $M$ be the compositum of the copies of $D$ inside the larger compositum of the copies of $R$. The cover input produces a general-type field $W$ over the original base, with $W\subseteq M$ and $M$ algebraic over $\Omega(W)$ (P.M19827 161–166). Its image cannot be the bottom field, since that would make a relative basis element algebraic over $\Omega$. The lemma transports all relations of the joint tuple to every tuple of the same length satisfying the individual fibre relations. Their relation ideals may differ. Finally P.M41029 33 uses the generic-fibre relation characterization in both directions to obtain actual fibre points and the universal relation inclusion, with the budget from the growth lemma. This is the input to the later polynomial obstruction on a generic fibre power.

### Why independent copies give the universal relation inclusion

The relation-transfer step in the preceding fibre-power construction is [P.M19827 119–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L119-L143), original `w001061` and `w401430`, reading `exists_linear_factor_of_ker_le` and `joint_relations_of_independent_copies`. Let $\rho$ be a finite tuple in a field $R$ over $\Omega$, let $j_i:R\to E$ be $\Omega$-embeddings indexed by a finite set $I$, and let $x=(x_{i,l})$ be an array over another extension $K/\Omega$. Write $I_\Omega(z)$ for the kernel of evaluation over $\Omega$. Assume

$$
I_\Omega(\rho)\subseteq I_\Omega(x_i)\qquad(i\in I).
$$

The extra hypothesis on the embeddings is that for any linearly independent family $(b_a)$ in $R$ over $\Omega$, the family of products $\prod_{i\in I}j_i(b_{J(i)})$, indexed by all functions $J$ from $I$ into the index set of the family, is linearly independent over $\Omega$. The generic-compositum input supplies this extra independence across different copies.

**Factoring the row evaluations (lines 119–127).** For linear maps $f:V\to N$ and $g:V\to P$ with $\ker f\subseteq\ker g$, the source factors $g$ through $V/\ker f$, identifies this quotient with the range of $f$, and extends the resulting linear map on that range to $N$. The resulting $u:N\to P$ satisfies $u(f(v))=g(v)$. Apply this construction to the two polynomial evaluations at $\rho$ and $x_i$. For each $i$ we obtain an $\Omega$-linear map $u_i:R\to K$ satisfying

$$
u_i(Q(\rho))=Q(x_i)
$$

for every polynomial $Q$ over $\Omega$. The target row may satisfy additional relations. The next step uses only the linearity of $u_i$.

**Combining the row maps (lines 128–143).** Choose an $\Omega$-vector-space basis $b$ of $R$. The products $\prod_i j_i(b_{J(i)})$ are linearly independent by the hypothesis on the embeddings. Consequently the linear-combination map on finitely supported coefficient families of these products has zero kernel. Apply the same factorization lemma to it and to the linear-combination map on the corresponding products $\prod_i u_i(b_{J(i)})$. This gives an $\Omega$-linear map $\Lambda:E\to K$ with the prescribed values on all the basis products.

By multilinear extensionality on the basis $b$, these values imply

$$
\Lambda\left(\prod_{i\in I}j_i(r_i)\right)
=\prod_{i\in I}u_i(r_i)
\qquad(r_i\in R).
$$

For a monomial in the joint array variables, group its factors by row and apply this equality to $r_i=\prod_l\rho_l^{m_{i,l}}$. The defining property of $u_i$ evaluates this row monomial at $x_i$. Including the scalar coefficient and then using additivity proves, by polynomial induction,

$$
\Lambda\bigl(P((j_i(\rho_l))_{i,l})\bigr)=P(x)
\qquad(P\in\Omega[X_{i,l}]).
$$

Thus any polynomial vanishing on the independent-copy array vanishes on $x$. The inclusion can be strict when the rows of $x$ satisfy additional relations.

**Using the inclusion over the original coefficient field (P.M19827 145–181).** In `fin`, $R$ is finitely generated over the countable field $\Omega$ by $\rho$, and $\Omega$ is relatively algebraically closed in $R$. For the given $n>0$, the generic-compositum input supplies $n$ copies $j_i$ of $R$ over $\Omega$, with a finitely generated compositum $L$ and the product-independence property above. Since $L$ is countable, the embedding hypothesis gives $\phi:L\to K$. Set $\xi_{i,l}=\phi(j_i(\rho_l))$. Injectivity identifies each row's kernel with $I_\Omega(\rho)$ and preserves the joint kernel.

For the original coefficient field $k$, let $e$ generate $\Omega$ over $k$. A polynomial over $k$ in the parameter and row variables can be evaluated first at $e$ in the parameter variables, leaving a polynomial over $\Omega$ in the row variables. The evaluation identity `ev` identifies this two-stage evaluation with the original joint evaluation. The preceding inclusion therefore yields the desired inclusion of the kernels over $k$ for the combined arrays $(e,\xi)$ and $(e,x)$, with the images of $e$ in $K$ understood. It applies to every $x$ satisfying the individual $\Omega$-relations.

For the other conclusion of `fin`, take the given transcendence basis $u$ of size $d>0$ for $D/\Omega$ and extend it by a transcendence basis of $R/D$. The generic-compositum input preserves algebraic independence of the combined copies of these bases. In particular the copies of $u$ are independent. The free-compositum lemma applied to the restrictions of $\phi\circ j_i$ to $D$ gives a field $M$ with embeddings $j'_i:D\to M$ and $v:M\to K$ whose compositions recover those restrictions. The copies generate $M$ over $\Omega$ and $\operatorname{trdeg}_\Omega M=n\operatorname{trdeg}_\Omega D$. This is the independent-compositum condition of P.M91941 11–12. The general-type input therefore gives a field $W/k$ of general type with $M$ algebraic over $\Omega(W)$. To see why $v(W)$ lies in the field generated by the combined tuple, first use generation by $e$ to include the image of $\Omega$, and then generation by $\rho$ in every copy of $R$ to include the image of every copy of $D$. These copies generate $M$. The general-type transport input applies to the field generated over $k$ by the image of $W$.

If this last field were the bottom intermediate field over $k$, every image of an element of $W$ would be a scalar from $k$ and hence algebraic over $\Omega$. Thus every element of $v(\Omega(W))$ would be algebraic over $\Omega$. Since $M$ is algebraic over $\Omega(W)$, transitivity would make $v(j'_0(u_0))$ algebraic over $\Omega$. But $v(j'_0(u_0))=\phi(j_0(u_0))$ belongs to the algebraically independent family above, using $D\subseteq R$. The indices exist because $n>0$ and $d>0$. This proves the nontriviality required in the fibre-power conclusion.

See the [reading factorization and relation proof](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L124-L148) and [reading fibre-power lemma](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L150-L186). The linear maps used in the relation argument are not the embeddings used in the general-type argument; the proof needs both constructions for different conclusions.

### Preparing the bounded field model for the trace argument

The preparatory theorem [P.M19827 363–514](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L363-L514), original and reading `pre`, supplies the data used by P.M41029 before applying the trace-height result. Retain the notation of the preceding two sections and put $k_0=\overline{\mathbb Q}$. The parameter tuple comes from a finite generating tuple $e$ of $\Omega/k_0$, and $F$ is an algebraic closure of $\Omega$ inside the algebraically closed ambient field $K$. These fields are chosen in [P.M19827 520–529](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L520-L529), original `v929462`; $\Omega$ is countable because it is finitely generated over the countable field $k_0$. The input to `pre` includes the size-$s$ bounded-defect condition on the parameter tuple, $|\iota|+N\le s$, the size-$s$ equations $T$, the exact generic-point test over $K$ for the fibre tuple $\xi$ in an extension $L/K$, and the bounded ratio presentation of size $c$ with a nonzero denominator and a nontrivial general-type ratio field. The budgets $B,g,G$ satisfy the three inequalities displayed in the preceding section.

#### The field model, its evaluation kernels and scalar descent

The following details expand the field-theoretic part of `pre` without repeating
the trace-height and coefficient-presentation estimates. Write $k_0=\overline{\mathbb Q}$.
The field symbols in each auxiliary lemma are local to that lemma.

**Evaluation in a field tower.** The first identities in
[P.M19827 19–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L19-L27)
(`w468006`, `w441663`, `ev`; [reading lines 24–32](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L24-L32))
are used both for constructing the model and for comparing the prime ideals.
For a $k$-embedding $j:L\to E$ and a polynomial $Q$ over $k$,

$$
Q(j\circ x)=j(Q(x)).
$$

This follows from compatibility of polynomial evaluation with composition of
algebra homomorphisms. Since the field homomorphism is injective,
$I_k(j\circ x)=I_k(x)$, as an equality of ideals, not just equality on bounded tests.

For $k\subseteq\Omega\subseteq E$, the parameter tuple $e$ is in $\Omega$ and
the point tuple $x$ is in $E$. The map defining $Q_e$ sends $X_i$ in the
parameter block to the constant $e_i$, and $Y_l$ in the point block to $Y_l$.
Its composition with evaluation at $x$ is a $k$-algebra homomorphism.
The evaluation homomorphism at the combined tuple agrees with that composition
on every variable in either summand of the disjoint index set. The source uses
extensionality on those generators to conclude $Q_e(x)=Q(e,x)$ for every $Q$.

**From closed-field points to arbitrary extension-valued solutions.**
[P.M19827 28–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L28-L33)
(`w844245`; [reading `aeval_zero_of_vanishing_over_closed`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L33-L38))
takes an algebraically closed extension $K/\Omega$, a finite variable set,
and a set $T$ of polynomials over $\Omega$.
If $P$ vanishes at all $K$-valued common zeros of $T$, the vanishing-ideal
identity gives $P\in\sqrt{(T)}$. The zero loci of $T$ and of its generated
ideal agree because evaluating a polynomial is a ring homomorphism.
For any field extension $E/\Omega$ and common zero $y$ in $E$,

$$
(T)\subseteq I_\Omega(y),\qquad
\sqrt{(T)}\subseteq I_\Omega(y).
$$

The second inclusion uses primeness of the evaluation kernel. Consequently
$P(y)=0$. Neither algebraic closedness of $E$ nor finite generation of $T$
is required. In `pre` this is the implication used to transfer the
$K$-point genericity test to arbitrary extension-valued tuples.

**Nonzero denominators.**
[P.M19827 34–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L34-L39)
(`w348245`; [reading `rescaleUnit`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L39-L44))
starts with the fraction representation $a=p(x)/q(x)$ given by membership in
the generated intermediate field. If $q(x)=0$, division in the field as
formalized in Lean gives $a=0$; the proof replaces the numerator and denominator
by $0$ and $1$. Otherwise multiplication by the nonzero $q(x)$ gives
$p(x)=q(x)a$. This is why the resulting representation always has a nonzero
denominator, even before it is used in a finite product of denominators.

**Constructing the two fields rather than postulating them.**
[P.M19827 185–194](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L185-L194)
(`w763651`; [reading `exists_generated_field_tower_lift`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L190-L199))
chooses the intermediate fields $R=\Omega(\xi)$ and $M=F(\xi)$ inside $L$.
The restriction of scalars of $M$ to $\Omega$ contains every $\xi_l$ and thus
contains $R$. The map $j:R\to M$ is the inclusion with codomain restricted to
$M$, and $v:M\to L$ is its underlying field inclusion. The model coordinate
$\rho_l$ is $\xi_l$ equipped with its membership proof in $R$.
The $k$-algebra structures are compositions through $\Omega$; the two
scalar-tower identities are verified on scalars. To show generation of the
whole field, the proof uses `w887455` in
[P.M57778 21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57778.lean#L21-L22)
([reading `adjoin_eq_top_of_le`](../Edition/P/AdditionalResults/G/GeneralTypeDescentAndProducts.lean#L27-L28)).
This lemma lifts the inclusion of an intermediate field in the field generated
by the underlying values of its proposed generators to an inclusion inside
that intermediate field. Here the underlying values of both tuples are
exactly the original $\xi_l$. It proves the required identities

$$
\Omega(\rho)=R,\qquad F(j\circ\rho)=M,\qquad v(j(\rho_l))=\xi_l.
$$

The first two statements are generation identities in two different ambient
fields; the last is an equality in $L$.

**The monomial bridge used in the general-type descent.**
[P.M84306 45–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84306.lean#L45-L63)
(`w287700`, `w938328`, `w535553`, `w209985`, `w560915`;
[reading lines 51–69](../Edition/P/UniformPoints/G/GenericPointAndTensorSpecialization.lean#L51-L69))
defines polynomial independence of a finite coefficient family $(c_n)$
relative to a tuple $x$ by the implication

$$
\sum_n Q_n(x)c_n=0\quad\Longrightarrow\quad Q_n=0\text{ for every }n.
$$

On the vector space of polynomial families $(Q_n)$ use the linear map
$\Phi(Q)=\sum_n Q_n(x)c_n$. Its basis is the product-indexed family with one
monomial in one component and zero in the other components. On the basis
indexed by $(n,m)$ its image is $x^m c_n$. The implication in the definition
is equivalent to injectivity of $\Phi$, hence to linear independence of the
image of this basis. This establishes the equivalence `w938328`.

If $x$ is algebraically independent and $(c_n)$ is linearly independent over
$k(x)$, each coefficient $Q_n(x)$ of a zero sum is zero by field-linear
independence. Algebraic independence gives $Q_n=0$, proving `w535553`.
Conversely `w209985` first proves independence over the generated subalgebra
$k[x]$: write each coefficient as a polynomial evaluation and use polynomial
independence. The fraction-field independence lemma then extends independence
to $k(x)$. No extra algebraic independence hypothesis is imposed in this
reverse implication. Finally with the singleton coefficient family $c=1$,
polynomial independence is precisely algebraic independence of $x$ (`w560915`).
In P.M19827 225–228 the proof uses `w560915` and `w938328` to pass from
algebraic independence to linear independence of the monomials over $F$.
It transfers the latter to $K$ via `v341924` and applies the two equivalences
in reverse.

#### Why the generic-point test permits descent of the coefficient field

These are the two field properties needed by the preparation theorem `pre`.
The original is project-04 [P.M19827 196–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L196-L230) (`toF`, `w177561`, `v341924`, `w877883`) and [232–251](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L232-L251) (`w281695`). Compare the [reading proof](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L201-L256).

Write $I_\Omega(x)$ for the evaluation kernel over $\Omega$. The finite coordinate tuple $\xi$ lies in an extension $L$ of $K$, with $\Omega\subseteq F\subseteq K\subseteq L$ and $F$ algebraically closed. The hypothesis `hK` (line 200) says that every polynomial over $K$ vanishing at $\xi$ vanishes at each $x\in K^\nu$ satisfying $I_\Omega(\xi)\subseteq I_\Omega(x)$. This is an implication about relations, not an assertion that every such $x$ has the full kernel of $\xi$.

**Return from the closed field to the generic tuple (`toF`, lines 196–198).** Map the ideal $I_\Omega(\xi)$ into $F[X_i:i\in\nu]$ by mapping its coefficients. The tuple $\xi$ satisfies every polynomial in the resulting image set. If a polynomial $P$ over $F$ vanishes at every $F$-valued solution of this set, the earlier vanishing lemma `w844245` implies $P(\xi)=0$. This uses algebraic closedness of $F$, not of $L$. In particular the test applies to a polynomial with arbitrary coefficients in $F$, even though the solution set is defined by relations over $\Omega$.

**Apply a linear functional to coefficients (`w177561`, lines 202–209).** Suppose $m_a$ are polynomials over $F$, $c_a\in K$, and for a finite index set $S$,

$$
\sum_{a\in S}c_a m_a(\xi)=0.
$$

For each admissible $x\in F^\nu$, its image in $K^\nu$ still satisfies the kernel inclusion, since the embedding preserves evaluations. The hypothesis `hK` therefore gives $\sum_a c_a m_a(x)=0$ in $K$. Now let $\phi:K\to F$ be any $F$-linear map. Applying it to this identity gives

$$
\sum_{a\in S}\phi(c_a)m_a(x)=0.
$$

Apply `toF` to the polynomial with coefficients $\phi(c_a)$ to obtain the same identity at $\xi$. The linear map is applied to a relation evaluated at an $F$-valued solution, not directly to elements of $L$; no multiplicativity of $\phi$ is assumed.

**Clear denominators before extending linear independence (`v341924`, lines 210–220).** Let $(\psi_a)$ be an $F$-linearly independent family in $F(\xi)$. Choose polynomials $p_a,q_a$ over $F$ with $q_a(\xi)\ne0$ and $p_a(\xi)=q_a(\xi)\psi_a$. For a finite relation $\sum_{a\in S}c_a\psi_a=0$ over $K$, put

$$
D=\prod_{b\in S}q_b(\xi),\qquad
m_a=p_a\prod_{b\in S\setminus\{a\}}q_b.
$$

Then $D\ne0$ and $m_a(\xi)=D\psi_a$ for $a\in S$. Apply `w177561` to the relation $\sum_a c_a m_a(\xi)=0$. Cancellation of $D$ yields $\sum_a\phi(c_a)\psi_a=0$. Independence over $F$ implies $\phi(c_a)=0$ for all $a\in S$. Since this holds for every $F$-linear functional on $K$, the dual-separation lemma implies $c_a=0$. This proves independence over $K$ without assuming $K/F$ is finite.

**Match the transcendence degrees (`w877883`, lines 221–230).** Assume $F$ has characteristic zero. Let $J:E\hookrightarrow L$ be the given $F$-embedding of the finitely generated extension $E/F$, with image in $F(\xi)$. Corestrict $J$ to $E'=K(J(E))$ and call this map $j$. By construction $K(j(E))=E'$. Choose a transcendence basis $z$ of $E/F$. The monomials in $J(z)$ are linearly independent over $F$ and belong to $F(\xi)$; the preceding lemma makes them linearly independent over $K$. Hence $j(z)$ is algebraically independent over $K$. The earlier algebraicity lemma `w897264.v784864`, applied to $j$, $z$ and the generation property, gives algebraicity of $E'$ over $K(j(z))$. Thus $j(z)$ is a transcendence basis and

$$
\operatorname{trdeg}_K E'=\operatorname{trdeg}_F E.
$$

The proof invokes the supplied `GeneralTypeDescends` input with this equality and the generation property. This transfers general type of $E'/K$ to $E/F$; it does not establish general-type descent independently of that input.

**Relative algebraic closedness over the smaller field (`w281695`, lines 232–251).** Here characteristic zero is required for $\Omega$, and $F/\Omega$ is algebraic as well as algebraically closed. An element $a\in\Omega(\xi)$ algebraic over $\Omega$ is represented by $c\in F$: its minimal polynomial over $F$ is irreducible and of degree one. Choose $p,q$ over $\Omega$ with $p(\xi)=q(\xi)c$ and $q(\xi)\ne0$. Map the polynomial $p-cq$ to $K$ and apply `hK`. Injectivity of $F\hookrightarrow K$ gives

$$
p(x)=q(x)c\quad\text{for every }x\in F^\nu\text{ with }I_\Omega(\xi)\subseteq I_\Omega(x).
$$

There is at least one such $x$ with $q(x)\ne0$: otherwise `toF` applied to the coefficient-mapped polynomial $q$ would imply $q(\xi)=0$. For each $\Omega$-automorphism $\sigma$ of $F$, the tuple $\sigma(x)$ satisfies the same kernel inclusion. Since $p,q$ have coefficients over $\Omega$, their evaluations commute with $\sigma$, giving both

$$
p(\sigma(x))=q(\sigma(x))c,\qquad
p(\sigma(x))=q(\sigma(x))\sigma(c).
$$

The denominator remains nonzero, so $\sigma(c)=c$. The algebraic closure $F/\Omega$ in characteristic zero is Galois; the fixed-field lemma `InfiniteGalois.mem_bot_iff_fixed` implies $c$ comes from $\Omega$. This proves that $\Omega$ is relatively algebraically closed in $\Omega(\xi)$.

#### How the bounded equations control the model

The following details explain the bounded-coordinate step of `pre`. Use $k_0=\overline{\mathbb Q}$ and retain the model
fields and embeddings of `pre`. The size predicates here are the predicates of
the released proof, rather than logarithmic heights or bounds on extension degrees.

**Transporting a size certificate (P.M19827 259–261, `w064912`).**
[Original](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L259-L261);
[reading `size_at_most_map_iff`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L264-L266).
For a field homomorphism $j:R\to L$, the predicate
$S_g(z,a)$ (`BoundedAlgebraicPresentation z g a`) holds if and only if
$S_g(j\circ z,j(a))$ holds. Its integer-polynomial witness is the same in
both directions. The cardinality condition, nonzero polynomial condition and
size condition are unchanged. With the `none` coordinate denoting $a$, the
identity of evaluations is

$$
H(j(a),j(z))=j(H(a,z)).
$$

The coefficient map is the integer algebra map induced by $j$; injectivity of
$j$ gives the reverse implication for vanishing. No algebraic independence of
$z$ is required for this lemma.

**Why the joint ideal is a minimal prime (P.M19827 262–284, `w750059`).**
[Original](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L262-L284);
[reading `bounded_generators_of_defect_ideal_equations`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L267-L289).
Take $e:\iota\to\Omega$ generating $\Omega/k_0$ and $\rho:\nu\to R$.
Let $g\ge1$, $|\iota|+|\nu|\le g$; the parameter kernel $I_{k_0}(e)$
satisfies `KernelConsequences g`. The family $T$ consists of polynomials in the
joint variables satisfying `productCoeff g`. The hypothesis `gen` is the
following equivalence for every field extension $E/\Omega$ and tuple $x$:

$$
I_\Omega(\rho)\subseteq I_\Omega(x)
\quad\Longleftrightarrow\quad
A_e(x)=0\text{ for every }A\in T.
$$

Here $A_e$ is obtained by evaluating just the parameter variables of $A$ at
$e$, leaving the other variables indeterminate. In the polynomial ring
$k_0[X_i,Y_l]$ define

$$
J=\big(T\cup\{P(X):P\in I_{k_0}(e),\ \operatorname{productCoeff}(g,P)\}\big),
\qquad I=I_{k_0}(e,\rho).
$$

The source uses the injection `Sum.inl` for the parameter-only polynomials.
The reindexing rule preserves their size bound because the injection is
one-to-one and $g\ge1$. Both types of generators lie in $I$: for $T$ use
`gen` at $\rho$ and for the parameter-only polynomials use evaluation after
renaming. Thus $J\subseteq I$, and $I$ is prime as an evaluation kernel in a
field. To apply the supplied `tupleAndIdealClosureBounds` input, it remains to
show minimality of $I$ over $J$.

Let $\mathfrak p$ be any prime satisfying $J\subseteq\mathfrak p\subseteq I$.
In lines 271–274 the source realizes $\mathfrak p$ as the kernel of a tuple
$x$ in the field

$$
E=\operatorname{Frac}(k_0[X,Y]/\mathfrak p).
$$

Its coordinates are the images of the residue classes of the variables.
For every joint polynomial $Q$,

$$
Q(x)=0\quad\Longleftrightarrow\quad Q\in\mathfrak p.
$$

Indeed evaluation is the quotient map followed by the injective map into the
fraction field. Write $x_X,x_Y$ for the two restrictions of the tuple.
Pulling $\mathfrak p$ back along the parameter-variable inclusion gives a
parameter ideal contained in $I_{k_0}(e)$, since $\mathfrak p\subseteq I$.
It contains all size-$g$ members of $I_{k_0}(e)$ because $J\subseteq\mathfrak p$.
The `KernelConsequences` hypothesis gives the reverse ideal inclusion, so
$I_{k_0}(x_X)=I_{k_0}(e)$. This is where bounded generation of the parameter
relations is needed; having just a finite list of arbitrary relations would
not suffice.

The field-lifting lemma `w329800.S.w620623` now supplies a $k_0$-embedding
$\phi:\Omega\to E$ sending $e_i$ to $(x_X)_i$. The source makes $E$ an
$\Omega$-algebra using this map and supplies the scalar tower over $k_0$.
Thus the combined tuple is $(\phi(e),x_Y)$. For $A\in T$ the containment
$J\subseteq\mathfrak p$ gives $A(x)=0$. The identity `ev` turns this into
$A_e(x_Y)=0$, so `gen` gives $I_\Omega(\rho)\subseteq I_\Omega(x_Y)$.
For every $Q\in I$, its specialization $Q_e$ belongs to $I_\Omega(\rho)$
by `ev`. Hence $Q_e(x_Y)=0$, and applying `ev` again gives $Q(x)=0$.
Consequently $Q\in\mathfrak p$. This proves $I\subseteq\mathfrak p$, and
therefore $I=\mathfrak p$.

The minimal-prime part of the closure input now gives bounded generators for
$I$ at size $U(25,g)$. Along with the coordinate count bound this is precisely
`BoundedDefectTuple (U 25 g) (e,ρ)`. Neither the equality $J=I$ nor a bound on
all elements of $I$ is asserted. The application in `pre` uses $g=2s+2$ here,
and only subsequently invokes the coordinate-size estimate at $U(65,2s+2)$.

**Why bounded generators suffice for recovering the parameter kernel.**
The lemma `w020736.le` in
[P.M99259 14–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99259.lean#L14-L18)
([reading `KernelConsequences.of_dist_le2` and `.le`](../Edition/P/AdditionalResults/B/BoundedPolynomialMonotonicity.lean#L20-L24))
is an ideal-generation argument. If $I$ is generated by a set of size-$g$
polynomials, it equals the ideal generated by all size-$g$ members of $I$:
one inclusion follows from containment of the specified generators in this
larger set, and the other follows because all of its members belong to $I$.
Thus to prove $I\subseteq J$ it suffices to prove membership in $J$ of every
size-$g$ member of $I$. This is exactly the direction used for the pullback
of the prime $\mathfrak p$ in the preceding argument; no degree bound on
arbitrary ideal combinations is involved.

**Lifting a parameter field from equality of evaluation kernels.**
[P.M99418 47–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99418.lean#L47-L60)
(`w620623`; [reading `exists_int_lift_of_reduction`](../Edition/P/UniformPoints/G/GenericLinearFormSpecialization.lean#L53-L66))
takes a tuple $w$ generating a field $W/k$ and a tuple $r$ in another field $L/k$,
with $I_k(w)=I_k(r)$. The source first shows that $W$ is the fraction field of
$A=\operatorname{im}(\operatorname{ev}_w)$, using field generation to write
each element of $W$ as a fraction of polynomial evaluations.
The range-restricted evaluation map onto $A$ is surjective. The implication
$P(w)=0\Rightarrow P(r)=0$ allows evaluation at $r$ to factor through this
surjection, giving a $k$-algebra map $f:A\to L$ with $f(P(w))=P(r)$.
To prove injectivity, write an element in the kernel of $f$ as $P(w)$ by
surjectivity; $P(r)=0$ implies $P(w)=0$ by the other kernel inclusion.
The fraction-field lift of the injective map $f$ is now defined on all of $W$.
Evaluating this lift on the images of the variable polynomials proves that it
sends $w_i$ to $r_i$ for each $i$. This is the embedding used to equip the
fraction field of the prime quotient with its $\Omega$-algebra structure.
The argument needs equality of full kernels. In general, agreement on bounded
tests alone would leave higher degrees open. Here bounded generation and the
known inclusion of kernels supply the other inclusion.

#### Assembly of the bounded field model

**Generic relations and the smaller fields (lines 384–420).** Evaluate the parameter variables of each equation $A\in T$ at $e$, leaving the point variables indeterminate, to obtain a polynomial $A_e$ over $\Omega$. The evaluation identity `ev` (P.M19827 24–27) identifies evaluation of $A_e$ with evaluation on the combined tuple. For every field extension $E/\Omega$ and every $x\in E^N$ the proof establishes

$$
I_\Omega(\xi)\subseteq I_\Omega(x)
\quad\Longleftrightarrow\quad
A_e(x)=0\ \text{for all }A\in T.
$$

For the forward implication every $A_e$ belongs to $I_\Omega(\xi)$ by the generic-point test over $K$. Conversely every polynomial over $\Omega$ vanishing at $\xi$ vanishes on the $K$-fibre; the Nullstellensatz over $K$ gives the radical-ideal implication at every $E$-valued solution (P.M19827 28–33). In particular a relation over $K$ holding at $\xi$ holds at every $K$-tuple satisfying the $\Omega$-kernel inclusion.

Every coefficient of an original ratio polynomial $a_o$ has a polynomial over $k_0$ that vanishes at that coefficient and the parameters, but not at some alternative value with the parameters unchanged. The separating-polynomial lemma (P.M19827 40–46) specializes the parameter variables and obtains a nonzero univariate polynomial over their generated field. Each coefficient is therefore algebraic over the image of $\Omega$, hence algebraic over the image of $F$. As $F$ is algebraically closed, it lies in the image of $F$ in $K$. This yields polynomials $b_o$ over $F$ with $a_o=\operatorname{map}(F\to K)(b_o)$, without increasing degree because the coefficient map is injective. The field-model lemma (P.M19827 185–194) takes $R=\Omega(\xi)$ and $M=F(\xi)$ as fields in $L$, with model coordinates $\rho$, the $\Omega$-embedding $j:R\to M$, and the $F$-embedding $v:M\to L$ satisfying $v(j(\rho_i))=\xi_i$. Here $R$ is generated over $\Omega$ by $\rho$, and $M$ is generated over $F$ by $j(\rho)$. Evaluation kernels over $\Omega$ are unchanged by these embeddings. Thus the generic relation characterization just proved holds also for the model $\rho$.

**Bounding the coordinates and choosing primitive elements (lines 421–467).** Choose a transcendence basis $t$ of $\Omega/k_0$ from $e$ and a transcendence basis $y$ of $R/\Omega$ from $\rho$ (P.M19827 47–57). Their combined tuple $z=(t,y)$, with $t$ mapped into $R$, is a transcendence basis of $R/k_0$ with at most $s$ coordinates. For brevity write $S_h(z,a)$ for the source's `BoundedAlgebraicPresentation z h a` predicate (an integer-polynomial size condition, not a logarithmic height). To apply the coordinate-size input, the source first bounds the joint evaluation kernel of $(e,\rho)$ using [P.M19827 262–284](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L262-L284). The ideal generated by the fibre equations and the bounded parameter relations lies in that kernel. Any prime between them has exactly the same parameter kernel: realize the prime by a tuple in the fraction field of its quotient ring, use bounded generation to recover the full parameter relations, and identify its parameter field with $\Omega$. The remaining coordinates then satisfy the specialized fibre equations, so the generic relation characterization forces every relation of $(e,\rho)$ into the prime. This proves minimality and permits the minimal-prime generator bound. With input $2s+2$, the kernel budget is $U(25,2s+2)$ and the coordinate-size input gives $S_{U(65,2s+2)}(z,a)$ for each coordinate $a$ of $(e,\rho)$.

The coefficient bounds for the $b_o$ follow by applying the separating-polynomial size lemma P.M19827 292–319, transporting the polynomial relations and both evaluation witnesses along the embeddings. The lemma argues by contradiction. If the joint tuple of the proposed coefficient and basis coordinates has no bounded nonzero relation, its bounded relation tests agree with an algebraically independent tuple. Extend this agreement to the parameter tuple and the alternative coefficient value. The transported separating polynomial makes the new distinguished coordinate algebraic over the new parameters, while the bounded relations for those parameters make them algebraic over the new basis coordinates. This contradicts algebraic independence. The resulting size for all coefficients over $j(z)$ is at most $g$, by the stated choice of $g$.

Each polynomial $b_o$ has at most $(c+1)^s$ monomials in its support, by P.M19827 65–71. There are $N+2\le s+2$ such polynomials. Hence the combined number of support coefficients plus the number of coordinates of $(e,\rho)$ is at most $B$. The primitive-sum lemma (P.M19827 328–338) applies separately to the support coefficients and to $(e,\rho)$. It gives a linear combination $\omega\in F$ of the support coefficients and a linear combination $\theta\in R$ of the coordinates, both with nonnegative integer weights. The images of the former coefficients lie in $k_0(j(z),\omega)$ inside $M$. Every coordinate of $(e,\rho)$ lies in $k_0(z,\theta)$ inside $R$. In particular

$$
R=k_0(z,\theta).
$$

The two combinations satisfy the size-$U(2,G)$ predicates over their respective basis tuples. The conversion to a nonzero polynomial relation at size increased by two (P.M19827 287–291) supplies the relation for $\theta$, with total degree at most $U(3,G)+2$. Write the relation as $P(z,\theta)=0$. Since $z$ is algebraically independent, substituting it leaves a nonzero polynomial in the last variable. The minimal polynomial of $\theta$ over $k_0(z)$ divides this polynomial. As $R=k_0(z,\theta)$, its degree is $[R:k_0(z)]$, hence at most $U(3,G)+2$.

**The ratio field after descent (lines 466–514).** The evaluation bound P.M19827 339–349 gives size $U(2,G)$ for $b_o(j(\rho))$. Each evaluation belongs to $\Omega(j(R),\omega)$, by the coefficient containment and generation of $R$. Form the ratios $w_i=b_{\mathrm{some}(i)}(j(\rho))/b_{\mathrm{none}}(j(\rho))$. The denominator is nonzero because its image under $v$ is the original nonzero denominator. The division lemma (350–352) gives size $U(3,G)$, so the ratios have nonzero polynomial relations of degree at most $U(3,G)+2$ over the basis $j(z)$. The output extends the ratio tuple by repeating $w_0$ at the parameter indices and extends $e$ by zeros at the ratio indices. Repeating an entry preserves the generated field, and adjoining zeros preserves $\Omega$. This aligns the two index sets in the trace-height input.

Two field properties complete the argument. The relative algebraic closedness of $\Omega$ in $R$ is proved using [P.M19827 232–251](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L232-L251). An element algebraic over $\Omega$ in $\Omega(\xi)$ lies in the image of $F$, and is represented as $p(\xi)/q(\xi)$ with $\Omega$-coefficients and nonzero denominator. The generic-point test transfers the cleared relation to the $F$-valued solutions. There is such a solution where $q$ is nonzero, by the Nullstellensatz. Applying every $\Omega$-automorphism of $F$ to that solution shows the element of $F$ is fixed by all these automorphisms, hence is in $\Omega$ by the characteristic-zero Galois fixed-field theorem. Injectivity of the model embeddings gives the required assertion in $R$.

The general-type condition descends from $K(v(w))$ to $F(w)$ by P.M19827 196–230. The generic-point test and the Nullstellensatz allow applying any $F$-linear functional $K\to F$ to the coefficients of a polynomial-evaluation relation. After clearing denominators, an $F$-linearly independent family in $F(\xi)$ therefore stays linearly independent over $K$. All the resulting coefficients vanish under every such functional, so are zero. Applying this to monomials in a transcendence basis gives algebraic independence over $K$, and consequently the equality of transcendence degrees required by the earlier general-type descent theorem. The ratio field over $F$ is nontrivial because otherwise each $v(w_i)$ would belong to the image of $F$ in $K$, contradicting the original nontriviality over $K$. This supplies the precise field and polynomial data for the call to P.M05357. See the [reading proof](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L368-L519) and its [auxiliary model and size lemmas](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L190-L357).

### Choosing bounded primitive elements in the two field models

The primitive-sum step above uses [P.M19827 72–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L72-L118), original `v418731`. For a finite family $(c_l)_{l\in I}$ integral over a characteristic-zero field $k$, suppose each minimal polynomial has degree at most $g$. The proof constructs nonnegative integer coefficients $n_l\le g^{|I|}$ such that every $c_l$ lies in the field generated over $k$ by $\sum_l n_lc_l$.

Embed the ambient field into an algebraic closure $A$ by $\phi$. In $A^I$ form the finite set $S$ of tuples of roots of the respective minimal polynomials, deleting the tuple $\phi(c)$ itself. Each root set has at most $g$ elements, so $|S|\le g^{|I|}$. For every $\rho\in S$ the linear polynomial
$$
L_\rho(X)=\sum_l(\phi(c_l)-\rho_l)X_l
$$
is nonzero: some coordinate differs from $\phi(c_l)$. The proof chooses the coefficients simultaneously outside the zero sets of all these polynomials. If every tuple in the grid $\{0,\ldots,g^{|I|}\}^I$ were a zero of at least one $L_\rho$, their product would vanish on the grid. Its degree in each variable is at most its total degree $|S|$, which is strictly less than the grid size in that variable. The grid lemma would give a zero polynomial. Since $A$ is a field, some factor would be zero; evaluation at each coordinate unit vector would then give $\rho_l=\phi(c_l)$ for every $l$, contrary to the deletion of $\phi(c)$.

Fix a tuple of integers outside these zero sets. Let $M=k(c_l:l\in I)$ and $a=\sum_l n_lc_l$. The extension $M/k$ is finite because the family is finite and algebraic. Any $k$-embedding of $M$ into $A$ agreeing with $\phi$ on $a$ gives a tuple of roots of the original minimal polynomials. If this tuple differed from $\phi(c)$, the chosen coefficient tuple would separate the two images of $a$. It therefore agrees on every generator, hence agrees on $M$. By the characteristic-zero primitive-element criterion used in the source, this implies $M=k(a)$. The final inclusions in lines 113–118 transport this generation statement back along the inclusion of $M$ in the original ambient field.

In [P.M19827 328–338](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L328-L338), the base field for this argument is instead $\overline{\mathbb Q}(z)$. Assume $z$ is algebraically independent and $|z|+1\le g$. A bounded algebraic presentation of size $g$ for each $w_l$ then yields a nonzero relation of total degree at most $g+2$ with $z$, hence an algebraic element with minimal polynomial degree at most $g+2$ over this base. The primitive-element lemma gives weights at most $(g+2)^{|I|}$. The condition
$$
(g+2)^{|I|}+2|I|+g+1\le G
$$
allows these integers to be used as bounded coefficients in the sum-evaluation lemma at size $G$. Each summand is the monomial of degree one in its corresponding coordinate with the chosen integer coefficient; the coefficient bound follows strictly from the displayed budget. Applying the sum-evaluation lemma (P.M19827 322–327) yields a bounded algebraic presentation at $U(2,G)$ for the chosen primitive element. The inclusion of every original $w_l$ in $\overline{\mathbb Q}(z,a)$ is transported from the primitive-element theorem by the inclusion of the base field and of the chosen sum.

This explains the separate uses of the primitive-element lemma in `pre`: it is applied to the actual coefficient family in $F$ and to the joint tuple $(e,\rho)$ in $R$. The natural-integer weights ensure size control in the presentation predicate. The later relative-generator lemma in P.M86469 51–74 only needs a primitive element in a $k$-linear span and does not impose these same integer-weight bounds. See [reading `exists_scalar_mul_integral_poly`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L77-L123).

### Why a separating polynomial bounds the size of a coefficient

The preparatory field model uses a stronger statement than algebraicity of its coefficients over the parameter field. In [P.M19827 287–319](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L287-L319), the size predicate $S_g(z,a)$ requires a nonzero integer polynomial of bounded size vanishing at the option-indexed tuple $(a,z)$, together with $|z|\le g$. The integer coefficients are part of this predicate; a relation over an arbitrary coefficient field with small degree alone is not sufficient.

When $|z|+1\le g$, `w176594` converts a witness for $S_g(z,a)$ to a nonzero polynomial over $\overline{\mathbb Q}$ with `productCoeff` bound $g+2$, still vanishing at $(a,z)$. The integer-to-algebraic-number coefficient map is injective. The bounded polynomial input gives the new coefficient bound and the evaluation identity ensures the relation is unchanged.
For the separating-polynomial lemma `w215399`, write $k_0=\overline{\mathbb Q}$ and assume $|z|+|\eta|+1\le g$, $S_g(z,\eta_i)$ for every $i$, and a size-$g$ polynomial $P$ over $k_0$ with
$$
P(c,\eta)=0,\qquad P(c',\eta)\ne0.
$$
The second condition shows that the specialized univariate polynomial $P(T,\eta)$ is nonzero. The conclusion is $S_{U(10,g+2)}(z,c)$.

Put $g'=g+2$. To obtain the integer relation, line 294 starts from a nonzero relation over $k_0$ of size at most $U(9,g')$. Converting it to an integer polynomial costs one more application of the growth bound, giving $U(1,U(9,g'))=U(10,g')$. Why does the input need nine applications? This is the hypothesis of the extension step in `P.M89610 36–37`.

Suppose no nonzero relation over $k_0$ of size at most $U(9,g')$ vanishes at $(c,z)$. In an algebraically closed extension $E$ choose an algebraically independent tuple $y$ indexed by the same option type as $(c,z)$. The proof takes an algebraic closure of the fraction field of a polynomial ring and uses its variables. The two tuples agree on vanishing for every polynomial of size at most $U(9,g')$. Only the zero polynomial within that bound can vanish at either tuple.
Apply the equivalence-extension input to this agreement, adjoining the extra tuple $(c',\eta)$ on the first side. The variable-count inequality follows from $|z|+|\eta|+1\le g$, with one further coordinate for $c'$. This produces $w$ in $E$ indexed by the same option type as $(c',\eta)$ and agreement at the smaller bound $g'$ for the joint tuples
$$
((c,z),(c',\eta))\quad\text{and}\quad(y,w).
$$
The local lemma in lines 302–308 obtains the corresponding bounded vanishing equivalence on every injectively reindexed subtuple. It uses the polynomial bound for renaming along an injection, rather than an assumption that all full evaluation kernels are equal.

Apply this equivalence first to the coordinates occupied by $c,\eta$, and then to those occupied by $c',\eta$. It transfers both the vanishing and the nonvanishing:
$$
P(y_{\mathrm{none}},w_{\mathrm{some}})=0,\qquad
P(w_{\mathrm{none}},w_{\mathrm{some}})\ne0.
$$
By the specialization lemma [P.M19827 40–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L40-L46), the first distinguished coordinate $y_{\mathrm{none}}$ is algebraic over $k_0(w_{\mathrm{some}})$. That lemma views the multivariate polynomial as univariate in the distinguished coordinate, evaluates the other coefficients, and uses the nonvanishing at the alternative value to establish a nonzero polynomial after specialization.

For each $\eta_i$, the conversion from its integer presentation gives a size-$(g+2)$ nonzero polynomial $Q_i$ over $k_0$ vanishing at $(\eta_i,z)$. Reindex the joint tuples again to transfer $Q_i$ to $(w_{\mathrm{some}(i)},y_{\mathrm{some}})$. The polynomial itself remains nonzero; independence of $y_{\mathrm{some}}$ ensures its specialization in the distinguished coordinate is nonzero. Thus each $w_{\mathrm{some}(i)}$ is algebraic over $k_0(y_{\mathrm{some}})$.
Every element of the field generated by these $w_{\mathrm{some}(i)}$ over $k_0$ is algebraic over $k_0(y_{\mathrm{some}})$, as follows by field-generation induction. Transitivity of algebraicity now makes $y_{\mathrm{none}}$ algebraic over $k_0(y_{\mathrm{some}})$, contradicting the independence of the whole tuple $y$. This is the contradiction in lines 316–319. It gives the required bounded relation without bounding the alternative value $c'$.
See [reading `size_at_most_of_separating_polynomial`](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L297-L324).

**Evaluating a polynomial with bounded coefficients.** The sum-evaluation lemma [P.M19827 322–327](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L322-L327) requires that the number of variables plus the number of summands plus $|z|+2$ be at most $G$. The bounded polynomial input then sums the size-$G$ polynomials with resulting bound $U(1,G)$. The coordinate sizes can also be increased to this budget. The quotient/evaluation closure input then gives size $U(2,G)$ for the evaluation of the sum. Independence of the reference basis $z$ is required in that input.

In `w824522` (lines 339–349) let $a$ be a polynomial over $F$ and $\xi$ its evaluation tuple in the extension. The proof represents its evaluation using separate variables for every coefficient indexed by $\operatorname{supp}(a)$ and for every coordinate of $\xi$. In particular the new polynomials have the forms
$$
A_m(C,X)=C_m X^m,\qquad m\in\operatorname{supp}(a).
$$
They have degree at most $1+\deg a$ and coefficients zero or one. Their evaluations at the combined tuple sum to $a(\xi)$, with the coefficients embedded from $F$. The sum-evaluation lemma applies to the combined variable count and the summand count under the exact sufficient inequality
$$
2|\operatorname{supp}(a)|+|\nu|+|\tau|+\deg a+2\le G,
$$
where $\nu$ indexes $\xi$ and $\tau$ indexes $z$. This explains why the support cardinality occurs twice: once in the new variables and once in the finite family of summands. The conclusion is $S_{U(2,G)}(z,a(\xi))$.
For division (lines 350–352), the same quotient closure input at size $G$ is applied directly to the pair $(a,b)$ and the two coordinate polynomials, with the explicit hypothesis $b\ne0$ and the variable-count bound $|\tau|+2\le G$. It gives $S_{U(1,G)}(z,a/b)$, not $S_G(z,a/b)$. In the preparatory theorem the polynomial evaluations have already acquired size $U(2,G)$, so the division raises that budget to $U(3,G)$. Compare [reading evaluation and division lemmas](../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L327-L357).

### Transferring dominance between parameter fibres

The result in [P.M29087 205–221](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L205-L221), original `w087040`, reading `uniform_dominance_transfer`, takes a bounded family of equations $T$ and two parameter tuples $\kappa,\eta$ in an algebraically closed uncountable field $K$ over $\overline{\mathbb Q}$. For the parameter index set $\iota$ and ambient dimension $N$, assume $|\iota|+N\le s$ and that every $A\in T$ satisfies `productCoeff s` (P.M16746 24–25). Write $X_\lambda$ for the fibre at $\lambda$. The tuple $\eta$ satisfies the bounded-defect predicate and $\kappa$ satisfies the framework conditions relative to $I(\eta)$ at the prescribed larger budget. The conclusion is that a dominance witness for $X_\kappa$ implies a dominance witness for $X_\eta$. The fibres may differ, and the index of the new witness may change.

In [P.M29087 80–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L80-L125), the lemma `first` replaces the ambient field of the generic tuple by its generated field and embeds the given general-type ratio field $W$ there. It obtains $d\le N$ with $d>0$, and generators $w$ indexed by $\operatorname{Option}(\operatorname{Fin}d)$, with the coordinates indexed by `some` algebraically independent. The generator presentation gives a common nonzero denominator and numerators in the generic coordinates. The minimal-relation input supplies a nonzero polynomial $R$ generating the evaluation kernel of the embedded tuple, of total degree at most $(N+1)(c+2)^N$. The degree in the distinguished variable is the last-generator minimal polynomial degree of that embedded tuple. The monomial arrays $M,M'$ for the ratios and $R$ have total degrees at most $B$. The proof retains the additional bound on the distinguished exponents in $M'$ relative to the original tuple $w$, using the minimal polynomial degree comparison under the embedding. These bounds also control the subsequent transfer.

In [P.M29087 158–203](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L158-L203) (`mid`), the proof shows that the target fibre has prime vanishing ideal. Each monomial array has cardinality at most $m$ if $(B+1)^{s+1}\le m$. Thus the coefficient block (the numerator and denominator coefficients together with the coefficients of $R$) has cardinality at most $(s+2)m+m$. Write $a$ for this entire original coefficient tuple. The comparison lemma `w700363` produces a new tuple $a'$ such that $(\kappa,a)$ and $(\eta,a')$ agree on the bounded polynomial conditions required by the relation-transfer lemma, and

$$
I(\eta,a')\subseteq I(\kappa,a).
$$

This is full ideal inclusion in addition to bounded agreement. Applying the polynomial relation-transfer lemma at a generic tuple of $X_\eta$ shows that the designated ratios remain algebraically independent and that the transferred tuple of ratios satisfies the transferred polynomial relation. Restricting the displayed ideal inclusion to the relation-coefficient block gives $I(r')\subseteq I(r)$, where $r,r'$ are the old and new coefficients of $R$.

The lemma [P.M29087 20–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29087.lean#L20-L51) (original `w745322`) uses this direction of inclusion. It forms the fields generated by each relation-coefficient tuple over $\overline{\mathbb Q}$, and the extensions generated by their corresponding tuples of field generators. The descent lemma supplies general type and the required degree comparison for the old presentation over its coefficient field. The already proved specialization theorem then transfers general type to the new presentation over its coefficient field, and the base-change lemma transfers it to the new extension over $K$. Finally P.M29087 127–155 (original `v761359`) turns the new ratios into a dominance witness. Repeating numerator indices via a surjection preserves the generated field, and a selected independent ratio is transcendental, ruling out the bottom intermediate field.

The budgets are explicit. In the order of definitions at P.M29087 53–56, put

$$
\begin{aligned}
c&=(s+2)^{2^{s+16}},\\
B&=U(9,s)+(s+1)(c+2)^s+c+s,\\
m&=(B+1)^{s+1},\\
p&=(B+9)(m+s),\qquad g=99(p+1).
\end{aligned}
$$

The inequalities at lines 73–78 and $N\le s$ verify the hypotheses of `mid` with these choices. The budget for the framework conditions is $U(35,U(20,U(9,U(9,U(3,g)))))$. The proof at lines 58–71 bounds this by $\operatorname{ackIterate}(7,100^3,s)$. The five nested $U$ applications are bounded by $U(76,g)$ and then by the indexed Ackermann estimate for $U$, applied to the already controlled $g$. This bound controls the parameter transfer. The index of the resulting dominance witness can vary. See the [reading proof](../Edition/P/UniformPoints/G/GeneralTypeDominanceTransfer.lean#L26-L227).

### How a bounded family of equations becomes a parameterized fibre

The separating-polynomial input for equations over $\Omega=\mathbb Q(t)$ is constructed in [P.M65767 18–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M65767.lean#L18-L63) (original `w856426`, reading `uniform_box_bound_of_inputs`). Its conclusion is the predicate `UniformBoxBoundFromDominance` in P.M16746 60–63. It assumes bounded-degree defining equations with coefficients in $\Omega$ and a dominance witness for $S$. The coefficient-field descent below removes this restriction for arbitrary coefficients in $k$.

First replace the possibly infinite family $T$ by a family $(g_i)_{i<n}$ chosen from $T$ with the same zero set. The finite-subset lemma gives $n\le(s+1)^N$, where $N\le s$ is the ambient dimension. For each $g_i$, the bounded monomial expansion uses indices $\alpha\in(\operatorname{Fin}(s+1))^{\operatorname{Fin}N}$, with coefficients $a_{i,\alpha}$ either zero or actual coefficients of $g_i$. Thus every $a_{i,\alpha}$ lies in $\Omega$. The coefficients may satisfy algebraic relations.

Replace these coefficients by independent *variables* in universal polynomials over $\overline{\mathbb Q}$, denoted `universalPolynomial N s i` in the reading edition. Their specialization at $(a_{i,\alpha})$ evaluates to $g_i$ in every ambient field used in the proof. In particular the fibre of the universal family at that tuple is exactly the original common zero set, after interpreting the equations in the ambient field. The proof uses this equality twice, first to transport dominance to the enlarged field and then to recover the hypersurface conclusion over $k$ (lines 41–46 and 52–63).

**Why dominance survives field extension.** The relevant lemma is [P.M73481 32–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L32-L60) (original `w910061`, reading `quarterMin`). For algebraically closed fields $k\subseteq K$ with $k$ of characteristic zero, let $X$ and $X_K$ be the common zero sets of the same family $(g_i)$ of polynomials over $k$, evaluated over $k$ and $K$ respectively. If $X$ satisfies the dominance condition at index $n$, the lemma proves the same condition for $X_K$ at index $n$.

Write $\xi$ for the original generic tuple and $E=k(\xi)$ for its coordinate field. The base-change input `BaseChangeProperties2` supplies a compatible extension $L'/K$ and a $k$-algebra embedding $j:E\to L'$. The image of every $k$-linearly independent family in $E$ is $K$-linearly independent. The proof uses finite generation of $E/k$ and the fact that its elements algebraic over $k$ already lie in $k$ (lines 34–36). The new tuple is $\xi'=j(\xi)$, interpreting each coordinate as an element of $E$. The two inputs to the lemma are stated in [P.M32657 70 and 84–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L70-L89). Earlier results in the proof supply both inputs.

The generic-point test for $\xi'$ must cover all polynomials over the larger field $K$. The auxiliary vanishing lemma ([P.M73481 17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L17-L19), original `w897614`) uses the Nullstellensatz. A polynomial vanishing on the common zero set over an algebraically closed field belongs to the radical of the ideal generated by the defining equations. It therefore vanishes on every extension-field solution, since some power evaluates to zero in a field. Applied over $K$, this gives the implication from vanishing throughout $X_K$ to vanishing at $\xi'$. This tuple solves all the defining equations by transport of evaluation along $j$.

For the converse (lines 47–55), fix $x\in X_K$. If a polynomial over $k$ vanishes at $\xi$, the original generic-point test and the vanishing lemma imply that it also vanishes at $x$. The linear-map factorization lemma ([P.M73481 12–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L12-L15), original `v236714`) thus gives a $k$-linear map $\varepsilon:E\to K$ satisfying $\varepsilon(Q(\xi))=Q(x)$ for every $Q$ over $k$. The factorization first passes through the quotient by the kernel of evaluation, identifies it with the image, and extends the linear map to the whole target space. Choose a $k$-basis $(e_\lambda)$ of $E$. The family $(j(e_\lambda))$ is $K$-linearly independent, so a second application of the factorization lemma gives a $K$-linear map $\ell:L'\to K$ with $\ell(j(e_\lambda))=\varepsilon(e_\lambda)$. Hence $\ell\circ j=\varepsilon$ as $k$-linear maps. Comparing the two $K$-linear maps on the monomial basis of $K[X_1,\ldots,X_N]$ yields

$$
\ell(P(\xi'))=P(x)\qquad(P\in K[X_1,\ldots,X_N]).
$$

In particular $P(\xi')=0$ implies $P(x)=0$ for every such $x$. The maps $\varepsilon$ and $\ell$ need only be linear.

The original numerator and denominator polynomials are extended coefficientwise to $K$. Their total degrees cannot increase (lines 37–46). If $r_i=a_i(\xi)/b(\xi)$ denotes an original ratio, the new ratio is $j(r_i)$. The new ratio field is $K(j(r_i):i<n)$. Were it the bottom intermediate field over $K$, every $j(r_i)$ would be in $K$. For any $r_i$ outside $k$, the pair $(1,r_i)$ is $k$-linearly independent, so $(1,j(r_i))$ must be $K$-linearly independent, a contradiction (lines 56–60). Thus the new ratio field is still nontrivial. The general-type condition is transported by [P.M73481 26–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L26-L31), original `v924429`. Restrict the codomain of the embedding of the original ratio field to the new ratio field, which is finitely generated over $K$ and generated by the images of the original generators, and apply `GeneralTypeStableUnderBaseChange`. These steps give every part of the dominance witness with the unchanged index $n$. See the [reading proof](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L17-L65).

To count the variables, put $q=(s+1)^s$ and

$$
b(s)=q^2+s^2+s+1.
$$

The coefficient-variable index set has cardinality $n(s+1)^N\le q^2$. Thus its cardinality plus $N+1$ is at most $b(s)$. The bounds on the degrees and integer coefficients of the universal polynomials give the required `productCoeff` predicate at $b(s)$. The first two auxiliary lemmas in the module (original `w428105` and `w411932`) control this budget and the composition of the framework's growth functions.

Embed $\overline{\mathbb Q}$ in $k$, using algebraic closedness and characteristic zero, and take the common extension $K$ supplied by the framework. The generic-point principle gives a parameter tuple $\eta$ with size parameter $m$; the proof enlarges the universal-equation budget to $m+b(s)$. The dominance-transfer input is applied first, and its output is passed to the fibre-power obstruction input. The latter supplies a polynomial $P$ in the parameter variables and $r$ copies of the $N$ point variables, where

$$
r\le C_2(m+b(s)),\qquad
C_2(u)\le\operatorname{ackIterate}(19,100^3,u).
$$

The polynomial $P$ is nonzero on at least one array in the fibre over $\eta$, and vanishes on rational arrays satisfying the specialized fibre equations and the prescribed parameter relations. It is not yet a polynomial in just the $N$ original point variables. This is exactly the type of the obstruction predicate in [P.M16746 57–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L57-L59).

Finally the source controls the total variable budget $n(s+1)^N+rN+1$ and the polynomial bound with `Control 19 (100 ^ 4) (m + budget s)`. It separately bounds $\operatorname{ackIterate}(19,100^3,m+b(s))$ by `Control 20 (100 ^ 1) s` using the bound on $m$ and the two auxiliary lemmas. The last line invokes `normalize_with_positions` (original `v537254`) with the original algebraic-independence hypothesis on $t$, membership of the actual coefficients in $\Omega$, the specialization data, and the nonvanishing and vanishing witnesses. Its output is transported along the fibre equality over $k$, yielding the desired bounded hypersurface. The proof of `normalize_with_positions` is in an earlier module.

See the [reading proof](../Edition/P/UniformPoints/U/UniformBoxGrowthAssembly.lean#L16-L68). The composition in [P.M93940 20–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93940.lean#L20-L30) supplies the generic-point, dominance-transfer and fibre-power inputs before passing this bounded hypersurface result into the recursive cover.

### How the lattice model gives the obstruction on a fibre power

The assembly [P.M14100 14–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M14100.lean#L14-L100) (original `w877684`, reading `point_bound_of_tuples_and_lattice`) uses three principal inputs alongside seven background lemmas. The three inputs give a bounded array containing a nontrivial general-type subfield, bounded generators of such subfields, and the lattice-model polynomial. Its conclusion is `PolynomialObstructionOnFiberPower`, before the reduction from a fibre power to one point.

The growth functions $C_1,C_2,C_3$ supplied by these inputs are used at different stages. The proof of the budget lemma [P.M69660 184–198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69660.lean#L184-L198) (original `w375114`) chooses

$$
\begin{aligned}
g_0&=3(s+C_1(s)s)+C_1(s)+4,\\
g_2&=U(1,C_2(U(25,g_0))+U(25,g_0)),\\
g_4&=C_3(U(35,g_2))+U(35,g_2).
\end{aligned}
$$

The final bound is $U(71,g_4)\le\operatorname{ackIterate}(19,100^3,s)$. The indexed composition argument uses the given pointwise iteration bounds on the three functions without assuming monotonicity.

**A minimal prime for the combined array (lines 22–63).** The first input gives $n\le C_1(s)$, an array $\xi$ of $n$ rows in the fibre at $\eta$, and a nontrivial general-type subfield $W$ inside the field generated by $(\eta,\xi)$ over $\overline{\mathbb Q}$. Every polynomial over $\overline{\mathbb Q}$ vanishing at $(\eta,\xi)$ vanishes at every such array with the same parameter tuple. The ideal $I$ used by the source has two families of generators, the bounded polynomials in the parameter evaluation kernel $I(\eta)$, renamed into the combined variables, and the fibre equations, renamed separately into each row. Its variable count is at most $s+C_1(s)s$. Any tuple $(\kappa,x)$ with $I(\eta)\subseteq I(\kappa)$ and all rows in the fibre at $\kappa$ therefore annihilates $I$. The converse is not asserted for arbitrary $\kappa$.

The minimal-prime lemma P.M69660 40–49 applies using the common-field input, the bounded kernel condition on $\eta$, and the common vanishing relations of the array. It shows that the evaluation kernel of $(\eta,\xi)$ is a minimal prime over $I$. The proof then passes to a field $K_0$ generated by a tuple $z$ with exactly this evaluation kernel, carrying an embedding $i:W\to K_0$ and a nonconstant element from $W$. The field-extension lemma provides a further embedding $j:K_0\to L$ into an extension of $K$ with the required independence and generic-point properties. The minimal-prime bounds control the presentation of the evaluation kernel of $z$.

**Returning the subfield generators to the model (lines 64–92).** Apply the bounded-subfield input over $K$ at budget $U(25,g_0)$ to the subfield generated by the image of $W$ under $j\circ i$. The presentation of the fibre for this application uses the bounded relations of $z$, with an empty parameter index set. The source obtains polynomials $a_o$ over $K$ with a common denominator and coefficients satisfying the bounded-algebraic predicate over the empty tuple. The latter condition allows the coefficient lifting lemma of P.M69660 120–147 to replace them by bounded polynomials $b_o$ over $\overline{\mathbb Q}$. Reindex these polynomials to the variables of $z$. Their evaluations at $z$ map under $j$ to the evaluations of the $a_o$ in $L$.

In particular the denominator $b_{\mathrm{none}}(z)$ is nonzero. Define $w_l=b_{\mathrm{some}(l)}(z)/b_{\mathrm{none}}(z)$. The equality of generated fields in line 88 is an equality after adjoining the images in $L$ over $K$. The fields inside $K_0$ may differ. The descent lemma P.M69660 84–100 uses independence under $j$ and the nonconstant element from $W$ to deduce that the field generated by $w$ over $\overline{\mathbb Q}$ is of general type and is not the bottom field.

**The polynomial and the rational-specialization condition (lines 93–100).** Apply the lattice-model input at $U(35,g_2)$ to $w$. Its polynomial $Q$ has nonzero evaluation at $w$ and vanishes on the appropriate specializations whose coordinates lie in the exceptional field. P.M69660 148–182 (original `fin`) transfers this vanishing back to a polynomial $P$ on the combined parameters and point coordinates. Its hypotheses include the minimal prime over $I$, the bounded polynomial numerators and denominator, the nonzero denominator at $z$, the equations for the ratios $w_l$, and the coefficient-field condition for the exceptional field. Its conclusion gives the required nonvanishing at $z$ and vanishing on tuples in the exceptional field satisfying $I$. In particular, a rational tuple $(\kappa,x)$ with the stipulated parameter-kernel inclusion and all rows satisfying the fibre equations annihilates $I$ by the earlier ideal argument. Its coordinates belong to the exceptional field, so $P(\kappa,x)=0$. The original array $\xi$ is a nonvanishing witness since $z$ and $(\eta,\xi)$ have the same evaluation kernel. This is the obstruction supplied to the next stage, with the original number of rows and the bound on the polynomial retained.

See the [reading assembly](../Edition/P/UniformPoints/L/LatticeModelPointBoundAssembly.lean#L19-L105).

### From an obstruction on a fibre power to a single-point separator

The last invocation in the preceding argument is [P.M73481 155–173](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L155-L173), original `v537254`, reading `normalize_with_positions`. Let $F=\overline{\mathbb Q}$, let $k$ be algebraically closed of characteristic zero, and let $K/k$ be the ambient field extension with the compatible $F$-algebra structures in the statement. Write $I(z)$ for the kernel of polynomial evaluation at a tuple $z$ over $F$. For actual parameters $\kappa\in k^\iota$ with coordinates in $\Omega=\mathbb Q(t)$, put

$$
S=\{u\in k^N:A(\kappa,u)=0\text{ for every }A\in T\}.
$$

The equations $T$ and obstruction $P$ have the bounded-coefficient predicate at $\gamma$, and $|\iota|+nN+1\le\gamma$. The separate degree hypothesis on $P$ is $\deg P\le B$. The parameter hypothesis `FrameworkConditions (U 9 γ) (defectIdeal Qbar η)` gives $I(\eta)\subseteq I(\kappa)$ (with $\kappa$ viewed in $K$), and the reverse implication for vanishing of polynomials satisfying the indicated bounded-coefficient predicate. In lines 166–167, the equivalence-extension input extends this bounded agreement of the parameter tuples to the combined parameter and point tuples: there is an array $w\in k^{n\times N}$ whose combined tuple $(\kappa,w)$ agrees with $(\eta,x)$ on vanishing of polynomials satisfying the predicate at $\gamma$.

For a defining equation $A\in T$, the variable injection sends a point index $l$ to $(i,l)$ and leaves parameter indices unchanged. Renaming along this injection preserves the required predicate. The evaluation identity in lines 162–164 identifies the renamed equation on the combined tuple with $A$ on row $i$. Thus every row of $w$ belongs to $S$, while $P(\kappa,w)\ne0$ by the implication from vanishing at $(\kappa,w)$ to vanishing at $(\eta,x)$ (lines 168–169).

It remains to show vanishing of $P(\kappa,y)$ for every array $y$ of rows in $S(\Omega)$. The rational specialization hypothesis alone only treats rows over $\mathbb Q$. The source invokes [P.M73481 76–105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L76-L105) (original `v343061`, reading `embed2`). Its argument works for any characteristic-zero coefficient field algebraic over $\mathbb Q$. In this invocation it is $F$.

For a finite tuple $z$ with coordinates in $\mathbb Q(t)$, represent each coordinate by $p_i(t)/q_i(t)$ with $p_i,q_i\in\mathbb Q[X_t]$ and $q_i(t)\ne0$. If the original representation has zero denominator, the proof replaces it by $0/1$. Algebraic independence of $t$ extends from $\mathbb Q$ to the algebraic coefficient field. The rational-substitution lemma (original `w348245`, lines 61–75) writes the substituted evaluation of any polynomial $Q$ as a quotient $H_Q/D_Q$ with nonzero denominator whenever all the $q_i$ evaluate nontrivially. It constructs this representation by polynomial induction, using common denominators for addition and multiplying numerator and denominator by $p_i,q_i$ for multiplication by a variable.

If $Q(z)=0$, algebraic independence forces the numerator $H_Q$ to be the zero polynomial. Hence every rational substitution of the independent parameters that avoids the denominator zeros produces a rational tuple $r$ with $I(z)\subseteq I(r)$. If $P$ vanishes on all rational tuples with this ideal inclusion, its substituted numerator $H_P$ vanishes at all such substitutions. More precisely, the polynomial $H_P\prod_i \iota_*(q_i)$, where $\iota_*$ extends coefficients from $\mathbb Q$ to $F$, vanishes at every rational assignment. If a denominator is zero, the product is zero. Otherwise the rational vanishing hypothesis applies. The infinite rational grid detects zero polynomials, including in the possibly infinite variable set $t$ since each polynomial depends on finitely many variables. Each denominator polynomial is nonzero, so $H_P=0$. Evaluation at $t$ gives $P(z)=0$. This proves a vanishing implication for the original $P$, so the degree bound is unchanged.

The proof applies this lemma at line 168 to the tuple $z=(\kappa,y)$ and verifies its hypothesis in lines 170–173. A rational tuple with $I(z)\subseteq I(r)$ splits into parameter and point blocks $(v,v')$. Renaming a polynomial in parameter variables alone gives $I(\eta)\subseteq I(v)$, using $I(\eta)\subseteq I(\kappa)$. Renaming the equations of $T$ into each point row shows that every row of $v'$ solves the fibre equations over $v$. These are exactly the two hypotheses of the rational obstruction. It follows that $P(v,v')=0$, and the preceding lemma gives $P(\kappa,y)=0$.

Finally [P.M73481 106–134](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73481.lean#L106-L134) (original `v957260` and `v062926`, reading `indexWeight` and `box_bound_of_separating_polynomial`) removes the point-row multiplicity without increasing the degree. Suppose no polynomial of degree at most $B$ vanishes on $S(\Omega)$ without vanishing on all of $S$. Induct on a finite set $J$ of row indices allowed to range over all of $S$. The other rows stay in $S(\Omega)$. For $J=\varnothing$, vanishing is the result just proved. In the successor step, freeze the parameters and every row except the newly allowed row $j$. Replace that row by the $N$ variables. This gives a polynomial over $k$ of degree at most $\deg P\le B$, since each substituted expression is a constant or a variable. It vanishes on $S(\Omega)$ by the induction hypothesis, so the assumption forces it to vanish on $S$. This proves the successor case. Taking $J$ to be the full index set makes $P$ vanish at the witness array $w$, a contradiction.

The conclusion is therefore precisely a polynomial over $k$ of total degree at most $B$, vanishing on $S(\Omega)$ and nonzero somewhere on $S$. The obstruction uses $nN+|\iota|$ variables. Substituting constants and coordinate variables reduces this to $N$ variables without increasing degree. See the [reading proof](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L66-L139) and [final assembly of this lemma](../Edition/P/UniformPoints/S/SpecializationAndUniformBoxBounds.lean#L160-L178).

### How to remove the restriction on the coefficient field

Before the recursion, [P.M24442 12–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L12-L37) (original `v879284`, reading `exists_vanishing_polynomial2`) removes a coefficient-field restriction on the separating-polynomial input. Let $t$ be a set of elements of the characteristic-zero field $k$, and let $\Omega=\mathbb Q(t)$ be the subfield they generate over $\mathbb Q$. The input $H$ supplies a separator of degree at most $c$ for a dominated set defined by equations of degree at most $\delta$ whose coefficients lie in $\Omega$. The set $Z$ in the conclusion is only cut out in degree $\delta$ over $k$. The conclusion retains its dominance hypothesis and gives a separator of degree at most $\max(\delta,c)$.

Let $\mathcal S$ be the set of all polynomials over $k$ of degree at most $\delta$ whose coefficients belong to $\Omega$ and which vanish at every point of $Z(\Omega)$. This is the set named `coeffSubalgebra` in the reading module (original `w719710`). Only its description as a set matters. The two cases follow the `by_cases` at original line 18.

* If some $B\in\mathcal S$ is nonzero at a point of $Z$, it is already the required separator. Its degree is at most $\delta\le\max(\delta,c)$ (lines 34–37).
* Otherwise every member of $\mathcal S$ vanishes on all of $Z$. The proof shows that the common zero set of $\mathcal S$ is exactly $Z$ (lines 19–31). The inclusion from $Z$ is this case hypothesis. For the reverse inclusion, take any one of the original defining polynomials $A$ of $Z$ and apply the coefficient decomposition below.

In [P.M36474 8–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M36474.lean#L8-L38) (original `v989340`), the finitely many nonzero coefficients of $A$ span a finite-dimensional $\Omega$-subspace of $k$. Choose a basis $(u_i)_{i<n}$ of this subspace and write the coefficient of each monomial as $\sum_i r_{\alpha i}u_i$ with $r_{\alpha i}\in\Omega$. The polynomials

$$
B_i=\sum_{\alpha\in\operatorname{supp}A}r_{\alpha i}X^\alpha
$$

satisfy $\deg B_i\le\deg A$ and

$$
A=\sum_{i<n}u_i\,\iota_*(B_i),
$$

where $\iota_*:\Omega[X]\to k[X]$ is coefficient extension. The extension $k/\Omega$ can be infinite. Only the span of the coefficients of $A$ needs to be finite-dimensional. The zero polynomial is included by allowing an empty basis. The proof reconstructs $A$ coefficient by coefficient using the basis expansion and the vanishing of coefficients outside its support.

The companion lemma [P.M36474 39–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M36474.lean#L39-L45) (original `w268712`) says that at a point $x\in\Omega^N$,

$$
A(\iota x)=0\quad\Longleftrightarrow\quad
B_i(x)=0\text{ for every }i<n.
$$

Evaluation gives the sum $\sum_i B_i(x)u_i$, and linear independence over $\Omega$ gives the forward direction because $x\in\Omega^N$ implies $B_i(x)\in\Omega$. The converse follows by substitution.

Returning to P.M24442, each $\iota_*(B_i)$ belongs to $\mathcal S$. Its degree is at most $\deg A\le\delta$, its coefficients lie in $\Omega$, and the evaluation lemma applies to every point of $Z(\Omega)$ because $A$ vanishes there. Thus any common zero of $\mathcal S$ annihilates every summand of $A$, hence annihilates $A$. Doing this for every original defining equation proves the reverse inclusion. The same set $Z$ is now presented by $\mathcal S$ with the coefficient restriction required by $H$. Apply $H$ with the original dominance witness, and enlarge its degree bound $c$ to $\max(\delta,c)$ (lines 32–33).

Only the second branch needs to descend the defining equations. In the first branch we already have the separator. See the corresponding [reading proof](../Edition/P/UniformPoints/R/RecursiveNondominatingPointCovers.lean#L18-L43) and [coefficient lemmas](../Edition/P/UniformPoints/I/IndependentCoefficientDecomposition.lean#L13-L50).

### How the recursive cut controls both the number and the degree

The recurrence in project 04, [P.M24442 lines 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24442.lean#L39-L41) (`w732326`, reading name `DegreeBound2`) uses two functions $c_1,c_2$. The first bounds the number and defining degrees of the irreducible pieces in a cover. The second contributes the separator bound $\max(s,c_2(s))$ at input degree $s$. Write $D(n,\delta)=\mathrm{DegreeBound2}(c_1,c_2,n,\delta)$. Then

$$
D(0,\delta)=c_1(\delta),\qquad
B_1=\max(\delta,c_1(\delta)),\quad
B_2=\max(B_1,c_2(B_1)),\quad
B_3=D(n,B_2),
$$
$$
D(n+1,\delta)=B_1(B_3+1)+B_1+B_3.
$$

In the [induction](../Edition/P/UniformPoints/R/RecursiveNondominatingPointCovers.lean#L49-L107)
(original `w545244`, P.M24442 43–101), the invariant is
$N<\operatorname{ht}(I_Z)+n$ for **every nonempty irreducible closed subset** $Z$ of the current set $X$, where $I_Z$ is the vanishing ideal. The induction assumes $N\le\delta$.
At $n=0$ the bound $\operatorname{ht}(I_Z)\le N$ rules out every such $Z$. The cover supplied by the decomposition hypothesis must therefore be empty.

For the successor case, first decompose $X$ into at most $c_1(\delta)\le B_1$ irreducible pieces, each defined in degree at most $B_1$. For a piece $Z$ admitting a dominance witness, choose the separator $P$ of degree at most $B_2$. The cut $Z\cap V(P)$ contains $Z(\Omega)$ and misses a point of $Z$ where $P$ is nonzero. For every nonempty irreducible closed subset $Y$ of this cut,

$$
I_Z\subsetneq I_Y.
$$

The inclusion follows from $Y\subseteq Z$, and $P\in I_Y\setminus I_Z$ witnesses strictness. The height inequality for comparable prime ideals gives $\operatorname{ht}(I_Z)+1\le\operatorname{ht}(I_Y)$, so the successor invariant implies $N<\operatorname{ht}(I_Y)+n$. The original proof therefore invokes the induction hypothesis with input degree $B_2$, and it obtains at most $B_3$ pieces of degree at most $B_3$. To view each resulting piece as closed in $X$, the proof uses its own defining equations and its containment in the original piece. Its nonemptiness and the product criterion for irreducibility are unchanged.

If the piece has no dominance witness, retain it unchanged as a singleton family. Thus either branch gives at most $B_3+1$ pieces, all with defining degrees at most $B_1+B_3$. The union has at most $B_1(B_3+1)$ pieces. Adding the two bounds yields exactly the successor recurrence above. The pieces may overlap.

The next theorem (original `w841360`, reading name `recursive_cover_bound_le`) assumes
$c_1(s)\le \operatorname{ackIterate}(7,100^3,s)$ and
$c_2(s)\le \operatorname{ackIterate}(20,100,s)$.
It bounds $D(n,\delta)$ by
$\operatorname{ackIterate}(20,1000200(n+1),\delta)$.
The final theorem in the module uses $n=s+1$ and $\delta=s$: the initial invariant follows from $N\le s$ and nonnegativity of ideal height. Thus $s+1$ steps suffice for the initial set.

### How the lift and the closure work

Choose an $\Omega$-basis $b_1,\ldots,b_d$ of $K$. The rank hypothesis
gives $d\le\sigma$. Pad each block of $d$ coefficients with zeros. The
linear map $f\colon k^{N\sigma}\to k^N$ sends a coefficient block
$(y_{ij})$ to $x_i=\sum_{j=1}^d y_{ij}b_j$. Every tuple with coordinates in
$K$ is then the image of a tuple of basis coefficients in $\Omega$
(`P.M93769 61–71`), and the cover over $\Omega$ applies to $f^{-1}X$.

For $Z\subseteq k^{N\sigma}$ let $\operatorname{cl}_f Z$ be the Zariski
closure of $f(Z)$. A point belongs to it precisely when every polynomial
that vanishes on $f(Z)$ also vanishes at that point. If $Z$ is an irreducible piece of $f^{-1}X$, this
closure is an irreducible piece of $X$. More is needed for the cover:
a dominance witness on the closure must give one on $Z$, or the
transported cover could contain a piece the $\Omega$ cover excludes
(`P.M93769 29–60`).

The transport is polynomial pullback along $f$. A linear map induces
an algebra map $u$ with $\deg(uP)\le\deg P$ and $(uP)(x)=P(fx)$
(`P.M93769 19–27`). Pulling back the numerators and denominator of a
witness on $\operatorname{cl}_f Z$ preserves each degree bound. To see
why the field condition survives, let $\xi$ be generic for the closure
and $\eta$ generic for $Z$. Then

$$
P(\xi)=0 \quad\Longleftrightarrow\quad (uP)(\eta)=0.
$$

The two evaluations therefore have the same kernel. Lean uses this
to embed a **single residue field** into the two ambient fields.
The ratios of the numerators to the common denominator generate a
subfield there. Its images are the original ratio field and the one
defined by the pulled-back polynomials. Injectivity keeps that second
field larger than $k$, and the general-type transport hypothesis applies
to the isomorphism between the images. Thus a dominance witness on the
closure would give one on $Z$, which the original cover rules out.

Use the pulled-back equations to obtain the cover of $f^{-1}X$ over
$\Omega$, then take the closures of the images. A point of $X$ with coordinates in $K$ lifts through $f$ to
an $\Omega$ point of the inverse image, so it lies in the closure of
its piece. This gives the cover over $K$ (`P.M93769 111–120`). The
second clause of `ComponentAndLinearImageBounds` bounds the equations
of $\operatorname{cl}_f Z$ (`P.M16746 64–65`). At the final assembly
the piece count and this degree bound are named $a$ and $b$, with
$ab+a+b\le B$ (`P.M87477 7–20`). The product below has degree at most
$ab$, each piece degree at most $b$, and there are at most $a$ pieces.

### Bounding irreducible components via universal equations

The component bound used in the recursive cover is obtained in [P.M69354 13–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L13-L92). Work over an uncountable algebraically closed field $k$ of characteristic zero and assume $N\le\sigma$. Let $X\subseteq k^N$ be cut out by a family $T$ of polynomials of total degree at most $\sigma$. `exists_bounded_irreducible_cover` (original `w534536`) expresses $X$ as a finite union of nonempty irreducible closed subsets, with both the number of subsets and their defining degree bounded by $U(9,b(\sigma))$, where

$$
b(\sigma)=(\sigma+1)^\sigma(\sigma+1)^\sigma+\sigma^2+\sigma+1.
$$

The degree bound controls the degrees of the equations defining each subset.

**Passing to universal equations (lines 13–38 and 69–84).** The finite-family lemma [P.M61875 32–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61875.lean#L32-L46), original `w312980`, takes a basis of the $k$-linear span of $T$ consisting of members of $T$. Each monomial of a member of $T$ lies in the exponent box $W=\operatorname{Fin}(N)\to\operatorname{Fin}(\sigma+1)$ because every exponent is at most the total degree. The monomials indexed by this box span a space of dimension at most $(\sigma+1)^N$. Thus one can select $g_i\in T$ for $i\in\operatorname{Fin}(n)$ with $n\le(\sigma+1)^N$, such that vanishing of all the $g_i$ at any point implies vanishing of every member of $T$. This also applies to an empty defining family.

Write $g_i(x)=\sum_{w\in W}a_{i,w}\prod_j x_j^{w_j}$, as in `v010477`. The universal polynomial `universalPolynomial` (original `w317477`) over $\mathbb Z$ in the coefficient and point variables is

$$
P_i(A,x)=\sum_{w\in W} A_{i,w}\prod_j x_j^{w_j}.
$$

The source constructs it first as a sum of monomials, then proves the displayed formula (`w546453`). Each term has degree at most $1+N\sigma$, which also bounds the total degree. The absolute value of each integer coefficient is at most $|W|=(\sigma+1)^N$ (`w731898`, `w075628`). After embedding $\overline{\mathbb Q}$ in $k$ and extending the integer coefficients to $\overline{\mathbb Q}$, these estimates imply the bounded polynomial predicate `productCoeff` at budget $b(\sigma)$. The coefficient variables number $n(\sigma+1)^N$. Together with the $N$ point variables they fit within the same budget. In particular, the actual coefficients $a_{i,w}$ need not satisfy any arithmetic height bound.

**The fibre and its minimal primes (lines 85–92).** Let $S$ be the set in the combined parameter and point space defined by the universal equations. The bounded-relation invariance condition for $S$ follows from the bounded polynomial predicate for each $P_i$. Agreement on vanishing of bounded polynomials implies that membership in $S$ transfers. Specialize the coefficient block to the chosen $a=(a_{i,w})$. The evaluation identity $P_i(a,x)=g_i(x)$, together with the finite-family lemma, identifies the fibre with $X$ in both directions. The imported fibre-ideal bound `w955294` (reading `fiberIdealAndSubspaceBounds`) now gives, for $I=I_k(X)$,

$$
\#\operatorname{Min}(I)\le U(9,b(\sigma)),
\qquad
q=\langle P\in q:\deg P\le U(9,b(\sigma))\rangle
\quad(q\in\operatorname{Min}(I)).
$$

Only the minimal-prime count and the degree-generation conclusion of the fibre-ideal bound are used here. The final step is the separate lemma `comp` (P.M69354 40–54).

Indeed, for any natural bound $B$ satisfying these two ideal estimates, take the zero loci $V_k(q)$ of all minimal primes of $I$. Each lies in $X$ because $q$ contains the original defining equations. Conversely, for any $x\in X$, the vanishing ideal of the singleton $\{x\}$ is prime and contains $I$. A minimal prime of $I$ contained in that prime gives a member of the cover containing $x$. The polynomial ring is Noetherian, so $I$ has only finitely many minimal primes. Their set yields a cover of extended cardinality at most $B$. The Nullstellensatz identifies the vanishing ideal of each $V_k(q)$ with $q$. Properness of $q$ ensures nonemptiness and primality gives the product test for irreducibility. Finally, the generation hypothesis for $q$ identifies its zero locus with the zero locus of its elements of degree at most $B$. This proves the claimed cover with bounded defining degree using only the generation bounds on the minimal primes of $I$.

**Growth of the bound (lines 56–65).** The source compares $A(3,y)$ with $\operatorname{ackIterate}(7,21,y)$ in `v865427`, then iterates this estimate to obtain $U(i,g)\le\operatorname{ackIterate}(7,21i,g)$ in `w847157`. The indexed growth calculation in `w813017` bounds $U(9,b(\sigma))$ by $E(100^2,\sigma)$, where $E$ denotes the level-seven iterated Ackermann bound used in that section. The later assembly uses the larger common bound for both components and image closures. See the [reading universal equations and component lemma](../Edition/P/UniformPoints/E/EffectiveIrreducibleComponentCovers.lean#L18-L59) and the [reading growth and fibre argument](../Edition/P/UniformPoints/E/EffectiveIrreducibleComponentCovers.lean#L61-L97).

### Why the closure of an image has bounded defining degree

The separate component-and-image input in P.M16746 64–65 is proved in [P.M96057 55–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96057.lean#L55-L61) (original `w924562`, reading `decomposition_projection_bounds`). The coordinate-projection step in [lines 17–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M96057.lean#L17-L54) (original `w314679`) takes place over an uncountable algebraically closed field of characteristic zero. Suppose $N,M\le\sigma$, $0<\sigma$, and $X\subseteq k^N$ is cut out in degree at most $\sigma$. For any coordinate map $\pi:\operatorname{Fin}(M)\to\operatorname{Fin}(N)$, it bounds the equations of the Zariski closure of the image under $x\mapsto x\circ\pi$. There is no injectivity hypothesis on $\pi$.

As in the component bound [P.M69354 67–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69354.lean#L67-L94), choose a finite defining subfamily of size $n\le(\sigma+1)^N$. The universal polynomials have variables indexed by a coefficient set of size $n(\sigma+1)^N$ and by the $N$ source coordinates. Put

$$
b(\sigma)=(\sigma+1)^{2\sigma}+\sigma^2+\sigma+1.
$$

This is the budget of P.M69354 56 (original `v115716`). The coefficient variables together with the $M$ target variables, $N$ source variables and one extra slot fit within $b(\sigma)$ (P.M96057 37–40). The universal equations satisfy the bounded-degree-and-coefficient predicate at that budget.

The source now uses the set of parameter/target tuples $(a,y)$ for which there exists a source tuple $z$ satisfying the universal equations at coefficients $a$ and the equations $z_{\pi(j)}=y_j$ for all $j$. It must show that this existential condition transfers between tuples with equivalent bounded polynomial relations. The equivalence-extension input (line 43) supplies the new witness $z'$ and the equivalence on the enlarged tuples. The universal equations transfer by reindexing the bounded polynomials. The coordinate equations transfer using $X_i-X_j$, whose bounded-coefficient property was proved at lines 8–16. In particular this argument works even when two target coordinates refer to the same source coordinate.

At the actual coefficients of the chosen defining equations, the fibre of this existential set is exactly the image of $X$ (lines 48–51). The fibre-ideal input gives bounded generators of its vanishing ideal. Taking zero loci, as in lines 52–54, shows that its **closure** is cut out in degree at most $U(9,U(9,b(\sigma)))$. The defining equations may be taken to be the polynomials in that vanishing ideal with total degree at most this bound.

Finally, the assembly at lines 55–61 uses the common parameter $2s+1$ and chooses

$$
D(s)=U(9,U(9,b(2s+1))).
$$

The indexed growth estimate in line 56, using the bounds of P.M69354 59–66, gives $D(s)\le\operatorname{ackIterate}(7,100^3,s)$. The common-field-extension input supplies an uncountable algebraically closed extension of $k$. This extension also has characteristic zero. The first branch invokes the irreducible-cover descent lemma with the component bound, enlarging its smaller budget to $D(s)$. The second invokes the linear-image descent lemma `proj` with the coordinate-projection bound above. Thus both outputs of `ComponentAndLinearImageBounds` have the same bound, including the closure of an arbitrary linear image over the original field $k$. The final result holds over any algebraically closed field $k$ of characteristic zero, even when $k$ is countable.

See the [reading projection proof](../Edition/P/UniformPoints/D/DecompositionAndProjectionBounds.lean#L14-L60) and its [assembly](../Edition/P/UniformPoints/D/DecompositionAndProjectionBounds.lean#L61-L67).

### Descending the component and image bounds to the original field

The last two calls in P.M96057 55–61 use [P.M93769 123–193](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L123-L193). Here $K/k$ is a field extension, with $k$ algebraically closed for the component and projection arguments. The point embedding is coordinatewise application of $k\to K$. We distinguish the inverse image of a set of $K$-points from the zero locus over $k$ of its vanishing ideal of polynomials with coefficients in $k$.

**Changing the coefficient field (lines 123–145).** For a polynomial $P$ over $K$, each $k$-linear functional $\ell:K\to k$ gives the polynomial

$$
P_\ell=\sum_{\alpha\in\operatorname{supp}P}\ell(P_\alpha)X^\alpha.
$$

Its total degree is at most that of $P$. At a tuple $x$ over $k$, evaluation of $P_\ell$ is $\ell(P(x))$, where $P(x)$ uses the embedded coordinates. The full linear dual separates points of $K$ as a vector space over $k$. Hence $P(x)=0$ if and only if every $P_\ell(x)=0$ (original `w807418`). Taking the union of these families for a defining family over $K$ gives equations of the same degree bound for the inverse image over $k$ (original `w657581`). There is no finite-degree hypothesis on $K/k$.

Now assume $k$ is algebraically closed. For $X$ cut out in degree $c$ over $k$, extend the coefficients of a chosen defining family $T$ to $K$, and call the resulting zero locus $Y$. It is cut out in degree $c$, and its inverse image over $k$ is exactly $X$. Moreover, every polynomial over $k$ vanishing on $X$ vanishes on $Y$ after coefficient extension (original `w548574`). Indeed the Nullstellensatz over $k$ places it in the radical of the ideal generated by $T$. The evaluation kernel at every $y\in Y$ is prime and contains that ideal, so it contains the radical. This last conclusion is stronger than the assertion about the inverse image and is used below.

**Descending the irreducible cover (lines 146–174).** The hypothesis of `irreducible_cover_of_extension` (original `w037300`) says that each set over $K$ cut out in degree $c$ is a union of at most $d$ irreducible closed subsets cut out in degree $d$. Apply it to $Y$ to obtain the finite family $\mathcal Z$. For $Z\in\mathcal Z$, let $I_k(Z)$ be the ideal of polynomials over $k$ vanishing at every point of $Z$, and put $V(Z)=V_k(I_k(Z))$. Nonemptiness and irreducibility of $Z$ over $K$ imply that $I_k(Z)$ is prime, by extending coefficients in the product test. The Nullstellensatz over $k$ gives $I_k(V(Z))=I_k(Z)$. The inverse image of $Z$ over $k$ is contained in $V(Z)$, and $V(Z)\subseteq X$ by the vanishing implication for $Y$ proved above.

One must not assume that every $V(Z)$ is already the inverse image of $Z$; that would leave its defining degree uncontrolled. The proof first shows that for each $Z$ there exists $Z'\in\mathcal Z$ with $V(Z)$ contained in the inverse image of $Z'$ (lines 158–166). Otherwise for each $Z'$ use its descended defining equations to choose a polynomial $A_{Z'}\notin I_k(Z)$ vanishing on the inverse image of $Z'$. The product of the $A_{Z'}$ vanishes on $V(Z)$ because these inverse images cover $X$. It belongs to $I_k(Z)$, contradicting primality.

For any $x\in X$, first choose a piece $Z_0$ whose inverse image contains $x$. In the finite family of the sets $V(Z)$, choose a maximal member containing $V(Z_0)$. Call it $V(Z)$. By the preceding argument it lies in the inverse image of some $Z'$, which in turn lies in $V(Z')$. Maximality yields

$$
V(Z)=V(Z')=\{u\in k^N:\text{the embedded }u\text{ belongs to }Z'\}.
$$

The source retains only those $V(Z')$ equal to the inverse images of their own pieces. They cover $X$ by the maximality argument, number at most $d$, and are nonempty irreducible closed subsets of $X$ because their defining ideals are prime. The displayed equality lets us apply `cut_out_preimage_algebraMap` to bound their defining degree by $d$. This explains why the degree bound descends without assuming that all individual pieces of the extended cover descend unchanged.

**Descending a linear image closure (lines 175–193).** For a linear map $f:k^N\to k^M$ form its graph over $X$, in $k^{N+M}$. The graph is defined by the pullbacks of the equations of $X$ along the first projection and the linear equations equating the second projection to $f$ of the first. It is cut out in degree at most $c+1$, the budget used by the source. Extend the graph equations to $K$ as above (lines 179–183), obtaining $Y$. The hypothesis of `proj` bounds the defining degree of the closure of the second-coordinate projection of $Y$ by $d$.

Its inverse image over $k$ is exactly the closure of $f(X)$ over $k$. In one direction, a polynomial over $k$ vanishing on $f(X)$ pulls back along the second projection to a polynomial vanishing on the graph. It therefore vanishes on $Y$ and then on its projected closure. In the reverse direction, let $P$ be any polynomial over $K$ vanishing on the projected image of $Y$. For every $x\in X$, the embedded graph point $(x,f(x))$ lies in $Y$, so every coefficient-functional polynomial $P_\ell$ vanishes at $f(x)$. They consequently vanish on the closure of $f(X)$ over $k$. The linear-dual criterion proves that $P$ vanishes at the embedded point of this closure. This proves the reverse inclusion. Finally `cut_out_preimage_algebraMap` transfers the degree bound $d$ to the inverse image, hence to the desired closure. No assertion that a linear image itself is closed is required.

See the [reading coefficient and component descent](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L129-L180) and [linear image descent](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L181-L199). These are the two descent arguments used by the component-and-image assembly, with the common degree and component budget $D(s)$ above.

### The final common Ackermann bound

The assembly [P.M87477 7–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87477.lean#L7-L20) (original `v685860`, reading `field_setup_consequence`) uses the component and linear-image bounds (P.M16746 64–65), the recursive cover over the field generated by independent parameters (line 66), and stability of general type under base change. The conclusion is the implication on line 67. After applying the two general-type inputs to the recursive cover, let $C$ bound the cover and $D$ the component and linear-image step. Their defining predicates give

$$
C(s)\le\operatorname{ackIterate}(21,100,s),\qquad
D(s)\le\operatorname{ackIterate}(7,100^3,s).
$$

The ambient dimension and degree parameter in the public statement are $N\le\sigma$ and $\sigma$. The source chooses the budget $s=\sigma^2+\sigma$. This bounds the dimension $N\sigma$ of the lifted space, the original dimension $N$, and the degree $\sigma$ of the pulled-back defining equations. The two bounds in lines 12–14 correspond to

$$
a=C(s),\qquad b=D(a+s).
$$

The recursive input at $s$ gives at most $a$ pieces in the lifted space, each defined in degree at most $a$. The linear-image input needs the larger parameter $a+s$ to bound both the defining degrees of the pieces and the source and target dimensions. The linear descent lemma `push` (P.M93769 111–120) then supplies an `ApproximableFamily a b` of $X(K)$ inside $X$ without increasing the number of pieces. The general-type base-change input is used in transporting the absence of dominance through the closures.

The proof avoids assuming monotonicity of $C$ or $D$ by using the indexed bounds `Control` (original `w488775`) with base input $\sigma$. Line 12 starts with $s$ in `Control 21 2 σ`. Lines 13–14 compose the stated bounds for $C$ and $D$ with the bound for $s$ and for $a+s$, raising the iteration budget as required. Line 15 uses the multiplication and addition rules, enlarging the operand budgets to the explicit common index $1000200$ before the final addition. It finishes with [P.M93769 9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L9-L15) (`v761359`, reading `ackIterate_le_ack`):

$$
\operatorname{ackIterate}(m,j,x)\le\operatorname{ack}(m+2,x+1)
\qquad(6\le m,\ j\le10^7).
$$

Here $m=21$, and the final iteration budget is within $10^7$. Consequently $ab+a+b\le B=\operatorname{ack}(23,\sigma+1)$.

The final three branches (lines 17–20) use this common bound in different ways.

- The separating-polynomial lemma with a dominance witness gives degree at most $ab\le B$ and retains both its nonvanishing and vanishing conclusions.
- The Lang cover already has at most $a\le B$ pieces of degree at most $b\le B$. Enlarge the degree bound by monotonicity of the cut-out predicate, without altering any piece or its nondominance property.
- The point-count lemma uses the general-type hypothesis on all tuples satisfying the equations of $X$, and gives cardinality at most $a\le B$.

The three branches share the cover construction. The proof of P.M93940 supplies the two general-type inputs from earlier results. See the corresponding [reading assembly](../Edition/P/UniformPoints/A/ActiveRoleAssembly.lean#L12-L25).

## The short deductions worth reading first

For **Uniform**, choose a generic tuple for $X$. Every covering piece has a defining equation nonzero at that tuple, since otherwise it would equal $X$ and inherit the forbidden dominance witness. Multiply these equations. The product still evaluates nontrivially at the generic tuple, vanishes on the cover and has degree at most $ab$. See `P.M93769 72–84`.

For **Count**, choose a generic tuple for each piece $Z$. If its coordinate field were larger than $k$, the coordinate polynomials and denominator $1$ would witness `Dominates N Z` by the count hypothesis. Thus each generic coordinate equals some scalar $c_i\in k$. Each equation $X_i-c_i=0$ holds on all of $Z$. This forces any two of its points to coincide, giving the bound $a$ in `P.M93769 85–110`.

Use parts 5 and 6 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to follow the two deductions and the recursion.

```sh
python3 scripts/inventory.py --read . project-04 P.M93769 | cat -n | sed -n '72,120p'
python3 scripts/inventory.py --read . project-04 P.M24442 | cat -n | sed -n '43,101p'
```

## Which generic point does each argument use?

<!-- passage-translation:start -->
The common input is a [cover](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L23)
of $P$ by **at most** $c$ pieces $Z\subseteq X$, each cut out in degree at
most $d$. No piece satisfies [the dominance condition](../Edition/P/AdditionalResults/U/UniformGeneralTypePointBounds.lean#L18-L21)
at any parameter. The two arguments use this last fact differently.
All line numbers below refer to project 04, `P.M93769`.

### One polynomial for the whole cover

[The polynomial argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L78-L90)
(`v879284`, lines 72–84) starts from a witness that $X$ satisfies the
dominance condition. This gives a tuple $\xi$ at which a polynomial
vanishes exactly when it vanishes throughout $X$.

For each $Z$, choose a defining equation $A_Z$ with
$A_Z(\xi)\ne0$. Why must one exist? If every defining equation vanished
at $\xi$, all would vanish on $X$. They cut out $Z$, so $X\subseteq Z$.
Together with $Z\subseteq X$ this would give $Z=X$, contradicting the
absence of dominance for $Z$ (lines 77–79).

Put $A=\prod_Z A_Z$. Its total degree is at most $cd$. At every point of
$P$ at least one factor vanishes. At **the same tuple $\xi$ for all
factors**, the product is nonzero. If $A$ vanished throughout $X$, it
would vanish at $\xi$ too. Thus some point of $X$ escapes the hypersurface
(lines 80–84).

### Why each piece contributes at most one point

[The counting argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L91-L116)
(`v655071`, lines 85–110) assumes that $k(\xi)$ is of general type for
every tuple over an extension field satisfying all the equations of $X$.
Here the implication goes **one way**. The tuple may satisfy extra equations.

Now choose a generic tuple $\xi$ for **one piece $Z$**. Its equations
include those of $X$ since $Z\subseteq X$ (lines 89–92). The hypothesis
therefore gives the general-type condition on $k(\xi)$. If this field
were strictly larger than $k$, we could use the $N$ coordinate polynomials
and denominator $1$ as witnesses for dominance of $Z$ at parameter $N$.
Their values generate $k(\xi)$, and the degree checks are immediate
(lines 93–101). This is forbidden, so $k(\xi)=k$.

For each $i$, write $\xi_i=c_i$ with $c_i\in k$. The equation
$X_i-c_i=0$ holds at the generic tuple of $Z$ and therefore at every
point of $Z$. Any two points agree in every coordinate (lines 102–110).
With at most $c$ pieces, the cover gives $|P|\le c$.
<!-- passage-translation:end -->

## How the bounded generic tuple is chosen

The generic-point input in the fibre construction is `heightNoetherNormalization` ([P.M16746 31–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16746.lean#L31-L32), original `w273120`). Its proof is [P.M70673 45–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70673.lean#L45-L97), original `w853816`, reading `generic_point_principle_of_framework`. Let $K$ be an uncountable algebraically closed extension of $\overline{\mathbb Q}$, let $\iota$ be a finite index set with $d=|\iota|$, and let $t\in K^\iota$. The statement takes a monotone function $G:\mathbb N\to\mathbb N$ with $m\le G(m)$ for every $m$. Put $R=\overline{\mathbb Q}[X_i:i\in\iota]$ and write $I(z)$ for the kernel of evaluation of $R$ at a tuple $z$.

The target is a tuple $\xi\in K^\iota$ with $I(\xi)\subseteq I(t)$, such that every polynomial satisfying `productCoeff (G n)` and vanishing at $t$ belongs to $I(\xi)$. The additional requirement `BoundedDefectTuple n ξ` means $d\le n$ and that $I(\xi)$ is generated by its members satisfying `productCoeff n`. These are bounds on both total degree and the permitted algebraic coefficients. The proof does not claim that the full kernels $I(\xi)$ and $I(t)$ are equal. The stated upper bound for $n$ is the $(d+1)$-st iterate in the recurrence

$$
b_0=d,\qquad b_{j+1}=U(30,G(b_j)).
$$

In [P.M70673 37–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70673.lean#L37-L43), original `w736350`, the evaluation kernel $I(t)$ is prime. Given an ideal $J\subseteq I(t)$ generated by polynomials of size $G(m)$ with $d\le m$, choose a minimal prime $\mathfrak q$ over $J$ lying inside $I(t)$. The supplied tuple-and-ideal closure bound, used with an empty auxiliary index set, gives bounded generators for $\mathfrak q$ at size $U(30,G(m))$. This is the step that accounts for the factor $U(30,-)$ in the recurrence.

The induction at stage $j$ has two alternatives (lines 53–54). Either the desired tuple already exists with $n\le b_j$, or there is a prime ideal $\mathfrak p\subseteq I(t)$ generated by its size-$b_{j+1}$ members and of height at least $j$. For $j=0$, take the ideal generated by all size-$G(d)$ polynomials vanishing at $t$ and apply the preceding minimal-prime step. Height at least zero is automatic. A previously successful tuple stays successful because $b_j\le b_{j+1}$.

In the prime-ideal branch, test whether all size-$G(b_{j+1})$ relations of $t$ lie in $\mathfrak p$ (lines 68–72). If so, realize $\mathfrak p$ as an evaluation kernel $I(\xi)$ in $K$ and take $n=b_{j+1}$. This realization is [P.M66159 7–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M66159.lean#L7-L29), original `v602423` and `gen`. The coefficient field is countable, so the fraction field of the polynomial ring modulo $\mathfrak p$ is countable. The uncountable algebraically closed field $K$ has an infinite transcendence basis over the coefficient field. A transcendence basis of that countable fraction field embeds into it. The resulting injection on the algebra generated by the basis extends to the whole fraction field by algebraic closedness. The images of the residue classes of the variables then give the tuple with precisely kernel $\mathfrak p$.

Otherwise, choose a size-$G(b_{j+1})$ polynomial vanishing at $t$ but not in $\mathfrak p$ (lines 73–76). Add all such bounded vanishing relations to $\mathfrak p$ by taking the sum with the ideal generated by the size-$G(b_{j+1})$ relations of $t$. The old generators have size $b_{j+1}\le G(b_{j+1})$, so the sum is generated at the new input size. It is still contained in $I(t)$. Apply the minimal-prime step again, now with $m=b_{j+1}$, obtaining $\mathfrak q\subseteq I(t)$ with bounded generators at size $b_{j+2}$. Since the missing relation lies in $\mathfrak q$ but not in $\mathfrak p$, the inclusion $\mathfrak p\subsetneq\mathfrak q$ is strict. The prime-height inequality gives $\operatorname{ht}(\mathfrak q)\ge\operatorname{ht}(\mathfrak p)+1\ge j+1$ (lines 77–93).

At stage $d+1$ the prime-ideal alternative is impossible. Every prime of $R$ has height at most $d$, by the Krull dimension of a polynomial ring over a field (lines 29–35 and 94–97). Thus the successful tuple exists with $n\le b_{d+1}$, exactly the stated iterated bound. Compare [the reading proof](../Edition/P/UniformPoints/B/BoundedGenerationOfVanishingIdeals.lean#L23-L103) and [the prime-realization lemma](../Edition/P/UniformPoints/G/GenericPointsInLargeFields.lean#L13-L35).
