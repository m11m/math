# 001 · Decision tree composition under promises

A. Montanaro, [*A composition theorem for decision tree complexity*](https://cjtcs.cs.uchicago.edu/articles/2014/6/cj14-06.pdf#page=4),
*Chicago Journal of Theoretical Computer Science* 2014, Article 6.
Definitions on pp. 3–4. **Theorem 2, pp. 4–5.**

**Claim (nonconstant case).** For Boolean-valued inner relations $F_i$
and an outer relation $G$, the deterministic query complexity of the
composition equals the weighted complexity of $G$ with weights $D(F_i)$.

**Counterexample.** For every $n \ge 2$, the weighted complexity is $1$
and the composed complexity is $n$ in the following family.

## Construction

Each block consists of one symbol. Set $F(0)=\lbrace 0\rbrace$, $F(1)=\lbrace 1\rbrace$
and $F(\bot)=\lbrace 0,1\rbrace$. Define $G$ only on constant bit strings by
$G(b^n)=b$. Under the paper's existential definition of composition,

$$
H(x)=(G\circ F^n)(x)=\bigcap_{i=1}^{n} F(x_i).
$$

**Proof.** Each $F$ is nonconstant and costs one query. One query also
determines $G$ on its domain. On the all-$\bot$ input, a tree returning
$b$ before reading every position also returns $b$ if an unread symbol
is changed to $1-b$. That input forces $1-b$. Conversely, reading to the
first nonblank symbol, with default output $0$, suffices. Thus $D(H)=n$.
[Two blocks](Gap.lean) · [General case](Example.lean)

**Failure of the upper bound (p. 5).** On $(\bot,1)$, the vector $(1,1)$
witnesses membership in the composed domain. A legal local choice of $0$
at the first position yields $(0,1)$, outside the domain of $G$.

## Related results

- **[Saturation](Promises.lean).** Arbitrary local choices preserve a fixed
  outer promise exactly when each product $\prod_i F_i(x_i)$ is contained
  in the promise or disjoint from it. This restores the upper bound.
- **[Two-copy criterion](Agreement.lean).** Let $F$ have nonempty values
  on a nonempty input set, at least two output symbols and positive integer
  query costs. A positive integer weight $p$ is exact for every promised
  outer relation on two copies iff $F$ is single-valued, selection costs
  at most $p$ and exclusion costs at least $p$. Exactness then holds at
  every width. Exclusion returns a symbol distinct from some legal output.
- **[Shared Boolean output](Halves.lean).** Under `Split`, the promised
  adaptive cost is $n+\lfloor n/2\rfloor$. With a common second query,
  the [fixed-list cost](Batch.lean) is $2n-1$ for $n\ge1$.
  [Deciding infeasibility as well](Verdict.lean) costs $2n$ for $n\ge2$.

## Verification

Run `sh check.sh` here with Lean 4.36.0 and its standard library.
[Verify.lean](Verify.lean) lists the axiom dependencies of the main results.
