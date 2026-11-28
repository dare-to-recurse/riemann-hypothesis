# What the lattice comparison needs over a new base

Write $d_{\rm tgt}$ for the target dimension, $M$ for the nonnegative
main amount, and $R=m\,\mathrm{totalRemainder}$. Set
$S=fa(\log b)^4$, $U=fa(\log b)^3$, and $\lambda=\log(1+2b^2)$.
The inherited comparison uses the following estimates on the same
family of target forms.

| Declaration | Input or output used in the comparison |
| --- | --- |
| `New.Data.enough_forms` | Gives $d_{\rm tgt}>0$ and a finite set of translates $t$ with $\#t\dim(\mathrm{source})\le5d_{\rm tgt}\lambda$. Their image ranges span dimension at least $(1-4/b^2)d_{\rm tgt}$. |
| `New.Data.span_short_integralRamified_eq_top` | Gives spanning integral source vectors whose translated lifts have squared norm at most $\exp(M-R+S)$ at each complex embedding. Independent images have rank $n$ with $(1-4/b^2)d_{\rm tgt}\le n\le d_{\rm tgt}$. Hadamard gives the upper log-covolume $n(M-R+S)$. |
| `New.Data.indexLe_normalizedPoincare` | The same integral images have log-index at most $\#t\dim(\mathrm{source})\cdot2U\le10d_{\rm tgt}\lambda U$. |
| `New.Data.integral_forms_long` | For the independent near-full-rank family and its upper bounds $c,\delta$, gives $d_{\rm tgt}(M-3S)\le c+2\delta$. |

The scalar comparison uses $nM\le d_{\rm tgt}M$ and leaves
$nR\le nS+d_{\rm tgt}(3S+20\lambda U)$.
The Lean lemma `mul_remainder_le_of_covolume_index_comparison` proves
this step with arbitrary upper, lower, and index losses. The current
proof calls it and then uses $n\le d_{\rm tgt}\le2n$ to obtain
$R\le8S+40\lambda U$. Positivity of the target dimension gives $n>0$.
The index term has the largest coefficient before absorption as
$b\to\infty$. The inherited bound $fa(\log b)^5$ absorbs all the losses.
[Scalar comparison](../src/Lib/General/LinearAlgebra/CovolumeComparison.lean)
[Inherited main inequality](../src/New/Reduction/MainInequality.lean)

`New.Data.totalRemainder_eq` calibrates $R$ to the rational
prime remainder. Dividing by $ma\,\#\Phi_b$ and using
$f=\varphi(q_0)\#\Phi_a$ and $\#\Phi_a\le\#\Phi_b\log b$ gives the
dominant normalized term $\varphi(q_0)(\log b)^6/m$. At the auxiliary
cutoff $x_1$ the remaining terms are bounded by
$(1+\log b)x^{-2}$. For $m\ge\sqrt{x}$ and $\log b\le2x^\epsilon$
the resulting exponent is $-1/2+6\epsilon$.
[Prime remainder calibration](../src/New/Reduction/PrimeSums.lean)
[Normalization and cutoff estimate](../src/New/Reduction/OneSidedBound.lean)

## Where the current data fix the fields

`New.Parameters` chooses $q_0$ and a prime $d$ with $18480\mid q_0$,
$q_0\mid2(d+1)$ and $q_0\nmid d+1$. The last two conditions express
$d\equiv q_0/2-1\bmod q_0$ and imply $d\equiv7\bmod8$.
`P.K` is the fixed imaginary quadratic field $\mathbf Q(\sqrt{-d})$.
At exponent $s$, `P.E s` is the cyclotomic extension of `P.K` of order
$q_1=q_0\,3^{\lfloor\log_3 s\rfloor+5}2^s$. The Gauss-sum embedding
into $\mathbf Q(\zeta_{q_1d})$ and $\gcd(q_1,d)=1$ give the abelian
Galois and degree calculations. The group of infinite places of
`P.E s` uses one place of `P.K` and identifies its lifts with
$(\mathbf Z/q_1)^\times$. The classes modulo $q_0$ select $\Phi_a$
at $1$ and the sparse set $\Phi_b$ at $-1$.
[Fixed fields and places](../src/New/Reduction/Data/FieldsAndPlaces.lean)

`New.eventually_exists_data` constructs an inhabited data type for
every sufficiently large integer $x$ and every fixed
$0<\epsilon<1/100$. It uses powers of two and three for $m$ and $r$,
with $m\ge\sqrt x$, $r\ge x^5$, $2^s=m^{22}$ and source rank $r+1-m$.
It chooses two distinct primes $p_0,p_1$ in $[b^{10},b^{11}]$ and
a prime $N$ in the stated logarithmic window. All three are
$1\bmod q_2^2$, where $q_2=(q_0d)^{s+6}$. The construction needs
$\alpha\bar\alpha=p_0p_1$ in `P.K` and $\gamma\bar\gamma=N$ in
`P.E s`. It uses the class group for the former and the
sum-of-two-squares construction for the latter.
[Admissible data](../src/New/Reduction/Data/Existence.lean)

## First obstruction for a nonnormal cubic base

Take the cubic root field of $X^3-2$ as a candidate base $B$.
Any direct reuse of the same auxiliary field as an extension of $B$
would require a $\mathbf Q$-algebra embedding $B\to P.E\,s$.
Lean proves that this embedding type is empty for every nonnormal
cubic point-stabilizer field and every $P,s$. An intermediate field
of an abelian Galois extension is Galois over $\mathbf Q$. The
point-stabilizer fields are nonnormal. The same file checks an
inhabited rational-base specialization of the inherited data at
$\epsilon=1/200$. It also proves linear disjointness of a nonnormal
prime-degree field and a finite abelian field in a common overfield.
Taking a compositum with the old auxiliary field therefore preserves
its relative degree over the cubic base.
[Lean obstruction and specialization](ERHLatticeDataChecks.lean)
[Identification of the cubic root field](ERHSymmetricThreeChecks.lean)

A replacement auxiliary extension over $B$ needs a new indexing of
its archimedean places, including the distinct real and complex
places of $B$. Mathlib's `NumberField.InfinitePlace.orbitRelEquiv`
identifies the Galois orbits of infinite places of a Galois extension
over $B$ with the infinite places of $B$. This gives orbitwise data
in place of the inherited single orbit. If one directly substitutes
the real root-field model for `P.K`, the induced complex conjugation
is the identity. The equation $\alpha\bar\alpha=p_0p_1$ then becomes
$\alpha^2=p_0p_1$. The product of distinct primes has odd valuation
at $p_0$, so its square root generates a quadratic subfield, excluded
by $[B:\mathbf Q]=3$.

A replacement must construct positive target rank, enough
translated integral forms, and upper and lower estimates for the
same independent family at each large $x$. In particular the
integrality conditions used by the abstract determinant comparison
must be proved at the chosen local embeddings. The finite-place
choice must supply the norm equations, or a replacement with the
same log-index control. Finally its analogue of
`New.Data.totalRemainder_eq` must identify the bounded expression
with the actual Hecke Riesz remainder from issue #20 for the same
auxiliary twist. In the unnormalized Riesz convention that bound is
$R_\xi(y)\le C_{B,\xi,\beta} y^\beta$ eventually for every required
$\beta>1/2$. The scalar comparison is available once those inputs
are constructed.
[Abstract determinant step](../src/New/Reduction/Lattices/TwistedLattice.lean)
[Hecke remainder requirement](erh-hecke-twist-audit.md#the-cubic-inducing-characters)
