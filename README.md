# A proof-theoretic lower bound for q(5)

[Q5Bounds.lean](Q5Bounds.lean) derives `Q5Bounds.q5_theory_bound` from
the [stronger chain](Q5Bounds/Q5/ThresholdBound.lean).

Let $T$ be ZFC with a proper class of 2-superhuge cardinals. Consider all
sentences $\exists n\,\delta(n)$ with a bounded arithmetic matrix and a
$T$-proof of at most $f_{\varepsilon_0}(2^{2046})$ symbols. Suppose that the
first-row period of some finite Laver table is at least 32.

**Every such sentence has a standard witness.** Writing $W_T(L)$ for the
maximum of their least witnesses at proof length at most $L$, we prove

$$
W_T(f_{\varepsilon_0}(2^{2046}))+2 < d_{64} < q_{13}(17) < q_{11}(5) < q(5).
$$

In the table of index $d$ there are $2^d$ elements. Write $q_a(b)$ for
the least $d$ where row $a$ has period at least $2^b$, so $q(5)=q_1(5)$.
At the stated first crossings the periods of rows 13 and 11 are exactly
$2^{17}$ and 32, respectively. The index $d_{64}$ is the least $d$ where
$(((13 * 14) * 12) * 7) * 64$ is nonzero, with every multiplication
performed in that same table. The proof assumes neither
unbounded periods nor consistency of $T$. It leaves the existence of
$q(5)$ open.

**Credit.** [hzy (hzyhhzy)](https://github.com/hzyhhzy) strengthened
the large cardinal axiom, raised the symbol allowance and established
the intermediate bounds. This repository adapts the graph, forcing, reflection
and finite-table arguments from [hzy’s two-superhuge proof](https://github.com/hzyhhzy/laver-table-results/tree/8cc6ae5089caf3f437bc9ed7d7291c00f077227b/two-superhuge)
to the single hypothesis that $q(5)$ exists. The original proof was developed with
the assistance of GPT-6.3 Astra.

## Proof outline

In a many-sorted classical natural deduction calculus, we construct a
single proof of uniform reflection. Given a code for a Hilbert proof in
$T$ of $\exists n\,\delta(n)$, the verifier either finds a defect or
produces a witness. The calculus is choiceless, so the argument uses
a version of Woodin forcing to handle Choice. The graph and forcing
arguments track two successive images of the critical point.

We specialise this deduction to a proof code within the symbol budget
and compile it into a computation. The finite Laver table measures its
progress and guarantees termination with a witness below the index of
that table. A single table of index $m<d_{64}-1$ works for all the proofs.

The inspiration for this came from combining hzyhhzy's observation
in [this repo](https://github.com/hzyhhzy/laver-table-results) that
gives a lower bound for $q(5)$ in terms of the Bashicu Matrix System
with an [earlier proof](https://github.com/apgoucher/z2_eq_bm4) that
the Bashicu Matrix System has the same order type as the proof-theoretic
ordinal of second-order arithmetic.

## Checking the proof

This is a standalone Lean project. Run these commands from this directory
with the toolchain in [lean-toolchain](lean-toolchain).

```sh
lake exe cache get \
  Batteries.Tactic.OpenPrivate Mathlib.Data.Fin.Basic Mathlib.Data.Fin.Tuple.Basic \
  Mathlib.Data.Nat.Find Mathlib.Data.Nat.Pairing Mathlib.Data.Quot \
  Mathlib.Logic.Equiv.Basic Mathlib.Logic.Godel.GodelBetaFunction Mathlib.Logic.Relation \
  Mathlib.Order.Bounds.Basic Mathlib.Order.Fin.Basic Mathlib.Order.MinMax \
  Mathlib.Order.Monotone.Basic Mathlib.Tactic.ByContra Mathlib.Tactic.Tauto
LEAN_NUM_THREADS=1 lake build
```

Mathlib is the only direct package dependency. The first command fetches
the cache for the imported modules and their dependencies. The second
builds the proof and prints the axioms of the main theorem.
A first build compiles several thousand local modules.
To use the theorem in another Lean file, write

```lean
import Q5Bounds

#check Q5Bounds.q5_theory_chain
#check Q5Bounds.q5_theory_bound
```

## What is counted

* [Index](Q5Bounds/Q5/Index.lean) defines the least positive row period and
  the first crossing.
* [The large cardinal axiom](Q5Bounds/Q5/Lower/Two/Theory.lean) requires
  arbitrarily large critical points $\kappa$. For each such fixed $\kappa$
  there are arbitrarily large second images $\tau$. The axiom uses a
  normal fine $\kappa$-complete ultrafilter on the sets $s\subseteq\tau$
  admitting an increasing bijection $f:\lambda\to s$ with
  $\lambda\in s$ and $f(\kappa)=\lambda$.
  [hzy’s separate equivalence proof](https://github.com/hzyhhzy/laver-table-results/blob/8cc6ae5089caf3f437bc9ed7d7291c00f077227b/two-superhuge/lean/SuperTwo.lean)
  identifies this with the formulation using unbounded first images.
* [Theory](Q5Bounds/Theory.lean) specifies bounded formulas. Arithmetic
  terms use zero, successor, addition and multiplication. The matrix has
  one numerical argument. [Request](Q5Bounds/Q5/Lower/Request.lean)
  translates the existential sentence into set theory and defines the
  proof length. Each node of the Hilbert tree pays for its context,
  conclusion, rule and annotations. Repeated subtrees count each time.
* [Cantor](Q5Bounds/Q5/Lower/Cantor.lean) specifies the hierarchy.
  $f_0(n)=n+1$, successor stages iterate the preceding function $n+1$
  times starting at $n$, and limits use $f_\lambda(n)=f_{\lambda[n]}(n)$.
  The fundamental sequences have $\omega[n]=n+1$ and
  $\varepsilon_0[n]=t_n$, with $t_0=1$ and $t_{n+1}=\omega^{t_n}$.

## Where the symbol bound enters

The reflection deduction takes a free number $z$. It assumes $I(z)$,
which says that the numeral for $z$ belongs to every class progressive
for raw membership. In the graph context, if the verifier has no
certificate of rejection for this input, the deduction supplies a guarded
number $n$ and an accepting calculation for $n$. The deduction has fixed
rank and height bounds of $2^{256}+101$, independently of $z$.

To **use** the deduction on a Hilbert proof $D$ of $\exists n\,\delta(n)$,
the client supplies $I(z)$ for the code of the pair $(\delta,D)$.
[ProofCode.input_le](Q5Bounds/Q5/Lower/ProofCode.lean) gives

$$
\operatorname{proofSize}(D)\le L \quad\Longrightarrow\quad z\le 2^{2^{2^L}}.
$$

The [client](Q5Bounds/Q5/Lower/GuardedInput.lean) uses grade $6z+18$,
including $6z+9$ for the [proof of heredity](Q5Bounds/Q5/Lower/GuardedNumeral.lean).
Write $d$ for [`Replay.localLimit L`](Q5Bounds/Q5/Lower/ReplayLink.lean).
The [linking argument](Q5Bounds/Q5/Lower/FiniteReflection.lean) shows
that $6z+18\le d$, so the combined grade $\max(d,6z+18)+3$ is just
$d+3$ for every proof of at most $L$ symbols. It also uses the
[rank estimate](Q5Bounds/Q5/Lower/ClockRank.lean)
for the translated matrix, whose rank plus one is at most $2L$.
Neither estimate needs an advance bound on the witness $n$. The
[finite table construction](Q5Bounds/Q5/Lower/Two/Small.lean) pays for both
grade and width at $L=\max(2^{257},f_{\varepsilon_0}(2^{2046}))$. The first
term covers the fixed deduction and its setup. The second covers the
requested Hilbert proof lengths. Restricting to the latter gives the
stated result.

## Reading the proof

1. [Lower](Q5Bounds/Q5/Lower.lean) assembles a single deduction of
   uniform reflection, `bounded_reflection`. It is constructed before
   choosing a table. The Hilbert proof and the proposed arithmetic
   conclusion are inputs to the verifier in that deduction.
2. [Verification](Q5Bounds/Q5/Lower/Verification.lean) rules out rejection
   for a genuine proof. [UniformReply](Q5Bounds/Q5/Lower/UniformReply.lean)
   shows that an accepting calculation establishes $\delta(n)$ at the
   very number returned by the [positive branch](Q5Bounds/Q5/Lower/Frontend/GenericZFDCPositive.lean).
   Most of the source in [the frontend](Q5Bounds/Q5/Lower/Frontend)
   constructs the deduction, including the forcing argument for Choice,
   the large cardinal axiom and the internal proof checker.
3. [Thirteen](Q5Bounds/Q5/Lower/Thirteen.lean) proves $13 * 4=65536$
   in the table of index 17 and uses projection to compare the first
   crossings. [Small](Q5Bounds/Q5/Lower/Two/Small.lean) constructs a
   line of $2^{2048}-1$ links and uses it to cover the
   [compiler budget](Q5Bounds/Q5/Lower/Epsilon.lean). It projects the
   [diagram](Q5Bounds/Q5/Lower/Two/Diagram.lean) to the smaller table,
   preserving both agreements needed by the graph argument.
4. [Clock](Q5Bounds/Q5/Lower/Clock.lean) extracts a standard witness
   below $m$. [LeastWitness](Q5Bounds/Q5/Lower/LeastWitness.lean)
   bounds the maximum by $m-1$, taking zero for the empty set.
   Since $0<m<d_{64}-1$, this gives the first strict inequality.

### Inside the reflection deduction

* [Substitution](Q5Bounds/Q5/Lower/SubstSyntax.lean) records each step
  of a syntax traversal as a natural number. The same rules handle
  instantiating a binder and the [unary Hilbert rules](Q5Bounds/Q5/Lower/SubstUnarySyntax.lean)
  by varying what happens to a free variable. The internal verifier
  still checks closure of finite tables. These records are local to
  the proof that a genuine input passes its tests.
* [Separation](Q5Bounds/Q5/Lower/Frontend/CodePathSeparate.lean) uses
  a depth parameter. This lets the [numerical comparison](Q5Bounds/Q5/Lower/Frontend/CodeSiteNumericProfile.lean)
  register five predicates directly, including the emission operator
  and the formula for its least closed set. Their local depth limit
  is 9,000. The [fixed decoder](Q5Bounds/Q5/Lower.lean) retains its
  limit of 210. Both fit the same reflection budget.
* [`with_facts`](Q5Bounds/Q5/Lower/Frontend/CodeSetFacts.lean) makes
  several deductions available as hypotheses in a single step. The
  proof pays the maximum of their heights plus the body's height.
  [Comparing histories](Q5Bounds/Q5/Lower/Frontend/CodeInitialHistoryGroundCompare.lean)
  illustrates the rule.

The first-order logic sources in [Foundation](Q5Bounds/Foundation) are
adapted from the YesMetaZFC fragment distributed with
[BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean).
See the [license](Q5Bounds/Foundation/LICENSE) and
[attribution notice](Q5Bounds/Foundation/NOTICE).
