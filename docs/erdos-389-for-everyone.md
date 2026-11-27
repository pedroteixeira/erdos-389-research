# Two blocks of numbers: Erdős problem #389, for everyone

*A short history of an open problem: what it asks, why it is hard, and what
people (and computers) have learned about it so far.*

**Pedro Teixeira** · November 26, 2026

## The question

Take a block of consecutive whole numbers starting at $n$, say $k$ of them:

$$n \cdot (n+1) \cdots (n+k-1).$$

Now take the **next** $k$ numbers, the block that starts right where the first
one ended:

$$(n+k) \cdot (n+k+1) \cdots (n+2k-1).$$

The second block has the same number of factors, and every one of them is bigger.
So you might expect the second product to be a multiple of the first one, often.
Paul Erdős and Ernst Straus asked:

> **For every starting point $n \ge 1$, is there always some length $k$ for which
> the first product divides the second?**

For $n = 3$ the answer is $k = 4$:

$$3 \cdot 4 \cdot 5 \cdot 6 = 360 \quad\text{divides}\quad 7 \cdot 8 \cdot 9 \cdot 10 = 5040 = 14 \times 360.$$

For $n = 2$ the first length that works is $k = 5$: $2 \cdot 3 \cdot 4 \cdot 5 \cdot 6 = 720$
divides $7 \cdot 8 \cdot 9 \cdot 10 \cdot 11 = 55440 = 77 \times 720$.

Nobody knows whether the answer is always yes. The problem is open.

## Who asked, and where it lives

Paul Erdős (1913–1996) was one of the most prolific mathematicians of the 20th
century, and a famous *asker* of questions: he scattered hundreds of problems
across papers, talks and letters, often with small cash prizes attached. Ernst
Straus (1922–1983), once Albert Einstein's assistant, was one of his frequent
collaborators; his name is also on the better-known Erdős–Straus conjecture about
writing $4/n$ as a sum of three unit fractions.

This question appears in a 1980 monograph by Erdős and Ronald Graham, *Old and
New Problems and Results in Combinatorial Number Theory* (page 75). Today it is
problem **#389** on [erdosproblems.com](https://www.erdosproblems.com/389), the
site where Thomas Bloom collects Erdős's problems, tracks which are solved, and
hosts a discussion thread for each. A companion
[database](https://github.com/teorth/erdosproblems) on GitHub, started by
Terence Tao, records each problem's status, whether it has been written in a
proof assistant, and links to the OEIS.

## Why it is harder than it looks

Divisibility is about primes. One product divides another exactly when **every
prime appears in the second at least as many times as in the first.** So the
question is really a bookkeeping question: for each prime $p$, count how many
times $p$ divides the first block, how many times it divides the second, and
compare.

Here is $n = 2$, length by length. Each failure has a culprit:

| $k$ | first block | second block | divides? | culprit |
|---|---|---|---|---|
| 1 | $2$ | $3$ | no | the 2 has no partner |
| 2 | $2\cdot3 = 6$ | $4\cdot5 = 20$ | no | the 3 has no partner |
| 3 | $2\cdot3\cdot4 = 24$ | $5\cdot6\cdot7 = 210$ | no | three 2s against one |
| 4 | $2\cdots5 = 120$ | $6\cdots9 = 3024$ | no | the 5 has no partner |
| 5 | $2\cdots6 = 720$ | $7\cdots11 = 55440$ | **yes** | — |

The usual troublemaker is a prime that lands in the first block but whose next
multiple falls **past** the end of the second block. Making the blocks longer
fixes old culprits and creates new ones, and the counts have to balance for every
prime at the same moment.

Counting is easier than multiplying. A product of consecutive numbers is a ratio
of factorials, and an old formula of Legendre (1808) gives the number of times a
prime $p$ divides $m!$: add up how many numbers up to $m$ are multiples of $p$,
how many are multiples of $p^2$, of $p^3$, and so on. That turns a question about
astronomically large products into a few divisions per prime.

## How big does $k$ get?

The smallest working $k$ is known exactly for every $n$ up to 29. Bhavik Mehta
computed it for $n \le 18$; the values are OEIS sequence
[A375071](https://oeis.org/A375071), added by Ralf Stephan in 2024 and extended
since. It grows fast and erratically:

| $n$ | smallest $k$ |
|---|---|
| 1 | 1 |
| 2 | 5 |
| 3 | 4 |
| 4 | 207 |
| 5 | 206 |
| 6 | 2,475 |
| 7 | 984 |
| 8 | 8,171 |
| 10 | 45,144 |
| 12 | 3,648,830 |
| 18 | 255,278,295 |
| 25 | 1,070,858,041,561 |
| 28 | 18,253,129,921,815 |

For $n = 4$ there is a striking near miss: at $k = 206$ only two primes fall
short. The prime 2 shows up $204$ times in the first block and $203$ times in the
second, and the prime 13 shows up $17$ times against $16$.

Two patterns stand out. First, the values come in **pairs**: $207$ and $206$,
$8171$ and $8170$, $45144$ and $45143$. In each pair the two solutions end at the
same number (for $n = 4$ and $n = 5$, both first blocks end at $210$), so one
lucky endpoint serves two starting points. It is not a law: $n = 6$ and $n = 7$
break the pattern, with $7$ needing far less than $6$. Second, there is no
visible formula. Each new $n$ has been settled by search, and the searches have
become serious computations.

## A cousin problem

Problem #389 has a sibling, [#396](https://www.erdosproblems.com/396), about the
central binomial coefficients $\binom{2n}{n}$ (1, 2, 6, 20, 70, 252, …), the
numbers in the middle of Pascal's triangle. Erdős and Graham noted that $n+1$
always divides $\binom{2n}{n}$, which is where the Catalan numbers come from, but
that $n$ itself rarely does. Problem #396 asks whether, for every $k$, some $n$
makes the product $n(n-1)\cdots(n-k)$ divide $\binom{2n}{n}$. Carl Pomerance proved
partial results in 2014.

People in the discussion threads noticed that a change of variables turns one
problem into nearly the other, so progress on #396 feeds #389. In particular, the
record values for #389 came from adapting fast searches written for #396.

## The community, and the computers

Computer searches go back at least to 2013, when Maciej Ulas showed that a
working $k$ exists for every $n$ up to 20. In 2024 Bhavik Mehta computed the
smallest $k$ up to $n = 18$. Most of the rest came from public discussion between
2025 and 2026:

- **Dec 2025.** Readers observed that the question can be restated with binomial
  coefficients, and proposed a pattern linking even and odd $n$ that was
  refuted within the hour.
- **Feb–Mar 2026.** Searches pushed the exact values to $n = 25$, where the answer
  turned out to be about a trillion. Sharvil Kesarwani connected #389 with #396
  (noted on the OEIS entry), and Terence Tao wrote the change of variables out
  explicitly on the forum. Ulas's 2013 paper had already noted connections with
  a similar Erdős–Graham problem, apparently #396.
- **Aug–Sep 2026.** Upper bounds appeared up to $n = 35$, with $k$ around $2 \times
  10^{16}$, and the values for $n = 28$ and $29$ were shown to be exact. Several
  of these computations were openly done with help from AI models.
- **Oct 2026.** A preprint by a group of mathematicians answers a neighbouring
  question of Erdős and Straus, about binomial coefficients; it says it does not
  settle this one.

None of this answers the question. Finding $k$ for one $n$ at a time, however
large, can never show that a $k$ exists for **every** $n$. That needs an idea, not
a computation, and so far nobody has one.

## Proofs a computer can check

Alongside the searches, a quieter effort is turning these statements into
**formal proofs**: mathematics written in a programming language, Lean, so that
a small trusted program checks every step. Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
project collects Lean statements of open problems, #389 among them, so that a
claimed solution can be checked by machine instead of by trust.

The open question itself is stated there with a `sorry`, Lean's placeholder for
"proof missing". Alongside it sits a solved special case: in May 2026 a
contributor proved in Lean that $207$ is the smallest $k$ for $n = 4$, by having
the checker verify each of the 206 shorter lengths.

The project behind this repository extends that to $n = 1$ through $12$, and
proves in Lean that a working $k$ exists for every $n$ up to 35 (without
claiming those $k$ are the smallest). For the
larger cases a proof that multiplies the blocks out takes too long, and the
proofs use Legendre's counting instead. They were written by an AI model and
checked by Lean. How that was done, and what it does and does not show, is in
the companion technical report.

## Further reading

- The problem page and discussion: [erdosproblems.com/389](https://www.erdosproblems.com/389)
  and its sibling [#396](https://www.erdosproblems.com/396).
- The sequence of smallest $k$: [OEIS A375071](https://oeis.org/A375071); for
  #396, [A375077](https://oeis.org/A375077).
- The Lean statement: [formal-conjectures, ErdosProblems/389.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/389.lean).
- P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial
  Number Theory*, 1980.
- M. Ulas, with an appendix by A. Schinzel, "A note on Erdős–Straus and
  Erdős–Graham divisibility problems", *International Journal of Number Theory*
  9 (2013) 583–599, [doi:10.1142/S1793042112501497](https://doi.org/10.1142/S1793042112501497).
- The exact values for $n = 28, 29$ and the bounds up to $n = 35$, collected
  (with corrections) in [Leandre Jack, erdos-computations](https://github.com/leandrejack-afk/erdos-computations).
- The neighbouring binomial question: M. Kripner, V. Rozhoň, M. Šindelář,
  R. Šámal and A. Zámečník, "Small witnesses for eventual Erdős–Straus binomial
  divisibility", October 2026
  ([PDF](https://hexagonmath.org/pdf/2610.00239v1)).

---

*Written by Pedro Teixeira with Claude (Anthropic). Facts and values are from the
sources above, as of November 2026; the small examples were recomputed for this
text.*
