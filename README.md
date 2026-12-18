# Exponential periods and preperiods in subtraction games

**Aniruth Ananthanarayanan** · [Research note](paper/subtraction-periods.pdf) · [Theorem statements](Challenge.lean) · [Proofs](Solution.lean) · [Apache-2.0](LICENSE)

A finite subtraction game on one heap can count in binary. A fixed set of 90 small moves and **one varying move** give an exponentially long win/loss period. Adding 98 makes the same count a preperiod. This answers the existence question in [Larsson and Saha, Conjecture 1, p. 26](https://library.slmath.org/books/Book71/files/GONC6-02.pdf#page=2). A further family realizes the exact exponential form in [Althöfer and Flammenkamp's 2002 Dagstuhl question, problem 1](https://erikdemaine.org/papers/DagstuhlGames2002Open/paper.pdf#page=2).

This is an AI-developed proof with a named human author and maintainer. [Production and review](#production-and-review) describes the work and the limits of the checks. The construction and its formal proofs are presented here. Priority and independent human review remain unconfirmed.

## Result

Take turns removing an allowed positive number of chips from one heap. A move cannot remove more chips than remain. A player with no move loses. Write $L(x)$ for “heap $x$ loses for the next player.” This includes $L(0)$ and fixes every initial outcome.

$$
L(x) \iff \forall s\in S,\quad s\le x\implies \neg L(x-s).
$$

A **repeat** $(b,d)$ has $d>0$ and $L(x+d)\iff L(x)$ for every $x\ge b$. The preperiod is the smallest possible $b$. The period is the smallest possible $d$. In the two families below, every repeat is obtained by taking any starting heap at least the listed preperiod and any positive multiple of the listed period.

For **every integer** $n\ge 2$, put $c=256n-122$ and $P=256n\,2^n$. The move $c$ is the largest in both games.

| Move set | Number of moves | Least preperiod | Least period |
|---|---:|---:|---:|
| $B\cup\{c\}$ | 91 | $0$ | $P$ |
| $B\cup\{98,c\}$ | 92 | $P+178$ | $256n$ |

<details>
<summary>The entire fixed set B</summary>

```text
  2   5   7   8  10  11  12  16  17  19  21  22  27  29  33
 35  38  40  41  42  47  49  52  54  57  58  59  60  61  64
 66  68  71  72  75  76  77  82  85  87  91  94  97  99 100
101 105 107 109 112 115 117 121 123 125 128 129 133 135 138
139 141 143 148 149 157 159 169 172 174 179 181 188 190 193
196 197 198 204 209 215 220 227 229 234 235 239 244 247 250
```

The same list appears in [Challenge.lean](Challenge.lean) and [Counter/Spec.lean](Counter/Spec.lean).

</details>

The first difference is at $P+74$, when move 98 changes a loss to a win. At $n=2$ the largest move is 390, the first period is 2,048 and the first disagreement occurs at 2,122. The second sequence has a tail of period 512 starting at 2,226. At $n=14$ the largest move is 3,462 and the first period is 58,720,256.

Since $P=(c+122)2^{(c+122)/256}$, the growth is exponential in the largest move. This rules out polynomial period bounds at a fixed number of moves, including the one attributed to Guy in [Larsson and Saha, p. 25](https://library.slmath.org/books/Book71/files/GONC6-02.pdf). The survey discusses five-move, max-symmetric examples on p. 32. Its Conjecture 1 quantifies over finite rulesets without that restriction. The five-move case and best exponential rate remain outside this result.

## What the proof checks

The [Palomar configuration](comparator.json) compares nine declarations in the namespace `Subtraction`. They are stated using only core Lean, ordinary lists, natural numbers and predicates. Lists describe sets by membership. The statements establish distinctness when counting the chosen moves.

| Declaration | Scope |
|---|---|
| `exact_timings` | Existence, legality, maximum and all repeats in both rows for every $n\ge 2$. |
| `exponential_growth` | A single fixed base and extra fixed move work for arbitrarily large $c$. Both the first period and second preperiod reach at least $2^{\lfloor c/256\rfloor}$. |
| `grundy_bounds` | The least-excluded-value sequences exist and eventually repeat. Every repeat projects to one of the binary repeats above. Some repeat has $b+d\le (\lvert S\rvert+1)^c$. |
| `beyond_polynomial` | For every choice of natural numbers $C,d,N$, there is a largest move $c>N$ with $P>Cc^d$ in the 91-move family. |
| `extra_moves` | All moves from 127 specified residue classes modulo 256 can be adjoined in any finite combination without changing any outcome. |
| `fixed_cardinality` | For each $k\ge 0$, adding $256i+2$ for $1\le i\le k$ gives exactly the same table with $91+k$ and $92+k$ moves for all $n\ge k+2$. |
| `first_difference` | The two binary sequences agree on every $x<P+74$ and differ at $P+74$. Existence comes from `exact_timings`. |
| `finite_test` | The first $2^m$ outcomes determine the entire sequence for games with moves at most $m$. Some repeat has $b+d\le 2^m$. |
| `dagstuhl` | For unbounded maxima $m=257e$, 92 moves give least eventual period exactly $2^e$ in both ordinary play and play where taking the heap to zero or below wins. |

`Exact` includes an existence clause. It characterizes **every** positive period at **every** proposed starting point for **every** sequence obeying the game rule. The proof establishes uniqueness by induction on the heap. Consequently a long transient, a nonminimal period or an inconsistent set of hypotheses cannot substitute for a long least period.

For the Dagstuhl family take $j=256h+9$, $n=2^j$, $e=n+j+8$, $m=257e$ and adjoin $m$ to the first row. Its residue 17 is safe and $m>c$. Hence $P=2^{m/257}$ exactly. In sink play, zero is terminal and the first $m$ positive heaps win. From heap $m+1$ the ordinary sequence begins again. We establish a start at $m+1$ for the sink rule, without claiming it is the earliest start. We exhibit one positive exponent and unbounded maxima. We do not prescribe every exponent or every maximum.

For Sprague–Grundy values, zero means loss. The proof therefore gives divisibility by $P$ for every eventual period in the first game and a preperiod of at least $P+178$ in the second. The exact values of these two nim-sequence timings are not determined here. Optional moves preserve binary outcomes. They need not preserve nim-values.

## Proof guide

1. **Build the counter.** [Logic](Counter/Logic.lean), [Transition](Counter/Transition.lean) and [Stream](Counter/Stream.lean) describe one step per group of 256 heaps. At time $nq+j$, with $0\le j<n$, process bit $j$ of $q$ and write bit $j$ of $q+1$, least significant bit first. The incoming carry is present exactly when $2^j$ divides $q+1$. The clock restarts each word. Move 98 suppresses the first restart after an overflow.
2. **Realize it with moves.** A loss is a Boolean one, so a heap computes the NOR of its legal predecessors. [Layout](Counter/Layout.lean) gives the 14 possible losing offsets, including three markers. It uses `decide +kernel` on a fixed finite set of masks to prove disjointness and coverage. The conditions hold in 150 admissible cases. A separate test handles all 81 pairs for the part of the long move crossing a block boundary. [Game](Counter/Game.lean) proves that these translations are exactly the legal options. The empty past accounts for negative indices. There is no input seed.
3. **Prove minimality.** [Timing](Counter/Timing.lean) uses the only consecutive pair of losses to align all periods to blocks. The reset at offset 24 then forces the full counter cycle. For the stopped sequence a reference word has period $256n$, forced by offset 177. Its last disagreement with the stopped game is at $P+177$. Any eventual period of a periodic reference word is already global, so that discrepancy fixes the earliest possible start.
4. **Derive the consequences.** [Grundy](Counter/Grundy.lean) constructs the mex sequence and proves a finite-window bound. [Windows](Counter/Windows.lean) compares two games using equal windows after prefixing each loss sequence with $m$ zero bits. [Padding](Counter/Padding.lean) tests disjoint residue translates. [Sink](Counter/Sink.lean) proves the shift for the second play convention. [Solution](Solution.lean) assembles these lemmas and proves the growth and comparison statements.

The [seven-page note](paper/subtraction-periods.pdf) gives the full informal proof, including a short translation table to check the computer-assisted layout by hand. Its count of at least $2^{127(n-2)}$ distinct extensions per row is an informal consequence of `extra_moves`. No complexity lower bound for algorithms reading the moves is asserted.

## Reproduce the checks

With [Elan](https://lean-lang.org/install/) on the path, work in a clean checkout. The toolchain is pinned to Lean 4.37.0. The manifest has no external packages.

```sh
lean --version
lake build Solution
lake env lean checks/Axioms.lean
lake env leanchecker --fresh Solution
python3 checks/verify.py --through 8
```

For Comparator on a Linux host with working Bubblewrap, use a fresh checkout and the pinned toolchain. Putting its binary directory first on the path ensures the bundled programs are found.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --paranoid --json
```

The local run on macOS used `lake comparator --inadvisably-no-sandbox --paranoid --json` on this project's own sources. The flag disables Comparator's inner Linux sandbox. Use a sandbox for untrusted projects. All six local reports succeeded, covering Lean default, Lean paranoid, lean4lean, nanoda, con-ron and con-leche. Palomar runs its own verification.

The only deliberate `sorry` holes are the nine independent statements in [Challenge.lean](Challenge.lean). A build of that file emits the expected warnings. The [solution](Solution.lean) never imports it. All nine proofs depend only on `propext`, `Classical.choice` and `Quot.sound`. No external computation is accepted as an axiom.

[checks/verify.py](checks/verify.py) uses Python 3.9+ and the standard library. It compares the two definitions sections, checks the local masks using sets, then computes the actual games directly from their moves. Equal windows certify repeats, prime divisors test minimality, and individual heaps check the first and last discrepancies. For larger samples run `python3 checks/verify.py --through 14` and compare [expected output](checks/expected.txt). These samples serve as regression tests. The Lean proof covers all lengths.

To typeset the note, run `pdflatex -no-shell-escape subtraction-periods.tex` twice in [paper](paper/) with a full TeX Live installation. Vector figures are included. To regenerate them first run `python3 figures.py` with ReportLab installed.

## Sources and prior formalizations

- [Demaine, Fleischer, Fraenkel and Nowakowski, problem 1](https://erikdemaine.org/papers/DagstuhlGames2002Open/paper.pdf#page=2) record the Althöfer–Flammenkamp question and its two terminal rules.
- [Larsson and Saha, Games of No Chance 6 (2025)](https://library.slmath.org/books/Book71/files/GONC6-02.pdf) state Conjecture 1, describe Flammenkamp's 1997 thesis experiments, report Guy's polynomial conjecture, and distinguish the seeded setting. Attribution to the thesis follows this survey.
- [Miklós and Post (2024)](https://doi.org/10.1007/s00182-024-00911-5) prove a superpolynomial result with a special initial seed. Our initial conditions come directly from the legal-move rule.
- [Zhang (2024)](https://doi.org/10.1016/j.tcs.2023.114350) proposed linear behavior for one varying move. [Zhao, Zhang and Shi (2026)](https://arxiv.org/abs/2611.28065v1) and [Pan (2026)](https://arxiv.org/abs/2611.31336v2) supplied quadratic counterexamples or extensions. Pan's ancillary files include Lean work for a different base. The present proof was developed independently and uses no code from those files.

The search included these publications, arXiv full text, the names of the conjectures, the fixed-base variant and ordinary versus seeded games. No earlier proof of the exponential claim was located in that search as of December 2026. This assessment can change with new bibliographic evidence.

## Production and review

Aniruth Ananthanarayanan is the named human author and designated maintainer. The human author initiated the project and specified the goal, license and authorship. OpenAI Codex (GPT-6) conducted the research, designed the counter and the move layout, wrote the proofs, performed the checks, and drafted the paper and repository. The search used C++, JavaScript and Python. The mathematical verification is in Lean.

The checks described here are self-assessment by the producing agent and mechanical proof checks. No independent human review, external endorsement or Palomar registration is claimed. See [formalization.yaml](formalization.yaml) for source roles, exact scope and automation disclosures.

Copyright 2026 Aniruth Ananthanarayanan. Licensed under the [Apache License, Version 2.0](LICENSE).
