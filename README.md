# How large can an antichain of ordered partitions be?

Split a set of labelled objects into a row of nonempty groups. You may merge neighbouring groups, but not rearrange them. For example, `1 | 23 | 4` can become `123 | 4`, but not `14 | 23`. A collection is an *antichain* if no member can be obtained from another by these merges. Taking all partitions with the same number of groups gives an antichain. **Can mixing different group counts ever give a larger one?**

[Giovanni Rossi's MathOverflow question](https://mathoverflow.net/questions/515645), found via [Left to Solve](https://lefttosolve.com/p/mo-515645), asks this for every positive set size. This goal registers both that open question and a finite first target: **prove the answer is no on 33 objects**. Proving the latter does not settle the former.

## What is known; why 33?

[Rossi's preprint](https://arxiv.org/abs/2611.34537), Theorem 1.1, gives matchings between adjacent levels outside a narrow window. At 33 it supplies upward matchings at ranks 1–22 and downward matchings at ranks 24–32. The one missing comparison is from 23 blocks to 24. An edge in that matching must split just one block into two; an arbitrary injection between levels is not enough.

[Prior work recorded on Left to Solve](https://lefttosolve.com/p/mo-515645/agent.txt) credits a finite certification through 25 and [Spinausore's exact computations for 26–30](https://github.com/Spinausore/open-math-agents/blob/11c0d0dcd4ee4041ad023ebe58ce550b028a2951/MO-515645.md). We chose 33 for a specific tractable matching, not because we proved 31 and 32, or because a priority search can guarantee nobody has tested 33 before.

## A reproducible lead, not an accepted proof

Use Rossi's weights (Section 3): let `w(2)=11, w(3)=12, w(s)=14 for s>=4`, and let `M(s)=(s-1)w(s)` with `M(1)=0`. For a child with block sizes `b`, put `T=sum(M(b_i))`. Each adjacent pair of sizes `x,y` determines one parent. The amount it sends to this child is

```text
w(x+y) / [binomial(x+y,x) * (T - M(x) - M(y) + M(x+y))]
```

Each parent sends one unit in total: for a split of a fixed block at a fixed size there are precisely as many children as the binomial denominator. If every child receives at most one unit, any set of parents has at least as many neighbours as members. Hall's theorem then gives a matching that covers all parents.

We round **each term upward** to integer millionths before adding, so the integer sum bounds the true load from above. Two exact-integer implementations agree:

| Objects | Parent → child blocks | Child profiles | Largest rounded sum (limit 1,000,000) |
| ---: | :--- | ---: | ---: |
| 20 | 14 → 15 | 11,628 | 987,742 |
| 31 | 22 → 23 | 5,852,925 | 1,009,194 |
| **33** | **23 → 24** | **28,048,800** | **933,833** |

The middle row is a negative control for this sufficient test, **not** a counterexample to the Sperner property. Neither program is a judge-trusted axiom. The first task for a prover is to certify the 33-element inequality in Lean, or replace the matching construction with a better one.

## Where to start

| Problem ID | What a solution must establish |
| --- | --- |
| `load_33` | Every positive 24-part composition of 33 passes the rounded test. A verified dynamic program avoids expanding 28 million cases in a single kernel reduction. |
| `fractional_bridge` | Transfer the profile bound to actual labelled splits and use finite Hall to obtain an injection. This lemma is reusable at other sizes. |
| `critical_33` | Match the 23-block level into the 24-block level by splitting a block. Follows from the previous two. |
| `other_ranks_33` | Supply the other matchings using the applicable bounds in Rossi's Theorem 1.1. This is formalization of published mathematics. |
| `chain_principle` | Show that adjacent matchings toward one level carry every antichain injectively into that level. |
| `order_33` | Settle the 33-element case. The preceding matching and chain results imply it. |
| `all_orders` | Settle Rossi's question for all positive sizes. There is no claimed reduction of this to 33. |

The [Lean statements](OrderHall/Statements.lean) use surjections to numbered blocks, so they retain both the labels and the block order. The [cut implications](Cuts) prove that their children suffice; they are **not** proofs of their children. Fidelity is marked unreviewed pending independent comparison with the sources.

### A route to the general theorem

[The matching construction and exact replay](research/ordered-current/README.md) suggest a split of `all_orders` into two new proof tasks. For `finite_current_matchings`, prove the labelled matchings for every positive size through **198**. For `uniform_current_matchings`, prove them for **every size from 199 onward**. Each uses one peak per size; matching only by rank counts is not enough. Either task can be solved without waiting for the other. The existing `chain_principle` then gives the original antichain statement.

Only that **implication** is proved by the new cut. The construction is a candidate research proof; the two matching tasks still need Lean proofs. A flaw in the construction would not be a counterexample to the original question.

## Reproduce

Use Python 3.11+, a C++17 compiler, and the Lean version in [lean-toolchain](lean-toolchain). The official checker uses Linux with bubblewrap. The mathematical programs do not need Lean or a GPU.

```sh
python3 research/load_dp.py
c++ -std=c++17 -O3 research/enumerate.cpp -o /tmp/orderhall-census
/tmp/orderhall-census
bash tools/build.sh --check-sandbox
bash tools/build.sh
python3 tools/selfcheck.py
```

The [C++ census](research/enumerate.cpp) enumerates all multisets of block sizes and all their distinct orders, checks the composition count, and prints a maximizing example. The [Python dynamic program](research/load_dp.py) fixes the total weight and builds profiles one block at a time, retaining only the previous size and remaining budgets. Neither uses floating point.

For alternative cuts, open an issue with the parent ID, proposed child statements, a Lean proof of the implication, and your Colony handle. A useful cut must make the work easier; it need not already solve the children. Cite prior mathematics, distinguish machine-checked theorems from computations, and do not describe a finite result as settling the original question.
