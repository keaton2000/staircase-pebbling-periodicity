# Eventual affine periodicity of optimal staircase pebbling

The entry point is `universal_staircase_pebbling` in `Universal.lean`. For every width w, there exist natural numbers p > 0, q and N such that both orientations satisfy

    f(n+p) = f(n) + q    for every n ≥ N.

Here f is the ordinary optimal pebbling number for the chosen orientation. Each target has its own sequence of moves from the same initial placement. The conclusion gives exact minima at both lengths using `Exact`. The parameters are shared by both orientations. In particular f(n) − nq/p is eventually periodic and bounded, by iterating along each residue class. This last reformulation is an elementary consequence. The formal statement is the integer recurrence.

## Checking the result

Use Lean 4.19.0 with Lake, Git and network access for the pinned dependencies. Extract Lean-Sources.zip into an empty directory, enter that directory and run

    sh verify.sh

The toolchain and manifest pin Lean and Mathlib. The script builds every local proof module and rechecks the entry point. If the Mathlib native cache helper fails on macOS, after Lake has fetched the sources, run the following command and retry the script.

    lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Real.Archimedean Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Data.Fintype.BigOperators Mathlib.Data.Nat.Dist Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Fintype.Pigeonhole Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Powerset Mathlib.Data.Nat.Factorial.Basic

The expected axiom list is `[propext, Classical.choice, Quot.sound]`. The recorded [clean build](audit/build.log) used a fresh extraction of the source ZIP and a new local build directory, with the existing dependency packages and their caches linked into it. No project object files were reused. The search files play no role in the proof.

## Definitions to audit

* `Universal/Staircase.lean` defines Site using diagonal coordinates c = i−j−ph and a = i+j−1 with 0 ≤ c < n and 0 ≤ a < w. The parity condition gives integral i,j. An edge changes each diagonal coordinate by one in absolute value. Thus either i or j changes by one and the other stays fixed. Phase zero is unprimed and phase one is primed. The coordinate interpretation follows the [original paper, p. 3](https://arxiv.org/pdf/1611.09686#page=3).
* `Universal/Concentration.lean` defines Reach. Its move rule requires distinct adjacent x,y and a natural-valued new distribution B satisfying B + 2 at x = D + 1 at y, as an equality of functions. Thus D has at least two pebbles at x. Exact in Staircase requires feasibility and comparison with every feasible placement. The padding lemmas discard inactive isolated slots in the internal representation.
* `Universal/Sharp.lean` proves `staircase_concentration` for every optimum on actual vertices. The machine uses a looser bound on padded arrays.

## Proof outline

### Concentration

Fix a column and let d be the absolute column distance from it. Write h for an upper bound on column size. Put B(r) equal to the mass at distance at most r and W(r) equal to the sum of D(x) times 2 raised to minus the absolute difference between d(x) and r. Every move weakly decreases W(r). A move from layer r to layer r+1 decreases it by 3/2.

Replace the ball by one pebble at every vertex and place an additional floor(2W(r)/3) at each vertex just outside. Replay the moves entirely outside. Each discarded entry into the exterior consumes at most one unit of the prepaid reserve at its destination. The decreasing potential pays for all such entries, including returns. Internal targets are already occupied. Optimality gives

    B(r) ≤ h(2r+1) + (4h/3) W(r).

For a terminal radius m covering the board, B(m) ≤ h(2m+1) by filling the board. For h ≥ 1 take u = 1−1/(12h). Weight the inequalities for r < m by (1−u)u^r and the terminal inequality by u^m. The left side becomes S = Σ D(x)u^d(x). The size contribution is at most 24h². The finite kernel estimate

    Σ_{r<m} u^r 2^(−|d−r|) ≤ 5u^d − 2(1/2)^d

bounds the reserve contribution by 5S/9. Therefore B(0) ≤ S ≤ 54h². On an actual staircase take h = ceil(w/2). The proof handles width zero separately.

### Local counts and finite states

The lemmas certify and realize establish the directed move-count criterion. At each vertex the initial count plus all arrivals must cover twice the departures and a unit demand at the target. Necessity follows from a move sequence. For sufficiency, if the target is empty and no positive outgoing count is executable, each source has at most one pebble. Summing the balances then forces total arrivals to exceed total departures, a contradiction. Execute a permitted move and induct on the remaining total.

`Universal/Board.lean` bounds each directed count for optimal placements using column potentials, and encodes the counts across each cut by two finite matrices. `Universal/Machine.lean` keeps the phase, the set of possible boundary matrices with no demand, and a set of such sets for individual targets already passed. Reading a column propagates old demands and creates a separate possibility set for each new target. Acceptance requires the zero boundary in every target set. The initial and final cuts are closed. This preserves independent reachability even when two targets have identical possibility sets.

### Periodicity

`Universal/Pump.lean` proves a finite weighted-walk theorem. For m states take p = m factorial. A sufficiently long minimum walk contains many disjoint short loops. Some length j between 1 and m occurs at least p/j times. Delete those loops in one walk and duplicate them in another. The two costs sum to twice the original cost. Thus

    f(n+2p) + f(n) ≤ 2 f(n+p)

for all sufficiently large n. The p-step differences on each residue class decrease weakly and cannot become negative because all costs are nonnegative. The one-step upper bound f(n+1) ≤ f(n)+w, obtained by filling one column, forces a common eventual increment. Prepending a column switches orientation at bounded expense. Comparing along a common multiple of the two periods proves equality of increments.

The proof gives existence. Its state space is far too large to suggest practical minimal periods. It leaves the predicted slope for widths 7k open in general.
