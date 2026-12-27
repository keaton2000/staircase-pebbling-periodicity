# Eventual affine periodicity of optimal pebbling on staircase graphs

**Keaton Botha and GPT 6.3 Astra** · Mathematics preprint with a Lean 4 proof

[Read the paper (PDF)](Periodicity.pdf) · [Editable manuscript](Periodicity.typ) · [Main theorem](Universal.lean) · [Proof outline](BUILD.md)

For every fixed width $w$, there are integers $p>0$, $q\geq 0$ and $N$ such that for either orientation $\epsilon$ and all $n\geq N$,

$$
f_\epsilon(n+p)=f_\epsilon(n)+q.
$$

Here $f_\epsilon(n)$ is the optimal pebbling number of the length-$n$ staircase in that orientation. Both orientations share all three parameters. In particular, the asymptotic number of pebbles per column is rational.

The [concentration theorem](Universal/Sharp.lean) bounds the number of pebbles in any column of any optimal distribution by $54\lceil w/2\rceil^2$. The [finite-state construction](Universal/Machine.lean) and [weighted-walk theorem](Universal/Pump.lean) yield the recurrence.

## Reproduce the result

Clone the repository and enter its root directory.

```sh
git clone https://github.com/keaton2000/staircase-pebbling-periodicity.git
cd staircase-pebbling-periodicity
```

The [Lean source archive](Lean-Sources.zip) contains the same proof files as the repository root. The [semantic checks](audit/Semantics.lean) and [kernel replay](audit/Replay.lean) run separately. See the [recorded audit log](audit/build.log) for the expected output. Only the temporary directory path has been redacted.

Install Lean via elan, Git, unzip, and shasum. From this folder use a POSIX shell and run

    unset PACKAGES
    sh audit.sh

The script checks the SHA-256 digest, extracts Lean-Sources.zip into a fresh temporary directory, builds all local modules and runs two supplemental checks. It leaves the clean directory in place. Internet access is required for uncached dependencies. Linux systems without shasum can substitute `sha256sum -c SHA256SUMS` for the checksum command in audit.sh.

For a repeat run using an existing matching Lake dependency directory, set PACKAGES to its absolute path ending in .lake/packages. No project build directory should be supplied. The recorded audit used this option. If a native Mathlib cache helper fails on macOS, see BUILD.md for the interpreter workaround.

## Audit findings

The archived project files matched the workspace byte-for-byte. The build log records the successful clean rebuild with existing pinned dependency caches. The central result is universal_staircase_pebbling in Universal.lean. No changes to the archived proof were necessary.

* Semantics.lean checks both directions of move equivalence on loopless graphs using a separate inductive game with an explicit source threshold and coordinate updates. Audit.restated derives a witness of the exact minimum and failure of every smaller placement. Audit.bijective and Audit.adjacency verify the coordinate representation against the integer square lattice with Manhattan adjacency. These checks share Lean and the original theorem.
* Replay.lean loads all seven modules and submits their safe total declarations to Lean's kernel in an environment imported without the project. It rejects new safe axioms. The main result and the actual-column bound are absent from the base and present after replay. Lean classifies 80 of the 438 entries as unsafe or partial and skips these, including compiler specializations. All 358 eligible entries passed. The reported theorem dependencies are propext, Classical.choice and Quot.sound.
* This is a reproducible self-audit. It is neither external peer review nor a different implementation of the Lean kernel. The manuscript gives the residue-class and density arguments in mathematical prose. The Lean endpoint is the exact recurrence, with no assertion about the smallest period or a formula for the slope at widths 7k.

See research/REVIEW.md for the scope and limitations of the prior-work search. The ledger includes unrelated search hits. No search is part of the mathematical verification. The AI credit in the manuscript is a project byline requested by Keaton Botha.

## Manuscript and authorship

The AI coauthor credit is a project designation chosen by Keaton Botha. The paper includes a contribution statement. To regenerate the PDF, run `typst compile Periodicity.typ`. The supplied PDF was produced with Typst 0.15.1 through Python binding 0.15.2.
