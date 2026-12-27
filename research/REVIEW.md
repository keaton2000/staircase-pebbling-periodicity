# Priority review

I found no earlier statement or proof that every fixed staircase width has an eventual affine recurrence for ordinary optimal pebbling, or that the orientations share its parameters. I also found no matching uniform column bound. This is a provisional negative search result. The particular contribution to investigate is the reduction of unrestricted pebbling to finite boundary data. Eventual behavior of finite weighted systems is established mathematics.

## Closest work

* [Győri, Katona, Papp and Tompkins](https://arxiv.org/abs/1611.09686), [journal article](https://doi.org/10.1016/j.disc.2018.06.042). Compare the diagonal definitions on page 3, the small-width formulas and Conjecture 3.3 on page 12. The recurrence does not identify the slope as k at width 7k.
* [Papp's thesis outline](https://www.cs.bme.hu/papp_phd_thesis_outline.pdf) supplies additional context on the staircase and grid questions.
* [Bunde et al.](https://arxiv.org/abs/math/0510621) provide important background on smoothing and ordinary optimal pebbling. The search included restricted pebbling, degree bounds and maximum piles.
* [De Schutter](https://www.sciencedirect.com/science/article/pii/S0024379500000136) studies eventual behavior of max-plus matrix powers. A change of sign exchanges max and min. The Lean proof develops its walk lemma directly.
* GitHub controls recovered the [length-11 archive](https://github.com/iimizu/ai-math-results), [width seven](https://github.com/keaton2000/staircase-pebbling-7) and [width eight](https://github.com/keaton2000/staircase-pebbling-8). The [tree project](https://github.com/Aeronix-Liu/optimal-pebbling-on-trees) and [cubic graph project](https://github.com/Suzukiritsu/optimal-pebbling-census) concern other families.

## Coverage and gaps

[API ledger](search.tsv) and [GitHub tree screen](trees.tsv) contain overlapping records. The first script [search.py](search.py) records public results and errors. Run in a fresh directory to preserve the original ledger. Tree records give repository, commit, entry count, truncation flag and matching paths for 23 repositories. The filename filter used staircase, periodic, strip, optimal.?pebbl and pebbl.*optim. It cannot detect differently named content inside files.

OpenAlex returned 181 metadata records for the quoted optimal-pebbling search and five direct citations of the journal DOI. Additional queries combined staircase graphs, periodic, strips, automata and bounded distributions. The earlier width-seven review also supplied a broader citation ledger. Web and arXiv searches covered fixed width, bounded bandwidth and treewidth, transfer matrices, finite-state algorithms, smoothing, periodic strips, rational density, grid products, Hungarian and Japanese variants, and GitHub-indexed pages. These are title, abstract, path and selected text checks. They do not constitute full reading of every hit.

GitHub searches covered repositories and READMEs, commits and issues including pull requests. The API script takes only the first 100 hits per GitHub query and the first 200 per OpenAlex query. Two broad GitHub queries exceeded that cap. All four anonymous code-search requests returned HTTP 401. Search engines, file trees and the earlier review partly compensate. Paid indexes, private work, unindexed results and simultaneous discoveries remain gaps. No claim of absolute priority is justified.
