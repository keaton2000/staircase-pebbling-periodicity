#let ink=rgb("142d44")
#let blue=rgb("175872")
#let mid=rgb("537080")
#set page(paper:"a4",margin:(x:27mm,top:25mm,bottom:24mm),
 header:context if counter(page).get().first()>1 [
   #set text(size:9pt,fill:mid)
   #smallcaps[Botha and GPT 6.3 Astra] #h(1fr) Periodicity of optimal staircase pebbling
   #v(-5pt)#line(length:100%,stroke:.45pt+rgb("9caeb8"))
 ], footer:context align(center,text(size:9.5pt,fill:ink,counter(page).display("1"))))
#set text(font:"Libertinus Serif",size:12.6pt,lang:"en")
#set par(justify:true,leading:.78em,spacing:.92em)
#show math.equation: set block(above: .85em,below:.85em)
#show heading: set text(fill:ink)
#show heading.where(level:1): set text(size:16.5pt)
#show heading.where(level:2): set text(size:12.7pt)
#show raw: set text(size:.83em)
#show link: set text(fill:blue)
#let th(label,body)=block(breakable:false)[#text(fill:ink,weight:"bold",label) #emph(body)]
#let tab(..args)=align(center,block(width:100%)[
 #set text(size:11.4pt)
 #set table(stroke:none,inset:(x:5pt,y:5pt),fill:(x,y)=>if y==0 {rgb("e6eff3")})
 #table(..args)
])
#let note(body)=block(inset:(x:3mm),text(size:10.1pt,body))
#let qed=h(1fr)+[$square.stroked$]
#let br=pagebreak
#let num(n)=h(1fr)+text(size:10pt)[(#n)]
#let alg(body)=block(width:100%,inset:9pt,fill:rgb("f2f6f7"),body)
#set document(title:"Eventual affine periodicity of optimal pebbling on staircase graphs",author:("Keaton Botha","GPT 6.3 Astra"),keywords:("optimal pebbling","staircase graph","finite automata","Lean 4"))
#align(center)[
 #v(2mm)
 #text(size:22pt,weight:"semibold",fill:ink)[Eventual affine periodicity of optimal\ pebbling on staircase graphs]
 #v(4mm)
 #text(size:14pt)[Keaton Botha and GPT 6.3 Astra#super[∗]]
 #v(1mm)
 #text(size:9.7pt,fill:mid)[∗ AI coauthor · Contribution statement on the final page]
]
#v(3mm)
#block(inset:(x:4mm))[
 #set text(size:11.5pt)
 *Abstract.* We prove that for every fixed staircase width, increasing the length by a suitable period eventually increases the optimal pebbling number by a constant. A single period, increment and threshold work for both orientations. Every minimum solvable distribution has at most $54 ceil(w/2)^2$ pebbles in any one column of a width-$w$ staircase. The estimate follows by replacing successively larger intervals and averaging the costs of restoring reachability across their boundaries. It bounds the directed move counts needed at each cut. A finite automaton then records separate reachability conditions for all targets. A short-loop argument for minimum-cost walks gives the recurrence without a connectivity assumption on the automaton. The resulting asymptotic density per column is rational. We give a complete Lean 4 formalization and supplementary checks of the lattice and move definitions.
]
#note[*Keywords.* Graph pebbling, staircase graphs, finite automata, weighted walks.\
*Mathematics Subject Classification (2020).* 05C57, 05C85, 68Q45.]
= 1. Introduction
A pebbling move consumes two pebbles at a vertex and places one at a neighbor. A distribution solves a graph if each vertex can receive a pebble from that distribution, allowing a different sequence of moves for each target. Write $pi_"opt"(G)$ for the least size of such a distribution \[1\].

Győri, Katona, Papp and Tompkins \[2\] introduced staircase graphs to study diagonal strips of the square grid. Exact results for small widths and the later width-seven and width-eight calculations \[5, 6\] suggest a question independent of the particular formulas. Must the cost of adding a fixed number of columns eventually be constant?

#th("Theorem 1.")[For every positive integer $w$ there are integers $p ≥ 1$, $q ≥ 0$ and $N ≥ 0$ such that, for both $epsilon in {0,1}$ and every $n ≥ N$,
$ f_epsilon(n+p) = f_epsilon(n)+q, $
where $f_epsilon(n)$ is the optimal pebbling number of the width-$w$, length-$n$ staircase with initial phase $epsilon$.]

It follows that $f_epsilon(n)/n$ tends to a rational number independent of the phase. The error after subtracting this linear term is eventually periodic. The distinction between the two phases survives in the error, as the examples in Section 10 show.
#br()
= 2. The graph and the proof strategy
== 2.1. Coordinates
Fix a width $w$ and a phase $epsilon in {0,1}$. Take the subgraph of the integer square lattice induced by
$ 1 ≤ i+j ≤ w, quad epsilon ≤ i-j < epsilon+n. $
Use the column index $c=i-j-epsilon$ and the row label $s=i+j$. Thus $0 ≤ c < n$, $1 ≤ s ≤ w$, and $s equiv c+epsilon (mod 2)$. The inverse sends $(c,s)$ to
$ ((s+c+epsilon)/2, (s-c-epsilon)/2). $
The parity condition makes both coordinates integral. Two sites are adjacent exactly when their column indices differ by one and their row labels differ by one in absolute value. Indeed, the two signed unit changes in the diagonal coordinates correspond to changing exactly one lattice coordinate by one. Phase zero gives the unprimed orientation and phase one the primed orientation when $w$ is odd. For even width the orientations are isomorphic by $s mapsto w+1-s$. An empty graph has optimum zero.
#let strip(ph)=box(width:60mm,height:32mm)[
 #for c in range(7) {
  for s in range(1,6) {
   if calc.rem(c+ph+s,2)==0 {
    let x=(4+8*c)*1mm
    let y=(27-5*s)*1mm
    if c < 6 {
     for ds in (-1,1) {
      if s+ds >= 1 and s+ds <= 5 { place(top+left,dx:x,dy:y,line(end:(8mm,-5mm*ds),stroke:.7pt+mid)) }
     }
    }
    place(top+left,dx:x - 1mm,dy:y - 1mm,circle(radius:1mm,fill:ink))
   }
  }
  place(top+left,dx:(3+8*c)*1mm,dy:24mm,text(size:8.6pt,fill:mid,str(c)))
 }
 #place(top+left,dx:32mm,dy:0mm,line(end:(0mm,23mm),stroke:(paint:rgb("b85b2d"),thickness:1pt,dash:"dashed")))
]
#align(center)[#strip(0)#h(6mm)#strip(1)]
#note[*Figure 1.* Width five, length seven. The left panel starts with phase zero and the right with phase one. Each dashed line marks the cut after column three. Moves across the cut in both directions contribute to a target’s certificate.]
== 2.2. The obstruction at a cut
A fixed number of sites per column does not immediately give a finite collection of boundary conditions. Piles may be arbitrarily large, and a sequence can cross the same cut repeatedly. We first prove a local mass estimate for every optimum. A second potential estimate bounds the number of moves on each directed edge. Only then do we pass to a finite set of boundary conditions.

The last step belongs to the theory of weighted walks, related by sign reversal to powers over the max-plus algebra \[4\]. We prove the needed result directly. The graph of states may be reducible, so a separate argument will show that the growth rates on different length classes coincide.
#br()
= 3. A uniform bound on concentration
We work first on any finite graph whose vertices lie in integer columns of size at most $h ≥ 1$. Edges change the column by at most one. A prescribed subset of vertices may serve as targets. Let $D$ be a distribution of minimum total mass among those solving all prescribed targets. Fix a central column $j$ and put $d(x)=abs(c(x)-j)$. For an integer radius $r ≥ 0$ write
$ B_r = sum_(d(x)≤r) D(x), quad W_r(D)=sum_x D(x) 2^(-abs(d(x)-r)). $
A layer of positive radius has at most $2h$ vertices, and the central layer has at most $h$.

#th("Lemma 2 (replacement).")[For every nonnegative integer $r$,
$ B_r ≤ h(2r+1) + 4/3 h W_r(D). $]
*Proof.* Let $k_r(x)=2^(-abs(d(x)-r))$. On a move from $x$ to $y$, the loss of potential is $2 k_r(x)-k_r(y)$. This is nonnegative since $abs(d(x)-d(y))≤1$. A move from the ball $d≤r$ into the exterior must go from layer $r$ to layer $r+1$. Its loss is exactly $3/2$. Consequently the total number of such moves in any one sequence is at most
$ b_r(D) = floor(2/3 W_r(D)). $
Replace all pebbles in the ball by one pebble on each of its vertices. Leave the exterior unchanged except for adding $b_r(D)$ pebbles at each vertex of layer $r+1$. Every internal target is now occupied.

For an exterior target choose a successful original sequence. Keep only the moves with both endpoints outside. After each prefix let $D'$ be the current original distribution. At every exterior vertex the replay has at least the original count, with a surplus of at least $b_r(D')$ on layer $r+1$. This holds initially. An exterior move changes both distributions equally there and cannot increase the required surplus. Discarding a move into the ball retains its source pebbles. A move wholly inside makes no change outside. Finally, discarding a move out of the ball costs one unit of surplus at its destination, while the potential loss decreases the required reserve by at least one. This proves the invariant, including legality of all retained moves.

The replacement is therefore solvable. Its cost is at most the old cost minus $B_r$, plus $h(2r+1)+2h b_r(D)$. Minimality gives the assertion. #qed

The same reserve works separately for every target. Charging for their combined traffic would describe a different game.
#br()
= 4. Averaging the replacement inequalities
#th("Theorem 3 (concentration).")[Every minimum distribution in the setting of Section 3 has at most $54h^2$ pebbles in any column. In particular every optimal staircase distribution satisfies
$ sum_(x: c(x)=j) D(x) ≤ 54 ceil(w/2)^2. $]
*Proof.* Choose $m$ with $d(x)≤m$ for all vertices, and put $u=1-1/(12h)$. Then $3/4≤u<1$. Use weights $(1-u)u^r$ for $0≤r<m$ and terminal weight $u^m$ at $m$. They sum to one. At the terminal radius use $B_m≤h(2m+1)$, since placing one pebble everywhere suffices. The weighted left side is
$ S = sum_x D(x) u^(d(x)), $
because a vertex of distance $d$ contributes for all radii from $d$ onward, with total weight $u^d$. In particular $B_0≤ S$.

For the size terms, summing the finite geometric progression gives
$ (1-u) sum_(r=0)^(m-1) u^r (2r+1) + u^m (2m+1)
= 1+2 sum_(i=1)^m u^i ≤ 2/(1-u). $
Multiplying by $h$ bounds their total contribution by $24h^2$.

For the potential terms we need, for $d≥0$, the estimate
$ sum_(r=0)^(m-1) u^r 2^(-abs(d-r)) ≤ 5u^d - 2 dot 2^(-d). $
To see this, divide by $u^d$. The terms with $r<d$ are bounded in sum by $sum_(i=1)^d (1/(2u))^i ≤ 2(1-(2/3)^d)$. Those with $r≥d$ contribute at most $sum_(i=0)^infinity (u/2)^i ≤ 2$. Thus the quotient is at most $4-2(2/3)^d ≤ 5-2(1/(2u))^d$. The formalization proves the displayed bound by finite induction.

After interchanging the finite sums, the potential contribution is at most
$ 4/3 h(1-u) sum_x D(x) 5u^(d(x)) = 5/9 S. $
Hence $S≤24h^2+5S/9$, so $B_0 ≤ S ≤ 54h^2$. On a staircase each column uses one parity class of row labels, with at most $ceil(w/2)$ sites. #qed

No cutoff has been imposed on the starting distributions. The estimate follows from minimum total mass, which will allow finite certificates without changing the optimization problem.
#br()
= 5. From moves to bounded certificates
For adjacent vertices $x,y$ let $F(x,y)$ count moves from $x$ to $y$. Set this count to zero for nonedges. Write $I(x)=sum_y F(y,x)$ and $O(x)=sum_y F(x,y)$. Fix one target $t$, and let $delta_t$ be the indicator of that vertex.

#th("Lemma 4 (balance).")[On a finite loopless graph a target $t$ is reachable from $D$ precisely when nonnegative integer counts exist with
$ delta_t(x) + 2O(x) ≤ D(x)+I(x) quad "for every vertex" x. $]
*Proof.* Any successful sequence supplies the counts by conservation at each vertex. Conversely, induct on the total number of prescribed moves. Stop immediately if $t$ is occupied. Otherwise, some $x$ with $O(x)>0$ must have at least two pebbles. Indeed, if all sources have at most one pebble, then at a source
$ delta_t(x) + O(x) ≤ D(x)+I(x)-O(x) ≤ I(x). $
The same inequality holds at a nonsource since either it has zero demand or it is the empty target. Summing gives $1+sum_x O(x)≤sum_x I(x)$, a contradiction.

Choose a positive count out of such a source, perform that move and decrease its count by one. Both sides decrease by two at the source. At the destination the right side stays unchanged because one arrival is replaced by an actual pebble. The induction hypothesis applies. #qed

For example, take adjacent vertices $x,y$ with two pebbles on each and an occupied target elsewhere. A certificate can include both $x arrow.r y$ and $y arrow.r x$ even when stopping immediately suffices. More sharply, with one pebble on each of $x,y$ the same two counts satisfy balance but neither move is executable. The proof may leave unused counts. Requiring the whole multiset of moves to admit a legal ordering is a stronger problem, studied by Milans and Clark \[3\].

#th("Lemma 5 (finite capacities).")[If every column has mass at most $L$ and every edge changes column by one, each directed edge is used at most $2L$ times in any sequence.]
*Proof.* For an edge leaving column $j$, use potential $sum_x D(x)2^(-abs(c(x)-j))$. Its initial value is at most $L(1+2sum_(i≥1)2^(-i))=3L$. Every move is nonincreasing and every departure from $j$ loses $3/2$. The assertion follows. #qed

For uniform arrays of $w$ slots per column the implementation uses the convenient bounds $L=54(w+1)^2$ and $H=5L$ for column mass and directed counts. These looser bounds suffice. They need hold only for some optimum to preserve the minimum.
#br()
= 6. Encoding a cut
== 6.1. Slots and matrices
Use all $w$ row labels in every column. A slot of the wrong parity is isolated and has no demand. Extending by zero preserves feasible placements, and restricting to the live sites preserves every legal move and cannot increase total size. Hence the padded and original optima agree.

Number the cuts $0,…,n$. Cut $i$ is just before column $i$, with cut $n$ at the far end. The alphabet of boundary data is the finite set
$ cal(P) = {0,…,H}^(w times w) times {0,…,H}^(w times w). $
For $C_i=(U_i,V_i)$ the entry $U_i(a,b)$ counts moves from row $a$ in column $i-1$ to row $b$ in column $i$. The entry $V_i(a,b)$ counts moves from row $a$ on the right to row $b$ on the left. Require $C_0=C_n=bold(0)$, the zero pair. Internal matrices must vanish off edges.

== 6.2. The local relation
Let $d$ be the distribution vector of column $i$, $e$ its demand vector, and $L'=(U,V)$ and $R=(U',V')$ the two adjacent pairs. Define $T_i(d,e,L',R)$ by requiring the right pair to respect the edges from $i$ to $i+1$ and, for each $a$, requiring
$ e(a)+2 sum_b (V(a,b)+U'(a,b)) ≤ d(a)+sum_b (U(b,a)+V'(b,a)). $
For the final column the stipulated zero right pair respects every edge restriction. At internal columns the left pair has already been checked. Only the parity of $i$ affects the relation for fixed initial phase.

#th("Proposition 6.")[Suppose that for each live target $t$ one can choose a sequence of pairs with zero ends satisfying all local relations, with unit demand at $t$ and zero demand elsewhere. Then the distribution solves the staircase. Conversely every minimum solvable distribution has this property.]
*Proof.* For a given target read the two directed counts on each edge from its unique cut. The local inequality is exactly Lemma 4 at that row, so a successful sequence exists. Conversely, apply Theorem 3 to an optimum. For each target take a successful sequence. Lemma 5 puts every count in range. Grouping the counts by cuts gives the required pairs. #qed

The quantifier over targets precedes the choice of the matrices. In general there is no single certificate serving all demands.
#br()
= 7. A finite automaton for solvability
For any set $X subset.eq cal(P)$ put
$ A_i(d,e,X) = {R in cal(P) : exists L' in X, T_i(d,e,L',R)}. $
After the first $i$ columns record the phase $i mod 2$, a set $X_i$ of possible pairs for zero demand, and a family $cal(Y)_i$ of subsets of $cal(P)$. For each target among these columns the family contains its set of possible pairs with a single unit demand at that target. Initialize $X_0={bold(0)}$ and $cal(Y)_0=emptyset$.

When reading vector $d$ at column $i$, form
$ X_(i+1) = A_i(d,0,X_i), $
$ cal(Y)_(i+1) = & {A_i(d,0,Y) : Y in cal(Y)_i} \
  & union { A_i(d,delta_a,X_i) : a " is live in column " i }. $
Here $delta_a$ denotes unit demand at row $a$. Advance the phase by one modulo two. Equal sets of pairs can be merged. The empty set, if reached for a target, must remain a member of the family.

#th("Lemma 7.")[The minimum distribution cost equals the minimum cost of a length-$n$ walk from the initial state to a state with $bold(0) in Y$ for every $Y in cal(Y)_n$. Each transition has cost $sum_a d(a)$.]
*Proof.* Induct on the prefix length. The only possible initial pair is zero. A history of pairs for an old target extends exactly by the first family in the update. A new target requires a zero-demand prefix and the second family. Conversely, a witnessing left pair and a history producing it can be extended by any permitted right pair. Thus every set has the stated interpretation. Identical sets have identical future images, which justifies forgetting their multiplicities.

The acceptance condition closes the last boundary for each target. By Proposition 6 every accepted walk supplies a solvable distribution, choosing one witnessing vector per transition. Conversely, an optimum supplies an accepted walk of equal cost. #qed

There are at most $2 dot 2^M dot 2^(2^M)$ states, where $M=(H+1)^(2w^2)$. Transition costs may be unbounded. One may retain a least cost between each ordered pair of states whenever there is a transition. The proof below works directly with arbitrary nonnegative integer costs.
#br()
= 8. Minimum costs of long walks
Consider a finite directed system with $m≥1$ states, a start state and a set of accepting states. Let $F(n)$ be the minimum total cost of an accepting walk of length $n$, assumed finite for every $n≥0$. Costs are nonnegative integers. Assume also that $F(n+1)≤F(n)+C$ for a constant $C≥0$.

#th("Lemma 8 (symmetric change of length).")[Put $P=m!$ and $T=m((m+1)P+1)$. For $n≥T$ one has
$ F(n+2P)+F(n) ≤ 2 F(n+P). $]
*Proof.* Take a minimum accepting walk of length $n+P$. Split its initial segment into $(m+1)P+1$ disjoint blocks of $m$ edges. In each block two of the $m+1$ consecutive states coincide. The subwalk between them is closed, of some length $j$ between one and $m$. The selected subwalks have disjoint edge positions.

Some length $j$ occurs more than $P$ times, so we can select $P/j$ of those subwalks since $j$ divides $P$. Removing the selected subwalks preserves both endpoints and shortens the walk by $P$. In a separate copy, repeat each selected subwalk once. This lengthens the walk by $P$. Each removed edge is paid for a second time in the longer walk, so the sum of the two costs is exactly twice the cost of the original walk. Taking minima gives the inequality. #qed

#th("Proposition 9.")[There are integers $Q≥0$ and $N$ such that $F(n+P)=F(n)+Q$ for every $n≥N$.]
*Proof.* Set $Delta(n)=F(n+P)-F(n)$. Lemma 8 gives $Delta(n+P)≤Delta(n)$ for $n≥T$. A negative value there would force the values of $F$ along that progression to become negative. Thus each of the $P$ sequences of differences eventually stabilizes at a nonnegative integer $Q_r$, indexed by the residue $r$ modulo $P$.

Fix a sufficiently large $n$ of residue $r$. For all $k≥0$,
$ F(n+1)+k Q_(r+1) ≤ F(n)+k Q_r+C, $
with indices read cyclically. Letting $k$ grow forces $Q_(r+1)≤Q_r$. The cyclic chain makes all values equal. Take the maximum of the finitely many stabilization thresholds. #qed

The one-step bound is essential to this argument. For example, from a common accepting start one may enter either of two disjoint two-cycles. In the first component every edge, including entry, costs zero, and only even lengths are accepted. In the second every edge costs one, and only odd lengths are accepted. The minima alternate between zero and $n$. No common affine increment exists.
#br()
= 9. The two orientations
*Proof of Theorem 1.* For fixed $w$ and $epsilon$, Lemma 7 identifies $f_epsilon$ with a minimum walk cost. Occupying every site gives a finite cost for every length. Extending a solution by one column with a pebble at each new vertex preserves every old sequence. Consequently
$ f_epsilon(n+1) ≤ f_epsilon(n)+w. $
Proposition 9 gives periods $p_0,p_1$ and increments $q_0,q_1$ for the two phases. Pass to the common period $p=p_0 p_1$. Beyond a common threshold the corresponding increments are $Q_0=p_1 q_0$ and $Q_1=p_0 q_1$.

Prepending one column changes the initial parity. After relabelling the columns, the last $n$ columns of the new graph are isomorphic to the old graph of the other phase. Occupying the prepended column therefore gives
$ f_0(n+1)≤f_1(n)+w, quad f_1(n+1)≤f_0(n)+w. $
Choose $n$ beyond the threshold and substitute $n+k p$ in both inequalities. The first becomes
$ f_0(n+1)+k Q_0 ≤ f_1(n)+k Q_1+w $
for all $k≥0$, forcing $Q_0≤Q_1$. The second gives the reverse inequality. Their common value is the required $q$. #qed

#th("Corollary 10.")[For each width there is a rational number $alpha_w$ and, for each phase, a rational-valued periodic function $b_epsilon$ such that for all sufficiently large $n$,
$ f_epsilon(n) = alpha_w n + b_epsilon(n). $]
*Proof.* Set $alpha_w=q/p$. For each residue class choose a representative $n_r ≥ N$. Assign the value $f_epsilon(n_r)-alpha_w n_r$ to the class. Theorem 1 makes the choice independent of representative. #qed

== 9.1. A wider class of graphs
The fixed-phase proof requires only a fixed finite set of slots, an adjacency relation between successive columns repeating every two steps, and designated targets repeating with the same period. The concentration and count arguments work unchanged for this class. The Lean theorem `Strip.universal` is stated at this level. Equality of increments for two starting patterns uses the extra comparison by prepending.
#br()
= 10. Interpretation and limitations
== 10.1. Examples
At width one there are no edges. Phase zero has $floor(n/2)$ vertices and phase one has $ceil(n/2)$. Each vertex must carry a pebble. Both optima therefore increase by one every two columns, even though their values differ at every odd length.

The width-seven formulas of \[5\] give a less degenerate illustration. The table records the excess over length after the exceptional initial lengths.
#tab(columns:(2.5fr,1fr,1fr,1fr,1fr),align:(left,center,center,center,center),
 [Residue of $n$ modulo 4],[0],[1],[2],[3],
 [$f_0(n)-n$],[2],[3],[2],[3],
 [$f_1(n)-n$],[2],[2],[2],[1])
#note[*Table 1.* Eventual corrections at width seven, valid for $n ≥ 14$. Each phase increases by four when four columns are added. The smallest eventual period of the correction need not be the same for the two phases.]

At width eight the value $ceil(5n/4)+1$ for $n≥7$ in \[6\] has increment five over four columns. These examples use their own lower bounds. The universal proof does not use the formulas.

== 10.2. The conjectured density at multiples of seven
Conjecture 3.3 of the preprint of Győri et al. \[2\] predicts $pi_"opt"(S_(7k,n))=k n+O(1)$ for every fixed $k≥1$. Corollary 10 reduces this to the equality $alpha_(7k)=k$. For completeness, the upper bound follows by partitioning the row labels into $k$ consecutive groups of seven. Each group induces a width-seven graph of one of the two phases. Solving each group separately and using \[5\] gives $f_epsilon(n) ≤ k n + O_k(1)$. No matching general lower bound follows from periodicity alone.

== 10.3. Effective size of the state space
Even a single boundary pair records $2w^2$ integers. The family of subsets in Section 7 introduces a second power set, and Section 8 uses a factorial period. These estimates prove existence but give very large periods. A useful computational question is which boundary conditions have identical effects on every continuation. Any exact identification of such conditions would reduce the walk problem while preserving its minimum.
#br()
= 11. Formalization and audit
The accompanying Lean 4 development makes no reference to a finite list of tested widths. Its entry point `universal_staircase_pebbling` has the following quantifier order, with all number variables natural and $epsilon$ a two-element index.
$ forall w quad exists p,q,N quad p>0 and forall epsilon quad forall n≥N quad exists k, $
$ "Exact"(G_epsilon(w,n),k) and "Exact"(G_epsilon(w,n+p),k+q). $
Here `Exact` witnesses a distribution of the stated total mass, proves reachability for every target and compares the mass with every solvable distribution. This characterizes a unique value at each length. The zero-width case in Lean is harmless.

#tab(columns:(1.25fr,3.25fr),align:left,
 [Source],[Role in the argument],
 [`Concentration`],[Legal moves, replacement, finite averaging, directed counts and their realization.],
 [`Pump`],[Closed subwalks, paired changes of length and stabilization of minimum costs.],
 [`Board`],[Padded arrays, bounds on counts, boundary matrices and local balance.],
 [`Machine`],[Histories, target sets, acceptance, minimum walks and the one-column extension.],
 [`Staircase`],[Removal of padding, live sites and comparison of phases.],
 [`Sharp`],[The bound $54 ceil(w/2)^2$ on the actual graph.],
 [`Universal.lean`],[The final statement in terms of exact minima.])
#note[*Table 2.* The first six filenames are modules under `Universal/`. The audit files are separate from these seven source files.]

The paper uses a geometric-series estimate in Section 4 and a residue-class argument in Section 8. Lean uses finite induction for the former. For the latter it selects a least eventual step difference, then bounds how long any larger difference can persist using the one-step extension bound. Corollary 10 and the discussion in Section 10 are consequences or examples outside the formal entry point.

The supplement `Semantics.lean` gives a second formulation of a move with explicit source availability and subtraction. It proves equivalence on loopless graphs and restates the conclusion with a failed target for every smaller placement. Separate lemmas verify a bijection with the integer lattice region and equivalence of the edge predicate with Manhattan distance one.
#br()
= 12. Independent verification
== 12.1. Clean build
Use the accompanying supplement on a Unix-like system with Git, a Lean toolchain manager such as elan, `unzip` and `shasum`. The pinned compiler is Lean 4.19.0. The Lake manifest pins Mathlib at revision `c44e0c8ee63c` and records the transitive dependencies. In the extracted supplement directory, with network access for dependencies, run
#alg[```sh
unset PACKAGES
sh audit.sh
```]
The script checks the source archive hash, extracts into a new temporary directory, copies the two audit files and runs the build, semantic checks and kernel replay. It prints the path of the new directory. The exact SHA-256 digest of `Lean-Sources.zip` is
#align(center)[#text(size:9.1pt)[`e9d0c201afe2eabf130fbefb4c5166ae683f18c765e7985cb2ca323b7d788587`]]
For a manual run, execute the following from the extracted supplement directory.
#alg[```sh
shasum -a 256 -c SHA256SUMS
work=$(mktemp -d)
unzip -q Lean-Sources.zip -d "$work"
cp audit/Semantics.lean audit/Replay.lean "$work/"
cd "$work"
sh verify.sh
lake env lean Semantics.lean
lake env lean --run Replay.lean
```]
== 12.2. Expected results and trust boundary
The build must succeed with no missing proofs. The main theorem, the concentration result and the audit theorems report only `propext`, `Classical.choice` and `Quot.sound`. The replay imports the dependency environment separately and uses Lean’s replay API to recheck the project declarations. For this archive it reports
#alg[`Kernel replay passed for 358 safe total entries of 438.`]

The API skips 80 entries classified as unsafe or partial. They include compiler-generated specializations. No extra axiom appears in the reported theorem dependencies. The recorded run reused cached dependencies while rebuilding all seven project modules. Replay uses the same Lean kernel. It supplies a second checking path, with the same trust in Lean and its dependencies. The accompanying audit is a self-audit and has no external referee endorsement.
#br()
= Declarations
== Authorship and use of AI
Keaton Botha selected the research direction and directed the investigation. GPT 6.3 Astra is the AI coauthor credit chosen by Botha for the ChatGPT and Codex assistance used in this project. The AI contribution included developing the concentration argument and finite-state proof, writing the Lean formalization, carrying out the supplementary audit and drafting the manuscript. This credit is a project designation. The human author is responsible for reviewing the claims and deciding on submission.

== Availability and scope
The supplement contains the editable Typst source, the pinned Lean archive, a checksum, executable verification scripts, the supplementary semantic checks and the recorded build log. There is no dependence on a numerical search or a private certificate database. The priority review located no previous general recurrence for this problem. This observation is subject to indexing and search limitations. The balance method and the theory of weighted walks have earlier precedents \[3, 4\].

= References
#set par(hanging-indent:1.45em,spacing:.86em)
\[1\] D. P. Bunde, E. W. Chambers, D. Cranston, K. Milans and D. B. West. Pebbling and optimal pebbling in graphs. _Journal of Graph Theory_ *57* (2008), 215–238. #link("https://doi.org/10.1002/jgt.20278")[doi:10.1002/jgt.20278].

\[2\] E. Győri, G. Y. Katona, L. F. Papp and C. Tompkins. The optimal pebbling number of staircase graphs. _Discrete Mathematics_ *342* (2019), 2148–2157. #link("https://doi.org/10.1016/j.disc.2018.06.042")[doi:10.1016/j.disc.2018.06.042]. Preprint #link("https://arxiv.org/abs/1611.09686")[arXiv:1611.09686].

\[3\] K. Milans and B. Clark. The complexity of graph pebbling. _SIAM Journal on Discrete Mathematics_ *20* (2006), 769–798. #link("https://arxiv.org/abs/math/0503698")[arXiv:math/0503698].

\[4\] B. De Schutter. On the ultimate behavior of the sequence of consecutive powers of a matrix in the max-plus algebra. _Linear Algebra and its Applications_ *307* (2000), 103–117. #link("https://doi.org/10.1016/S0024-3795(00)00013-6")[doi:10.1016/S0024-3795(00)00013-6].

\[5\] K. Botha and GPT 6.3 Astra. #link("https://github.com/keaton2000/staircase-pebbling-7/tree/c3a0546c7448578790c15ce82234c90266d85ee5")[_The optimal pebbling numbers of width-seven staircase graphs_]. Preprint and Lean formalization, revision `c3a0546c7448`.

\[6\] K. Botha and GPT 6.3 Astra. #link("https://github.com/keaton2000/staircase-pebbling-8/tree/32bc98d57c6de6f0a416b4b073265d9e67a8b10e")[_The optimal pebbling number of width-eight staircase graphs_]. Preprint and Lean formalization, revision `32bc98d57c6d`.
