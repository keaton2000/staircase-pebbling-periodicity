import Universal.Machine
namespace Strip
open Finset
noncomputable section
open scoped Classical

variable {V : Type} {T : V → Prop} {E : V → V → Prop}
def induced (E : V → V → Prop) (x y : Subtype T) := E x y
def pad (B : Subtype T → ℕ) (x : V) := if e : T x then B ⟨x,e⟩ else 0

lemma removeUnused (g : ∀ x y, E x y → T x ∧ T y)
    {t : Subtype T} {D : V → ℕ} (h : Reach E t.val D) :
    Reach (induced E) t (fun x : Subtype T => D x.val) := by
  induction h with
  | here a => exact .here a
  | @move D B x y e ne m _ ih =>
    have a := g x y e
    apply Reach.move (x:=⟨x,a.1⟩) (y:=⟨y,a.2⟩) e (fun u => ne (congrArg Subtype.val u)) _ ih
    intro z; simpa [unitAt,Subtype.ext_iff] using m z.val

lemma addUnused {t : Subtype T} {B : Subtype T → ℕ} (h : Reach (induced E) t B) :
    Reach E t.val (pad B) := by
  induction h with
  | here a => exact .here (by simpa [pad,t.property] using a)
  | @move D B x y e ne m _ ih =>
    apply Reach.move (x:=x.val) (y:=y.val) e (fun u => ne (Subtype.ext u)) _ ih
    intro z
    by_cases v : T z
    · simpa [pad,unitAt,v,Subtype.ext_iff] using m ⟨z,v⟩
    · have a : z ≠ x.val := fun u => v (u.symm ▸ x.property)
      have b : z ≠ y.val := fun u => v (u.symm ▸ y.property)
      simp [pad,v,unitAt,a,b]

lemma pad_mass [Fintype V] (B : Subtype T → ℕ) : mass (pad B) = mass B := by
  unfold mass
  rw [← Fintype.sum_subtype_add_sum_subtype T]
  have e : ∑ i : {x // ¬ T x}, pad B i.val = 0 := sum_eq_zero (by intro i _;simp [pad,i.property])
  rw [e,add_zero]
  apply sum_congr rfl;intro i _;simp [pad,i.property]

def Exact [Fintype V] (E : V → V → Prop) (k : ℕ) :=
  ∃ D : V → ℕ, mass D = k ∧ (∀ t, Reach E t D) ∧
    ∀ B : V → ℕ, (∀ t, Reach E t B) → k ≤ mass B

variable {w n : ℕ}
lemma exact_opt (G : Pattern w) (n : ℕ)
    (g : ∀ x y : Vtx w n, adj G x y → target G x ∧ target G y) :
    Exact (induced (T:=target (n:=n) G) (adj G)) (opt G n) := by
  have min (B : Subtype (target (n:=n) G) → ℕ) (h : ∀ t, Reach (induced (adj G)) t B) :
      opt G n ≤ mass B := by
    let A : Distn w := fun i a => if t : i<n then pad B (⟨i,t⟩,a) else 0
    have a : atV (n:=n) A = pad B := by funext x;simp [A,atV]
    rw [← pad_mass B,← a,massCost]
    apply least
    unfold win;rw [a]
    exact fun t v => addUnused (h ⟨t,v⟩)
  obtain ⟨D,s,e⟩ := witness G n
  let B := fun x : Subtype (target (n:=n) G) => atV D x.val
  have sol (t) : Reach (induced (adj G)) t B :=
    removeUnused g (sound G s t.val t.property)
  refine ⟨B,le_antisymm ?_ (min B sol),sol,min⟩
  rw [← e,← massCost]
  have u := Fintype.sum_subtype_add_sum_subtype (target (n:=n) G) (atV D)
  exact le_trans (Nat.le_add_right _ _) u.le

/-- Diagonal coordinates are i-j=ph+c and i+j=1+a. -/
def live (ph c : ℕ) (a : Fin w) := (a.val+1)%2=(ph+c)%2
def near (a b : ℕ) := a+1=b ∨ b+1=a
def stair (w ph : ℕ) : Pattern w where
  active := live ph
  link := fun i a b => live ph i a ∧ live ph (i+1) b ∧ near a.val b.val
  act2 := by intro i;funext a;unfold live;apply propext;omega
  edge2 := by intro i;funext a b;unfold live near;apply propext;omega

abbrev Site (w ph n : ℕ) := {x : Vtx w n // live ph x.1 x.2}
def edge {ph : ℕ} (x y : Site w ph n) :=
  near x.val.1.val y.val.1.val ∧ near x.val.2.val y.val.2.val

theorem exact_stair (w ph n : ℕ) : Exact (edge (w:=w) (ph:=ph) (n:=n)) (opt (stair w ph) n) := by
  have eq : edge (w:=w) (ph:=ph) (n:=n) =
      induced (T:=target (n:=n) (stair w ph)) (adj (stair w ph)) := by
    funext x y
    have u := x.property
    have v := y.property
    apply propext
    simp only [edge,near,induced,adj,stair]
    constructor
    · rintro ⟨a|a,b⟩
      · exact .inl ⟨a,u,a.symm ▸ v,b⟩
      · exact .inr ⟨a,v,a.symm ▸ u,b.symm⟩
    · rintro (⟨a,_,_,b⟩|⟨a,_,_,b⟩)
      · exact ⟨.inl a,b⟩
      · exact ⟨.inr a,b.symm⟩
  rw [eq]
  apply exact_opt
  rintro x y (⟨a,u,v,_⟩|⟨a,u,v,_⟩)
  · change live ph _ _ ∧ live ph _ _
    rw [a] at v;exact ⟨u,v⟩
  · change live ph _ _ ∧ live ph _ _
    rw [a] at v;exact ⟨v,u⟩

lemma prepend (w ph n : ℕ) : opt (stair w ph) (n+1) ≤ opt (stair w (ph+1)) n + w := by
  obtain ⟨D,s,e⟩ := witness (stair w (ph+1)) n
  let A : Distn w := fun i => if i=0 then fun _ => 1 else D (i-1)
  have c : cost A (n+1) = cost D n + w := by
    simp [cost,sum_range_succ',A]
  rw [← e,← c]
  apply least
  apply sound
  intro j hj a act
  cases j with
  | zero =>
    refine ⟨0,⟨rfl,rfl,by simp [legal]⟩,?_⟩
    intro i _ b
    cases i <;> simp [A,mark,unitAt]
    split <;> omega
  | succ j =>
    have ha : (stair w (ph+1)).active j a := by
      change live ph (j+1) a at act
      change live (ph+1) j a
      unfold live at *;rw [show ph+1+j=ph+(j+1) by omega];exact act
    obtain ⟨C,⟨l,r,g⟩,b⟩ := s j (by omega) a ha
    let P : Ports w := fun i => C (i-1)
    refine ⟨P,⟨l,r,?_⟩,?_⟩
    · intro i hi
      cases i with
      | zero => simp [P,l,legal]
      | succ i =>
        have t := g i (by omega)
        simpa [P,legal,stair,live,add_assoc,add_comm,add_left_comm] using t
    intro i hi
    cases i with
    | zero =>
      intro x; simp [P,l,A,mark,unitAt]
    | succ i => simpa [A,P,bal,mark,unitAt] using b i (by omega)

lemma repeatStep {f : ℕ → ℕ} {p q N : ℕ} (s : ∀ n ≥ N, f (n+p)=f n+q)
    (n : ℕ) (hn : N ≤ n) (k : ℕ) : f (n+p*k)=f n+q*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,Nat.mul_succ q,← add_assoc,s _ (by omega),ih,add_assoc]

lemma compareStep {f g : ℕ → ℕ} {p q r N M : ℕ}
    (u : ∀ n ≥ N, f (n+p)=f n+q) (v : ∀ n ≥ M, g (n+p)=g n+r)
    (w : ℕ) (c : ∀ n, f (n+1) ≤ g n+w) : q ≤ r := by
  let i := N+M
  let k := g i + w + 1
  have b := c (i+p*k)
  rw [show i+p*k+1=i+1+p*k by omega,repeatStep u _ (by unfold i;omega),
    repeatStep v _ (by unfold i;omega)] at b
  by_contra a
  have h := Nat.mul_le_mul_right k (show r+1 ≤ q by omega)
  rw [Nat.succ_mul] at h
  unfold k at *;omega

/-- A common period and a common increment for both orientations. -/
theorem staircase_periodicity (w : ℕ) :
    ∃ p q N : ℕ, 0 < p ∧ ∀ ph : Fin 2, ∀ n ≥ N,
      opt (stair w ph) (n+p) = opt (stair w ph) n + q := by
  obtain ⟨p,q,N,hp,a⟩ := universal (stair w 0)
  obtain ⟨s,r,M,hs,b⟩ := universal (stair w 1)
  have u (n) (hn : n ≥ N) := repeatStep a n hn s
  have v (n) (hn : n ≥ M) : opt (stair w 1) (n+p*s)=opt (stair w 1) n+r*p := by
    rw [Nat.mul_comm p s];exact repeatStep b n hn p
  have e : stair w 2 = stair w 0 := by
    unfold stair
    congr 1
    · funext i a;unfold live;apply propext;omega
    · funext i a b;unfold live near;apply propext;omega
  have same : q*s=r*p := le_antisymm (compareStep u v w (prepend w 0))
    (compareStep v u w (by intro i;simpa [e] using prepend w 1 i))
  refine ⟨p*s,q*s,N+M,Nat.mul_pos hp hs,?_⟩
  intro ph n hn
  rcases show ph.val=0 ∨ ph.val=1 by omega with l|l
  · rw [l];exact u n (by omega)
  · rw [l,same];exact v n (by omega)
#print axioms exact_stair
#print axioms staircase_periodicity
