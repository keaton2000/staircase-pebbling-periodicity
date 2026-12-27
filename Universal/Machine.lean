import Universal.Board
open Finset
namespace Strip
noncomputable section
variable {h n : ℕ} (G : Pattern h)

abbrev State (h : ℕ) := Fin 2 × Set (Port h) × Set (Set (Port h))
def phase (n : ℕ) : Fin 2 := ⟨n%2,by omega⟩
def advance (i : ℕ) (d b : Col h) (X : Set (Port h)) : Set (Port h) :=
  {R | legal G i R ∧ ∃ L ∈ X, bal d b L R}
def hist (D : Distn h) (B : Distn h) (n : ℕ) : Set (Port h) :=
  {R | ∃ C : Ports h, C 0=0 ∧ C n=R ∧
    ∀ i < n, legal G i (C (i+1)) ∧ bal (D i) (B i) (C i) (C (i+1))}
def st (D : Distn h) (n : ℕ) : State h :=
  (phase n,hist G D 0 n,{X | ∃ i < n, ∃ a, G.active i a ∧ X = hist G D (mark (i,a)) n})
def ok (s : State h) := ∀ X ∈ s.2.2, 0 ∈ X

lemma ok_iff (D : Distn h) : ok (st G D n) ↔ feasible G D n := by
  constructor
  · intro e j hj a ha
    obtain ⟨C,l,r,f⟩ := e _ (show hist G D (mark (j,a)) n ∈ (st G D n).2.2 from ⟨j,hj,a,ha,rfl⟩)
    exact ⟨C,⟨l,r,fun i h => (f i h).1⟩,fun i h => (f i h).2⟩
  · rintro f _ ⟨j,hj,a,ha,rfl⟩
    obtain ⟨C,⟨l,r,g⟩,b⟩ := f j hj a ha
    exact ⟨C,l,r,fun i h => ⟨g i h,b i h⟩⟩

lemma hist_ext {D D' B B' : Distn h} (d : ∀ i<n, D i=D' i)
    (b : ∀ i<n, B i=B' i) : hist G D B n = hist G D' B' n := by
  ext R
  simp only [hist,Set.mem_setOf_eq]
  apply exists_congr; intro C
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply forall_congr';intro i
  apply forall_congr';intro hi
  rw [d i hi,b i hi]

lemma hist_step (D B : Distn h) (n : ℕ) :
    hist G D B (n+1) = advance G n (D n) (B n) (hist G D B n) := by
  ext R
  constructor
  · rintro ⟨C,l,rfl,f⟩
    exact ⟨(f n (by omega)).1,C n,⟨C,l,rfl,fun i hi => f i (by omega)⟩,(f n (by omega)).2⟩
  · rintro ⟨g,L,⟨C,l,rfl,f⟩,b⟩
    refine ⟨fun i => if i=n+1 then R else C i,by simp [l],by simp,?_⟩
    intro i hi
    by_cases a : i=n
    · subst i;simpa using And.intro g b
    · simp [show i ≠ n+1 by omega,a,f i (by omega)]

lemma mod2 {A : Type} (f : ℕ → A) (hf : ∀ i, f (i+2)=f i) (i : ℕ) :
    f (phase i) = f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i<2
    · simp [phase,Nat.mod_eq_of_lt hi]
    · rw [show phase i = phase (i-2) by apply Fin.ext; simp [phase];omega,
        ih (i-2) (by omega),← hf (i-2),Nat.sub_add_cancel (by omega)]

def update (s : State h) (d : Col h) : State h :=
  let i := s.1.val
  (phase (i+1),advance G i d 0 s.2.1,
   {Y | (∃ X ∈ s.2.2, Y = advance G i d 0 X) ∨
        ∃ a, G.active i a ∧ Y = advance G i d (unitAt a) s.2.1})

lemma step (D : Distn h) (n : ℕ) : st G D (n+1) = update G (st G D n) (D n) := by
  have ph : phase ((phase n).val+1) = phase (n+1) := by apply Fin.ext;simp [phase]
  have adv : advance G (phase n) = advance G n := by
    unfold advance legal;rw [mod2 _ G.edge2]
  simp only [st,update,ph,adv,mod2 _ G.act2,hist_step,Pi.zero_apply,Prod.mk.injEq,true_and]
  ext Y
  simp only [Set.mem_setOf_eq]
  have early (i : ℕ) (a : Fin h) (hi : i<n) : mark (i,a) n = 0 := by
    funext b;simp [mark,unitAt,show n≠i by omega]
  have here (a : Fin h) : mark (n,a) n = unitAt a := by funext b;simp [mark,unitAt]
  have before (a : Fin h) : hist G D (mark (n,a)) n = hist G D 0 n :=
    hist_ext G (by intros;rfl) (by intro i hi;funext b;simp [mark,unitAt,show i≠n by omega])
  constructor
  · rintro ⟨i,hi,a,v,rfl⟩
    by_cases e : i=n
    · subst i; exact .inr ⟨a,v,by rw [here,before]⟩
    · exact .inl ⟨_,⟨i,by omega,a,v,rfl⟩,by rw [early i a (by omega)]⟩
  · rintro (⟨_,⟨i,hi,a,v,rfl⟩,rfl⟩|⟨a,v,rfl⟩)
    · exact ⟨i,by omega,a,v,by rw [early i a hi]⟩
    · exact ⟨n,by omega,a,v,by rw [here,before]⟩

def trans (s t : State h) (c : ℕ) :=
  ∃ d, t = update G s d ∧ c = ∑ a, d a
def start := st G 0 0

lemma st_ext {D D' : Distn h} (u : ∀ i<n, D i=D' i) :
    st G D n = st G D' n := by
  induction n with
  | zero =>
    simp [st,hist]
  | succ n ih =>
    rw [step,step,ih (fun i hi => u i (by omega)),u n (by omega)]

lemma run (D : Distn h) (n : ℕ) : Walk (trans G) (start G) (st G D n) n (cost D n) := by
  induction n with
  | zero =>
    rw [st_ext G (D':=0) (by intro i hi;omega)]
    simp only [cost,range_zero,sum_empty];exact .nil _
  | succ n ih =>
    have e : trans G (st G D n) (st G D (n+1)) (∑ a, D n a) := ⟨_,step G D n,rfl⟩
    have w := ih.join (Walk.cons e (.nil _))
    simpa [cost,sum_range_succ] using w

lemma readWalk {x y : State h} {c : ℕ} (w : Walk (trans G) x y n c)
    (D : Distn h) (k : ℕ) (e : x = st G D k) :
    ∃ A, y = st G A (k+n) ∧ cost A (k+n) = cost D k+c := by
  induction w generalizing D k with
  | nil => exact ⟨D,e,rfl⟩
  | @cons x y z n a c edge _ ih =>
    obtain ⟨d,rfl,rfl⟩ := edge
    let B := fun i => if i=k then d else D i
    have same (i) (hi : i<k) : D i = B i := by simp [B,show i≠k by omega]
    obtain ⟨A,u,v⟩ := ih B (k+1) (by rw [step,← st_ext G same,e];simp [B])
    have s : cost B (k+1) = cost D k + ∑ j, d j := by
      unfold cost; rw [sum_range_succ]
      congr 1
      · apply sum_congr rfl;intro i hi;rw [same i (mem_range.mp hi)]
      · simp [B]
    rw [show k+(n+1)=k+1+n by omega]
    exact ⟨A,u,by rw [v,s,add_assoc]⟩

lemma possible (n : ℕ) : ∃ k, ∃ D, win G n D ∧ cost D n=k :=
  ⟨_,fun _ _ => 1,fun _ _ => .here le_rfl,rfl⟩
open Classical in
def opt (n : ℕ) := Nat.find (possible G n)
lemma least (D : Distn h) (w : win G n D) : opt G n ≤ cost D n := by
  classical
  exact Nat.find_min' (possible G n) ⟨D,w,rfl⟩
lemma witness (n : ℕ) : ∃ D, feasible G D n ∧ cost D n = opt G n := by
  classical
  obtain ⟨D,w,e⟩ := Nat.find_spec (possible G n)
  refine ⟨D,complete G ⟨w,?_⟩,e⟩
  intro B s
  let A : Distn h := fun i a => if t : i<n then B (⟨i,t⟩,a) else 0
  have a : atV (n:=n) A = B := by funext x;simp [A,atV]
  rw [massCost,← a,massCost,e]
  exact least G A (by unfold win;rw [a];exact s)

lemma extend (n : ℕ) : opt G (n+1) ≤ opt G n + h := by
  obtain ⟨D,s,e⟩ := witness G n
  let A : Distn h := fun i => if i=n then fun _ => 1 else D i
  have c : cost A (n+1) = cost D n + h := by
    unfold cost;rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl; intro i hi;simp [A,ne_of_lt (mem_range.mp hi)]
    · simp [A]
  rw [← e,← c]
  apply least G
  apply sound G
  intro j hj a act
  by_cases eq : j=n
  · subst j
    refine ⟨0,⟨rfl,rfl,by simp [legal]⟩,?_⟩
    intro i _ b
    by_cases hi : i=n
    · subst i; simp [A,mark,unitAt];split <;> omega
    · simp [mark,unitAt,hi]
  obtain ⟨C,⟨l,r,g⟩,b⟩ := s j (by omega) a act
  let P : Ports h := fun i => if i ≤ n then C i else 0
  refine ⟨P,⟨by simp [P,l],by simp [P],?_⟩,?_⟩
  · intro i hi
    by_cases u : i=n
    · subst i;simp [P,legal]
    · simpa [P,show i+1 ≤ n by omega] using g i (by omega)
  intro i hi
  by_cases u : i=n
  · subst i
    intro x
    simp [P,r,A,mark,unitAt,Ne.symm eq]
  · simpa [P,A,u,show i≤n by omega,show i+1≤n by omega] using b i (by omega)

theorem universal : Periodic (opt G) := by
  classical
  apply walk_periodic (E:=trans G) (start G) ok _ _ _ h (extend G)
  · intro n
    obtain ⟨D,s,e⟩ := witness G n
    rw [← e]
    exact ⟨_,(ok_iff G D).mpr s,run G D n⟩
  intro n c y v w
  obtain ⟨A,rfl,b⟩ := readWalk G w 0 0 rfl
  simp [cost] at b
  simp only [Nat.zero_add] at v
  rw [← show cost A n = c from b]
  exact least G A (sound G ((ok_iff G A).mp v))
#print axioms universal
