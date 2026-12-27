import Universal.Concentration
import Universal.Pump
namespace Strip
open Finset
noncomputable section

variable {h n : ℕ}
abbrev Vtx (h n : ℕ) := Fin n × Fin h
abbrev Col (h : ℕ) := Fin h → ℕ
abbrev Distn (h : ℕ) := ℕ → Col h
def atV (D : Distn h) (x : Vtx h n) := D x.1 x.2
def cost (D : Distn h) (n : ℕ) := ∑ i ∈ range n, ∑ a, D i a
structure Pattern (h : ℕ) where
  active : ℕ → Fin h → Prop
  link : ℕ → Fin h → Fin h → Prop
  act2 : ∀ i, active (i+2) = active i
  edge2 : ∀ i, link (i+2) = link i

variable (G : Pattern h)
def adj (x y : Vtx h n) :=
  (x.1.val+1=y.1.val ∧ G.link x.1 x.2 y.2) ∨
  (y.1.val+1=x.1.val ∧ G.link y.1 y.2 x.2)
def target (x : Vtx h n) := G.active x.1 x.2
def idx (x : Vtx h n) := x.1.val
def win (n : ℕ) (D : Distn h) := Solves (target (n:=n) G) (adj G) (atV D)
lemma adjLocal : Local (adj (n:=n) G) idx := by
  rintro x y e; unfold adj at e; unfold idx; omega
lemma adjDiff {x y : Vtx h n} (e : adj G x y) : idx x ≠ idx y := by
  unfold adj at e; unfold idx; omega
lemma massCost (D : Distn h) : mass (V:=Vtx h n) (atV D) = cost D n := by
  unfold mass cost atV
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]

lemma oneIndex (n k : ℕ) :
    (∑ i : Fin n, if i.val=k then (1:ℝ) else 0) ≤ 1 := by
  by_cases b : k<n
  · rw [sum_eq_single (⟨k,b⟩ : Fin n)]
    · simp
    · intro i _ ne; exact if_neg (fun e => ne (Fin.ext e))
    · simp
  · simp [show ∀ i : Fin n, i.val ≠ k from fun i => by omega]

def limit (h : ℕ) := 54*(h+1)^2
lemma colBound {D : Distn h} (o : Optimal (target (n:=n) G) (adj G) (atV D))
    (j : Fin n) : ∑ a, D j a ≤ limit h := by
  let d := fun x : Vtx h n => x.1.val-j.val+(j.val-x.1.val)
  have localD : Local (adj G) d := by
    intro x y e; have a := adjLocal G e; unfold d; unfold idx at a;omega
  have eq (r) : shell d r =
      (∑ i : Fin n, if i.val-j.val+(j.val-i.val)=r then (1:ℝ) else 0)*h := by
    unfold shell d
    rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl; intros
    split <;> rename_i u <;> simp [u]
  have zero : shell d 0 ≤ ↑(h+1 : ℕ) := by
    rw [eq]
    simp only [show ∀ i : Fin n, (i.val-j.val+(j.val-i.val)=0) = (i.val=j.val) by
      intro i; apply propext;omega]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (oneIndex n j) (by positivity : (0:ℝ) ≤ h)]
  have side (r) : shell d (r+1) ≤ 2*↑(h+1 : ℕ) := by
    rw [eq]
    have a : (∑ i : Fin n, if i.val-j.val+(j.val-i.val)=r+1 then (1:ℝ) else 0) ≤ 1+1 := by
      apply le_trans _ (add_le_add (oneIndex n (j.val-(r+1))) (oneIndex n (j.val+r+1)))
      rw [← sum_add_distrib]
      apply sum_le_sum; intro i _
      split_ifs <;> first | norm_num; done | omega
    push_cast;linarith [mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ h)]
  have b := concentration localD o _ (by omega : 1 ≤ h+1) zero side
  have id : ball d (atV D) 0 = ((∑ a, D j a : ℕ):ℝ) := by
    unfold ball d atV
    rw [Fintype.sum_prod_type,sum_eq_single j]
    · simp
    · intro i _ ne
      simp [show ¬ i.val-j.val+(j.val-i.val) ≤ 0 by have : i.val ≠ j.val := fun e => ne (Fin.ext e); omega]
    · simp
  rw [id] at b
  unfold limit
  exact_mod_cast b

def cap (h : ℕ) := 5*limit h
lemma potBound {D : Distn h} (o : Optimal (target (n:=n) G) (adj G) (atV D))
    (k : ℕ) : pot (V:=Vtx h n) idx (atV D) k ≤ cap h := by
  unfold pot atV idx cap
  rw [Fintype.sum_prod_type]
  have a : ∑ i : Fin n, K i.val k ≤ 5 := by
    have t := kernel 1 (by norm_num) le_rfl n k
    have e (i) : K i k = K k i := by unfold K;rw [add_comm]
    rw [Fin.sum_univ_eq_sum_range (fun i => K i k)]
    simp only [one_pow,one_mul] at t
    simp only [e]
    linarith [show 0 ≤ (1/2:ℝ)^k by positivity]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ limit h))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sum_mul,mul_comm (K _ _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast colBound G o i) (by unfold K; positivity)

abbrev Mat (h : ℕ) := Fin h → Fin h → Fin (cap h+1)
abbrev Port (h : ℕ) := Mat h × Mat h
abbrev Ports (h : ℕ) := ℕ → Port h
def legal (i : ℕ) (R : Port h) :=
  ∀ a b, ((R.1 a b).val ≠ 0 ∨ (R.2 b a).val ≠ 0) → G.link i a b
def good (n : ℕ) (C : Ports h) :=
  C 0 = 0 ∧ C n = 0 ∧ ∀ i < n, legal G i (C (i+1))
def left (C : Ports h) (i : ℕ) (a b : Fin h) := ((C i).2 a b).val
def right (C : Ports h) (i : ℕ) (a b : Fin h) := ((C i).1 a b).val
def unpack (C : Ports h) (x y : Vtx h n) :=
  (if y.1.val+1=x.1.val then left C x.1 x.2 y.2 else 0) +
  (if x.1.val+1=y.1.val then right C y.1 x.2 y.2 else 0)
lemma valid {C : Ports h} (a : good G n C) (x y : Vtx h n)
    (u : unpack C x y ≠ 0) : adj G x y := by
  unfold unpack left right at u
  unfold adj
  split at u <;> rename_i l <;> split at u <;> rename_i r
  · omega
  · exact .inr ⟨l,a.2.2 _ y.1.isLt _ _ (.inr (by rw [l];omega))⟩
  · exact .inl ⟨r,a.2.2 _ x.1.isLt _ _ (.inl (by rw [r];omega))⟩
  · omega

lemma nearSum (i : Fin n) (A B : ℕ → ℕ) (l : A 0=0) (r : B n=0) :
    (∑ j : Fin n, ((if j.val+1=i.val then A i else 0) +
      (if i.val+1=j.val then B j else 0))) = A i + B (i.val+1) := by
  rw [sum_add_distrib]
  congr 1
  · by_cases a : i.val = 0
    · simp [a,l]
    rw [sum_eq_single (⟨i.val-1,by omega⟩ : Fin n)]
    · rw [if_pos (by simp;omega)]
    · intro j _ ne; exact if_neg (fun e => ne (Fin.ext (by simp;omega)))
    · simp
  · by_cases b : i.val+1=n
    · simp [show ∀ j : Fin n, i.val+1 ≠ j.val from fun j => by omega,b,r,
        show ∀ j : Fin n, n ≠ j.val from fun j => by omega]
    rw [sum_eq_single (⟨i.val+1,by omega⟩ : Fin n)]
    · simp
    · intro j _ ne; exact if_neg (fun e => ne (Fin.ext e.symm))
    · simp

def bal (D : Col h) (demand : Col h) (L R : Port h) :=
  ∀ a, demand a + 2*(∑ b, ((L.2 a b).val + (R.1 a b).val)) ≤
      D a + ∑ b, ((L.1 b a).val + (R.2 b a).val)
lemma equiv {C : Ports h} (g : good G n C) (D : Distn h) (t : Vtx h n) :
    Flow (adj G) (atV D) t (unpack C) ↔
    ∀ i : Fin n, bal (D i) (fun a => unitAt t (i,a)) (C i) (C (i.val+1)) := by
  have out (i : Fin n) (a : Fin h) : ∑ y : Vtx h n, unpack C (i,a) y =
      ∑ b, (((C i).2 a b).val + ((C (i.val+1)).1 a b).val) := by
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl; intro b _
    exact nearSum i (fun j => left C j a b) (fun j => right C j a b)
      (by simp [left,g.1]) (by simp [right,g.2.1])
  have inp (i : Fin n) (a : Fin h) : ∑ y : Vtx h n, unpack C y (i,a) =
      ∑ b, (((C i).1 b a).val + ((C (i.val+1)).2 b a).val) := by
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl; intro b _
    simp only [unpack,add_comm (if i.val+1=_ then _ else _)]
    exact nearSum i (fun j => right C j b a) (fun j => left C j b a)
      (by simp [right,g.1]) (by simp [left,g.2.1])
  simp only [Flow,valid G g,implies_true,true_and,Prod.forall,inp,out,atV,bal]
  exact and_iff_right (fun _ _ _ _ => valid G g _ _)

lemma pack (F : Vtx h n → Vtx h n → ℕ)
    (e : ∀ x y, F x y ≠ 0 → adj G x y) (b : ∀ x y, F x y ≤ cap h) :
    ∃ C, good G n C ∧ unpack (n:=n) C = F := by
  let f (x y) : Fin (cap h+1) := ⟨F x y,Nat.lt_succ_of_le (b x y)⟩
  let C : Ports h := fun i => if u : 0<i ∧ i<n then
    (fun a b => f (⟨i-1,by omega⟩,a) (⟨i,u.2⟩,b),
     fun a b => f (⟨i,u.2⟩,a) (⟨i-1,by omega⟩,b)) else 0
  refine ⟨C,⟨by simp [C],by simp [C],?_⟩,?_⟩
  · intro i hi a b v
    by_cases u : i+1<n
    · simp only [C,dif_pos (show 0<i+1 ∧ i+1<n from ⟨by omega,u⟩),f,Nat.add_sub_cancel] at v
      rcases v with v|v
      · simpa [adj, show i+1+1 ≠ i by omega] using e _ _ v
      · simpa [adj, show i+1+1 ≠ i by omega] using e _ _ v
    · simp [C,u] at v
  · funext ⟨i,a⟩ ⟨j,b⟩
    simp only [unpack,left,right]
    split <;> rename_i l <;> split <;> rename_i r
    · omega
    · simp only [C,dif_pos (show 0<i.val ∧ i.val<n from ⟨by omega,i.isLt⟩),f,add_zero]
      congr 2;exact Fin.ext (by simp;omega)
    · simp only [C,dif_pos (show 0<j.val ∧ j.val<n from ⟨by omega,j.isLt⟩),f,zero_add]
      congr 2;exact Fin.ext (by simp;omega)
    · by_contra bad
      have u := e (i,a) (j,b) (Ne.symm bad)
      simp [adj,l,r] at u

def mark (t : ℕ × Fin h) (i : ℕ) : Col h := fun a => unitAt t (i,a)
def feasible (D : Distn h) (n : ℕ) :=
  ∀ j < n, ∀ a, G.active j a → ∃ C, good G n C ∧
    ∀ i < n, bal (D i) (mark (j,a) i) (C i) (C (i+1))
lemma marks (i j : Fin n) (a : Fin h) :
    (fun b => unitAt ((j,a) : Vtx h n) (i,b)) = mark (j.val,a) i := by
  funext b; simp [mark,unitAt,Fin.ext_iff]
lemma sound {D : Distn h} (s : feasible G D n) : win G n D := by
  rintro ⟨j,a⟩ v
  obtain ⟨C,g,k⟩ := s j j.isLt a v
  apply realize (fun x e => adjDiff G e rfl) (unpack C)
  apply (equiv G g D (j,a)).mpr
  intro i; rw [marks];exact k i i.isLt
lemma complete {D : Distn h} (o : Optimal (target (n:=n) G) (adj G) (atV D)) :
    feasible G D n := by
  intro j hj a ha
  let t : Vtx h n := (⟨j,hj⟩,a)
  obtain ⟨F,⟨e,p⟩,b⟩ := certify (o.1 t ha) idx (adjLocal G) (fun _ _ => adjDiff G)
  have bound (x y) : F x y ≤ cap h := by
    have v := (b x y).trans (potBound G o (idx x))
    exact_mod_cast (show (F x y:ℝ) ≤ cap h by linarith [show 0 ≤ (F x y:ℝ) by positivity])
  obtain ⟨C,g,rfl⟩ := pack G F e bound
  refine ⟨C,g,?_⟩
  intro i hi
  have l := (equiv G g D t).mp ⟨e,p⟩ ⟨i,hi⟩
  unfold t at l
  rw [marks] at l; exact l
