import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorial.Basic
open Finset
namespace Strip
variable {Q : Type} {E : Q → Q → ℕ → Prop}

inductive Walk (E : Q → Q → ℕ → Prop) : Q → Q → ℕ → ℕ → Prop
| nil (x) : Walk E x x 0 0
| cons {x y z n a c} : E x y a → Walk E y z n c → Walk E x z (n+1) (a+c)

variable {x y z : Q} {n m c b : ℕ}
lemma Walk.join (u : Walk E x y n c) (v : Walk E y z m b) : Walk E x z (n+m) (c+b) := by
  induction u with
  | nil => simpa using v
  | cons a _ ih => rw [Nat.succ_add,add_assoc]; exact .cons a (ih v)

lemma Walk.split (u : Walk E x y n c) (i : ℕ) (hi : i ≤ n) :
    ∃ z a b, Walk E x z i a ∧ Walk E z y (n-i) b ∧ c=a+b := by
  induction u generalizing i with
  | nil => obtain rfl : i=0 := (by omega); exact ⟨_,_,_,.nil _,.nil _,rfl⟩
  | @cons x y z n a c e w ih =>
    cases i with
    | zero => exact ⟨_,0,_,.nil _, .cons e w,by omega⟩
    | succ i =>
      obtain ⟨q,d,f,j,k,h⟩ := ih i (by omega)
      exact ⟨_,_,_,.cons e j,by simpa using k,by omega⟩


lemma Walk.loop [DecidableEq Q] (u : Walk E x y n c) (s : Finset Q)
    (hn : s.card ≤ n) :
    (∃ p i a k d, p ∉ s ∧ Walk E x p i a ∧ Walk E p y k d ∧ i+k=n ∧ a+d=c ∧ i ≤ s.card) ∨
    ∃ p i a j b k d, Walk E x p i a ∧ Walk E p p j b ∧ Walk E p y k d ∧
      i+j+k=n ∧ a+b+d=c ∧ 0<j ∧ i+j ≤ s.card := by
  induction u generalizing s with
  | nil =>
    left
    rw [card_eq_zero.mp (by omega : s.card = 0)]
    exact ⟨_,_,_,_,_,by simp,.nil _,.nil _,rfl,rfl,by simp⟩
  | @cons x y z n a c e w ih =>
    by_cases hx : x ∈ s
    · have sz := card_erase_add_one hx
      rcases ih (s.erase x) (by omega) with ⟨p,i,b,k,d,h,l,r,t,v,m⟩|⟨p,i,b,j,f,k,d,l,u,r,t,v,g,m⟩
      · by_cases he : p=x
        · subst p; exact .inr ⟨_,_,_,_,_,_,_,.nil _,.cons e l,r,by omega,by omega,by omega,by omega⟩
        · exact .inl ⟨p,_,_,_,_,fun hp => h (mem_erase.mpr ⟨he,hp⟩),.cons e l,r,by omega,by omega,by omega⟩
      · exact .inr ⟨_,_,_,_,_,_,_,.cons e l,u,r,by omega,by omega,g,by omega⟩
    · exact .inl ⟨_,_,_,_,_,hx,.nil _,.cons e w,by omega,by omega,by omega⟩

def Swing (E : Q → Q → ℕ → Prop) (x y : Q) (n c l : ℕ) :=
  ∃ a b k, Walk E x y k a ∧ Walk E x y (n+l) b ∧ k+l=n ∧ a+b=c+c

lemma Walk.base (u : Walk E x y n c) : Swing E x y n c 0 :=
  ⟨_,_,_,u,u,rfl,rfl⟩

lemma combine {l r : ℕ} (u : Swing E x y n c l) (v : Swing E y z m b r) :
    Swing E x z (n+m) (c+b) (l+r) := by
  obtain ⟨a,d,i,h,k,t,f⟩ := u
  obtain ⟨a',d',i',h',k',t',f'⟩ := v
  exact ⟨_,d+d',_,h.join h',by rw [show n+m+(l+r)=n+l+(m+r) by omega];exact k.join k',by omega,by omega⟩

variable [Fintype Q]
lemma Walk.many (u : Walk E x y n c) (t : ℕ) (ht : t*Fintype.card Q ≤ n) :
    ∃ count : ℕ → ℕ, (∑ i ∈ range (Fintype.card Q+1),count i) = t ∧ count 0 = 0 ∧
      ∀ i k, k ≤ count i → Swing E x y n c (i*k) := by
  classical
  induction t generalizing x n c with
  | zero => exact ⟨fun _ => 0,by simp,rfl,fun i k hk => by change k ≤ 0 at hk; simpa [show k=0 by omega] using u.base⟩
  | succ t ih =>
    rw [Nat.succ_mul] at ht
    rcases u.loop univ (by rw [card_univ];omega) with ⟨p,_,_,_,_,h,_⟩|⟨p,i,a,j,b,k,d,l,mid,r,eq,ec,g,m⟩
    · exact False.elim (h (mem_univ p))
    rw [card_univ] at m
    obtain ⟨f,sum,z,prop⟩ := ih r (by omega)
    refine ⟨fun i => f i + if i=j then 1 else 0,?_,by simp [z,show 0≠j by omega],?_⟩
    · simp [sum_add_distrib,sum,show j < Fintype.card Q+1 by omega]
    intro s v hv
    rw [← eq,← ec]
    by_cases sm : v ≤ f s
    · simpa using combine (l.join mid).base (prop s v sm)
    change v ≤ f s + (if s=j then 1 else 0) at hv
    split at hv <;> try omega
    subst s
    have w : Swing E p p j b j := ⟨_,_,_,.nil _,mid.join mid,by omega,by omega⟩
    rw [show j*v = 0+j+j*(v-1) by nth_rw 1 [show v=(v-1)+1 by omega]; simp [one_mul,mul_one,mul_add,add_comm]]
    exact combine (combine l.base w) (prop j _ (by omega))

lemma pump (u : Walk E x y n c)
    (hn : ((Fintype.card Q+1)*(Fintype.card Q).factorial+1)*Fintype.card Q ≤ n) :
    Swing E x y n c (Fintype.card Q).factorial := by
  let m := Fintype.card Q
  obtain ⟨f,s,z,p⟩ := u.many _ hn
  have a : ∃ i ∈ range (m+1), m.factorial < f i := by
    by_contra h
    have b : ∑ i ∈ range (m+1), f i ≤ ∑ _i ∈ range (m+1), m.factorial :=
      sum_le_sum fun i hi => Nat.le_of_not_lt (fun h' => h ⟨i,hi,h'⟩)
    simp only [sum_const,card_range,Nat.cast_id, nsmul_eq_mul] at b
    unfold m at b; omega
  obtain ⟨i,hi,v⟩ := a
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro e; subst i;omega)
  obtain ⟨k,hk⟩ := Nat.dvd_factorial ip (Nat.le_of_lt_succ (mem_range.mp hi))
  change Swing _ _ _ _ _ m.factorial
  rw [hk]
  exact p _ _ (le_trans (Nat.le_mul_of_pos_left k ip) (hk ▸ v.le))

def Periodic (f : ℕ → ℕ) := ∃ p q N : ℕ, 0 < p ∧ ∀ n ≥ N, f (n+p) = f n + q

lemma concave {f : ℕ → ℕ} {p N C : ℕ} (hp : 0 < p)
    (hc : ∀ n ≥ N, f (n+p+p)+f n ≤ f (n+p)+f (n+p))
    (ext : ∀ n, f (n+1) ≤ f n+C) : Periodic f := by
  classical
  have iter (n : ℕ) (hn : N ≤ n) (k : ℕ) :
      f (n+p*k)+k*f n ≤ f n+k*f (n+p) ∧
      f (n+p*k+p)+f n ≤ f (n+p*k)+f (n+p) := by
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
      rw [Nat.mul_succ p k,← add_assoc n,Nat.succ_mul,Nat.succ_mul]
      have := hc (n+p*k) (by omega)
      omega
  have mono (n) (hn : N ≤ n) : f n ≤ f (n+p) := by
    have h := (iter n hn (f n+1)).1
    by_contra hl
    change ¬ f n ≤ f (n+p) at hl
    have a := Nat.mul_le_mul_left (f n+1) (show f (n+p)+1 ≤ f n by omega)
    rw [Nat.mul_succ] at a; omega
  have ex : ∃ d, ∃ n ≥ N, f (n+p) = f n + d := ⟨_,N,le_rfl,(Nat.add_sub_of_le (mono N le_rfl)).symm⟩
  let d := Nat.find ex
  obtain ⟨a,ha,eq⟩ : ∃ a ≥ N, f (a+p) = f a + d := Nat.find_spec ex
  have low (n) (hn : N ≤ n) : f n+d ≤ f (n+p) := by
    have u : d ≤ f (n+p)-f n := Nat.find_min' ex ⟨n,hn,(Nat.add_sub_of_le (mono n hn)).symm⟩
    have := mono n hn; omega
  have upper (n i) : f (n+i) ≤ f n+i*C := by
    induction i with
    | zero => simp
    | succ i ih => rw [← add_assoc,Nat.succ_mul]; have := ext (n+i);omega
  let K := f a+p*C+1
  refine ⟨p,d,a+p*K,hp,?_⟩
  intro n hn
  apply le_antisymm _ (low n (by omega))
  let k := (n-a)/p
  let r := (n-a)%p
  have repr : n = a+r+p*k := by have := Nat.mod_add_div (n-a) p; unfold k r; omega
  have hr : r < p := Nat.mod_lt _ hp
  have hk : K ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm];omega)
  by_contra bad
  have strong (j : ℕ) (hj : j ≤ k) : f (a+r)+j*(d+1) ≤ f (a+r+p*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (iter (a+r+p*j) (by omega) (k-j)).2
      rw [show a+r+p*j+p*(k-j) = n by rw [add_assoc,← Nat.mul_add,Nat.add_sub_of_le (by omega : j ≤ k)];exact repr.symm] at h
      rw [Nat.mul_succ p j,← add_assoc (a+r),Nat.succ_mul]
      have := ih (by omega);omega
  have u := upper (a+p*k) r
  rw [show a+p*k+r = n by omega] at u
  have t := (iter a ha k).1
  rw [eq,Nat.mul_add] at t
  have v := strong k le_rfl
  rw [← repr,Nat.mul_succ] at v
  have := Nat.mul_le_mul_right C hr.le
  unfold K at hk;omega

theorem walk_periodic (start : Q) (accept : Q → Prop) (f : ℕ → ℕ)
    (opt : ∀ n, ∃ y, accept y ∧ Walk E start y n (f n))
    (min : ∀ n c y, accept y → Walk E start y n c → f n ≤ c)
    (C : ℕ) (ext : ∀ n, f (n+1) ≤ f n+C) : Periodic f := by
  let m := Fintype.card Q
  let p := m.factorial
  apply concave (p:=p) (N:=((m+1)*p+1)*m) (Nat.factorial_pos _) _ ext
  intro n hn
  obtain ⟨y,a,w⟩ := opt (n+p)
  obtain ⟨l,r,k,u,v,t,h⟩ := pump w (le_trans hn (Nat.le_add_right _ _))
  change k+p=n+p at t
  have e : k=n := by omega
  subst k
  have i := min _ _ _ a u
  have j : f (n+p+p) ≤ r := min _ _ _ a v
  omega
#print axioms walk_periodic
