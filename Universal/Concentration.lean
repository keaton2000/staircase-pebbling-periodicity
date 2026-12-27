import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
noncomputable section
namespace Strip
set_option maxHeartbeats 800000
def K (d r : ℕ) : ℝ := (1/2:ℝ) ^ (d-r+(r-d))

lemma kernel (q : ℝ) (lo : 3/4 ≤ q) (hi : q ≤ 1) (n d : ℕ) :
    ∑ r ∈ range n, q^r * K d r ≤ 5*q^d - 2*(1/2:ℝ)^d := by
  have qp : 0 ≤ q := by linarith
  induction n generalizing d with
  | zero =>
    have a := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num) (show 1/2 ≤ q by linarith) d
    simp only [range_zero,sum_empty]
    linarith [show 0 ≤ q^d by positivity]
  | succ n ih =>
    rw [sum_range_succ']
    cases d with
    | zero =>
      have e : (∑ r ∈ range n, q^(r+1) * K 0 (r+1)) =
          q/2 * ∑ r ∈ range n, q^r * K 0 r := by
        rw [mul_sum]
        apply sum_congr rfl
        intros; simp [K,pow_succ]; ring
      rw [e]
      specialize ih 0
      simp [K] at ih ⊢
      nlinarith
    | succ d =>
      have e : (∑ r ∈ range n, q^(r+1) * K (d+1) (r+1)) =
          q * ∑ r ∈ range n, q^r * K d r := by
        rw [mul_sum]
        apply sum_congr rfl
        intros; simp [K,pow_succ]; ring
      rw [e]
      have b := mul_le_mul_of_nonneg_left (ih d) qp
      simp only [K,Nat.sub_zero,Nat.zero_sub,Nat.add_zero,pow_zero,one_mul,pow_succ] at b ⊢
      nlinarith [mul_le_mul_of_nonneg_right lo (show 0 ≤ (1/2:ℝ)^d by positivity)]

lemma discount (q : ℝ) (n d : ℕ) (hd : d ≤ n) :
    (1-q)*(∑ r ∈ range n, q^r * (if d ≤ r then (1:ℝ) else 0)) + q^n = q^d := by
  induction n with
  | zero => simp [show d=0 by omega]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : d ≤ n
    · rw [if_pos h,pow_succ]; linarith [ih h]
    · rw [sum_eq_zero (fun r hr => by rw [if_neg (show ¬d ≤ r by have := mem_range.mp hr; omega),mul_zero]),if_neg h]
      simp [show d=n+1 by omega]

lemma sizeCost (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (n : ℕ) :
    (1-q)*((1-q)*(∑ r ∈ range n, q^r * (2*(r:ℝ)+1)) + q^n*(2*(n:ℝ)+1)) ≤ 2 := by
  suffices h : (1-q)*((1-q)*(∑ r ∈ range n, q^r * (2*(r:ℝ)+1)) + q^n*(2*(n:ℝ)+1)) =
      1+q-2*q^(n+1) by rw [h]; linarith [show 0 ≤ q^(n+1) by positivity]
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, pow_succ q (n+1), pow_succ q n]
    push_cast
    rw [pow_succ] at ih
    linarith

variable {V : Type} [Fintype V]
def mass (D : V → ℕ) := ∑ x, D x
def pot (d : V → ℕ) (D : V → ℕ) (r : ℕ) : ℝ := ∑ x, (D x:ℝ) * K (d x) r
def ball (d : V → ℕ) (D : V → ℕ) (r : ℕ) : ℝ :=
  ∑ x, (D x:ℝ) * (if d x ≤ r then (1:ℝ) else 0)
lemma analytic (d : V → ℕ) (D : V → ℕ) (h : ℝ) (hp : 1 ≤ h)
    (n : ℕ) (hn : ∀ x, d x ≤ n)
    (endB : ball d D n ≤ h * (2*(n:ℝ)+1))
    (cut : ∀ r, ball d D r ≤ h * (2*(r:ℝ)+1) + (4/3)*h*pot d D r)
    : ball d D 0 ≤ 54*h^2 := by
  let q := 1 - 1/(12*h)
  have hl : 3/4 ≤ q := by
    have : 1/(12*h) ≤ 1/4 := (div_le_iff₀ (by linarith : 0 < 12*h)).mpr (by linarith)
    unfold q; linarith
  have hq : 0 ≤ q := le_trans (by norm_num) hl
  have hu : q ≤ 1 := sub_le_self _ (by have : 0 < h := (by linarith); positivity)
  have he : (1-q)*h = 1/12 := by
    have hh : h ≠ 0 := by linarith
    unfold q; field_simp; ring
  let S := ∑ x, (D x:ℝ)*q^(d x)
  have sd : ball d D 0 ≤ S := by
    apply sum_le_sum; intro x _
    by_cases a : d x = 0
    · simp [a]
    · simp [a]; positivity
  have sb : (1-q)*(∑ r ∈ range n, q^r * ball d D r) + q^n*ball d D n = S := by
    unfold ball S
    simp only [mul_sum]
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← discount q n (d x) (hn x), if_pos (hn x),mul_add,mul_sum]
    congr 1
    · rw [mul_sum]; apply sum_congr rfl; intros; ring
    · ring
  have sp : (∑ r ∈ range n, q^r * pot d D r) ≤ 5*S := by
    unfold pot S
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    have a := kernel q hl hu n (d x)
    have b : (∑ r ∈ range n, q^r * K (d x) r) ≤ 5*q^(d x) := by
      linarith [show 0 ≤ (1/2:ℝ)^(d x) by positivity]
    have c := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ D x by positivity)
    rw [mul_sum] at c
    simpa only [mul_left_comm,mul_assoc,mul_comm] using c
  let A := ∑ r ∈ range n, q^r * (2*(r:ℝ)+1)
  have b : (∑ r ∈ range n, q^r * ball d D r) ≤ h*A + (4/3)*h*(5*S) := by
    apply le_trans _ (add_le_add (le_refl (h*A)) (mul_le_mul_of_nonneg_left sp (by linarith : 0 ≤ 4/3*h)))
    unfold A
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro r _
    linarith [mul_le_mul_of_nonneg_left (cut r) (show 0 ≤ q^r by positivity)]
  have c := add_le_add (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left endB (show 0 ≤ q^n by positivity))
  rw [sb] at c
  have e := sizeCost q hq hu n
  change (1-q)*((1-q)*A + q^n*(2*(n:ℝ)+1)) ≤ 2 at e
  let T := (1-q)*A + q^n*(2*(n:ℝ)+1)
  have f : T ≤ 24*h := by
    change (1-q)*T ≤ 2 at e
    have u : (1-q)*h*T = (1:ℝ)/12*T := by rw [he]
    have z := mul_le_mul_of_nonneg_right e (show 0 ≤ h by linarith)
    rw [mul_right_comm, u] at z
    generalize T = tt at z ⊢
    linarith only [z]
  change (1-q)*(h*A + 4/3*h*(5*S)) + q^n*(h*(2*(n:ℝ)+1)) ≥ S at c
  unfold T at f
  have u : (1-q)*h*S = (1:ℝ)/12*S := by rw [he]
  have z := mul_le_mul_of_nonneg_left f (show 0 ≤ h by linarith)
  have zz : S ≤ h*((1-q)*A + q^n*(2*(n:ℝ)+1)) + (20/3)*((1-q)*h*S) := c.trans_eq (by ring)
  rw [u] at zz
  generalize S = ss at sd zz
  generalize h*((1-q)*A + q^n*(2*(n:ℝ)+1)) = tt at z zz
  linarith only [zz,sd,z]

variable {E : V → V → Prop} {D : V → ℕ} {d : V → ℕ}
open Classical in
def unitAt (x : V) (z : V) : ℕ := if z = x then 1 else 0
inductive Reach (E : V → V → Prop) (t : V) : (V → ℕ) → Prop
| here {D} : 1 ≤ D t → Reach E t D
| move {D B : V → ℕ} {x y : V} : E x y → x ≠ y →
    (∀ z, B z + 2*unitAt x z = D z + unitAt y z) → Reach E t B → Reach E t D

def Solves (T : V → Prop) (E : V → V → Prop) (D : V → ℕ) := ∀ t, T t → Reach E t D
def Optimal (T : V → Prop) (E : V → V → Prop) (D : V → ℕ) :=
  Solves T E D ∧ ∀ B, Solves T E B → mass D ≤ mass B

lemma stepPot {B : V → ℕ} {x y : V} (r : ℕ)
    (m : ∀ z, B z + 2*unitAt x z = D z + unitAt y z) :
    pot d B r + 2*K (d x) r = pot d D r + K (d y) r := by
  classical
  have a (x : V) : ∑ z, (unitAt x z:ℝ)*K (d z) r = K (d x) r := by
    simp [unitAt,ite_mul]
  unfold pot
  rw [← a x,← a y,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have u : (B z:ℝ) + 2*unitAt x z = D z + (unitAt y z:ℝ) := by exact_mod_cast m z
  rw [← mul_assoc,← add_mul,← add_mul,u]

def Local (E : V → V → Prop) (d : V → ℕ) :=
  ∀ ⦃x y⦄, E x y → d x ≤ d y + 1 ∧ d y ≤ d x + 1
lemma lip {a b : ℕ} (h : a ≤ b+1 ∧ b ≤ a+1) (r : ℕ) :
    K b r ≤ 2*K a r := by
  unfold K
  have l := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)
    (show a-r+(r-a) ≤ b-r+(r-b)+1 by omega)
  rw [pow_succ] at l
  linarith
def budget (d : V → ℕ) (D : V → ℕ) (r : ℕ) := ⌊2/3 * pot d D r⌋₊
lemma potpos (d : V → ℕ) (D : V → ℕ) (r : ℕ) : 0 ≤ pot d D r :=
  sum_nonneg fun _ _ => by unfold K; positivity

def reserve (d : V → ℕ) (D : V → ℕ) (r : ℕ) (z : V) :=
  if d z = r+1 then budget d D r else 0

lemma restrict {t : V} (g : Local E d) (r : ℕ) (ht : r < d t)
    (sol : Reach E t D) (A : V → ℕ)
    (ha : ∀ z, r < d z → D z + reserve d D r z ≤ A z) :
    Reach (fun x y => E x y ∧ r < d x ∧ r < d y) t A := by
  classical
  induction sol generalizing A with
  | here h => exact .here (by have := ha t ht; omega)
  | @move D B x y edge ne m _ ih =>
    have e := g edge
    have p := stepPot (d:=d) r m
    have b : budget d B r ≤ budget d D r :=
      Nat.floor_mono (by linarith [lip e r] : (2/3:ℝ)*pot d B r ≤ 2/3*pot d D r)
    have l (z : V) : reserve d B r z ≤ reserve d D r z := by
      unfold reserve; split <;> omega
    by_cases both : r < d x ∧ r < d y
    · have xx := m x
      simp [unitAt,ne] at xx
      have ax := ha x both.1
      let A' := fun z => A z + unitAt y z - 2*unitAt x z
      have eq (z) : A' z + 2*unitAt x z = A z + unitAt y z := by
        unfold A'
        apply Nat.sub_add_cancel
        by_cases h : z = x
        · subst z; simp [unitAt]; omega
        · simp [unitAt,h]
      apply Reach.move ⟨edge,both⟩ ne eq
      apply ih
      intro z hz
      have := m z
      have := eq z
      have := ha z hz
      have := l z
      omega
    apply ih
    intro z hz
    have az := ha z hz
    have mz := m z
    have lz := l z
    by_cases zy : z = y
    · subst z
      have ex : d x = r := by omega
      have ey : d y = r+1 := by omega
      have drop : budget d B r + 1 ≤ budget d D r := by
        apply Nat.le_floor
        push_cast
        have f : (budget d B r:ℝ) ≤ 2/3*pot d B r :=
          Nat.floor_le (by linarith [potpos d B r])
        simp [ex,ey,K] at p
        linarith
      simp [reserve,ey,unitAt] at az mz ⊢
      omega
    · simp [unitAt,zy] at mz; omega

omit [Fintype V] in
lemma weaken {t : V} {G : V → V → Prop} (h : Reach G t D)
    (incl : ∀ x y, G x y → E x y) : Reach E t D := by
  induction h with
  | here a => exact .here a
  | move e ne m _ ih => exact .move (incl _ _ e) ne m ih

def size (d : V → ℕ) (r : ℕ) := ∑ z, if d z ≤ r then (1:ℝ) else 0
def shell (d : V → ℕ) (r : ℕ) := ∑ z, if d z = r then (1:ℝ) else 0

variable {T : V → Prop}
lemma cutBound (g : Local E d) (o : Optimal T E D) (r : ℕ) :
    ball d D r ≤ size d r + shell d (r+1) * budget d D r := by
  let A := fun z => if d z ≤ r then 1 else D z + reserve d D r z
  have s : Solves T E A := by
    intro t ht
    by_cases h : d t ≤ r
    · exact .here (by simp [A,h])
    · exact weaken (restrict g r (by omega : r < d t) (o.1 t ht) A
        (by intro z hz; simp [A,not_le.mpr hz])) (fun _ _ e => e.1)
  have m : (mass D:ℝ) ≤ mass A := by exact_mod_cast o.2 A s
  have eq : (mass A:ℝ) + ball d D r =
      (mass D:ℝ) + (size d r + shell d (r+1) * budget d D r) := by
    unfold mass size shell ball
    rw [Nat.cast_sum,Nat.cast_sum,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : d z ≤ r
    · simp [A,h,show d z ≠ r+1 by omega,add_comm]
    · simp [A,h,reserve]
  linarith

theorem concentration (g : Local E d) (o : Optimal T E D) (h : ℕ) (hp : 1 ≤ h)
    (center : shell d 0 ≤ h) (sides : ∀ r, shell d (r+1) ≤ 2*h) :
    ball d D 0 ≤ 54*(h:ℝ)^2 := by
  have sz (r : ℕ) : size d r ≤ (h:ℝ)*(2*r+1) := by
    induction r with
    | zero => simpa [size,shell] using center
    | succ r ih =>
      have eq : size d (r+1) = size d r + shell d (r+1) := by
        unfold size shell
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro z _
        split_ifs <;> first | norm_num;done | omega
      rw [eq]; push_cast; linarith [sides r]
  let n := ∑ z, d z
  have hn (z) : d z ≤ n := single_le_sum (fun i _ => Nat.zero_le (d i)) (mem_univ z)
  have last : ball d D n ≤ (h:ℝ)*(2*n+1) := by
    have z : shell d (n+1) = 0 := sum_eq_zero (by
      intro i _; rw [if_neg (show d i ≠ n+1 by have := hn i; omega)])
    have a := cutBound g o n
    rw [z,zero_mul,add_zero] at a
    exact a.trans (sz n)
  have bound (r) : ball d D r ≤ (h:ℝ)*(2*r+1) + 4/3*h*pot d D r := by
    have a : (budget d D r:ℝ) ≤ 2/3*pot d D r :=
      Nat.floor_le (by linarith [potpos d D r])
    have b := mul_le_mul (sides r) a (by positivity) (by positivity)
    linarith [cutBound g o r,sz r]
  exact analytic d D h (by exact_mod_cast hp) n hn last bound
#print axioms concentration

def Flow (E : V → V → Prop) (D : V → ℕ) (t : V) (F : V → V → ℕ) :=
  (∀ x y, F x y ≠ 0 → E x y) ∧
  ∀ z, unitAt t z + 2*(∑ y, F z y) ≤ D z + ∑ x, F x z

lemma certify {t : V} (a : Reach E t D) (col : V → ℕ) (g : Local E col) (diff : ∀ ⦃x y⦄, E x y → col x ≠ col y) :
    ∃ F, Flow E D t F ∧ ∀ x y, (F x y:ℝ)* (3/2) ≤ pot col D (col x) := by
  classical
  induction a with
  | here h =>
    refine ⟨fun _ _ => 0,⟨by simp,?_⟩,?_⟩
    · intro z; simp [unitAt]; split <;> first | subst z; assumption | omega
    · intro x y; simpa using potpos col _ (col x)
  | @move D B x y e ne m _ ih =>
    obtain ⟨F,⟨adj,bal⟩,b⟩ := ih
    refine ⟨fun i j => F i j + unitAt x i * unitAt y j,⟨?_,?_⟩,?_⟩
    · intro i j h
      by_cases q : F i j ≠ 0
      · exact adj _ _ q
      simp [not_ne_iff.mp q,unitAt] at h
      obtain ⟨rfl,rfl⟩ := h; exact e
    · intro z
      simp [sum_add_distrib,← mul_sum,← sum_mul,unitAt] 
      have l := m z; unfold unitAt at l; have := bal z; unfold unitAt at this; omega
    · intro i j
      have p := stepPot (d:=col) (col i) m
      have l := lip (g e) (col i)
      by_cases h : i=x ∧ j=y
      · obtain ⟨rfl,rfl⟩ := h
        simp [unitAt] 
        have ex : col i ≠ col j := diff e
        have ed : K (col j) (col i) = 1/2 := by
          have := g e; unfold K; rw [show col j-col i+(col i-col j)=1 by omega,pow_one]
        rw [ed,show K (col i) (col i) = 1 by simp [K]] at p
        linarith [b i j]
      · have zz : unitAt x i * unitAt y j = 0 := by unfold unitAt;split_ifs <;> simp_all
        simp only [zz,add_zero]; linarith [b i j]

lemma realize {t : V} (irr : ∀ x, ¬ E x x) (F : V → V → ℕ) (h : Flow E D t F) :
    Reach E t D := by
  classical
  suffices ∀ n, ∀ (D : V → ℕ) (F : V → V → ℕ), (∑ x, ∑ y, F x y) ≤ n →
      Flow E D t F → Reach E t D from this _ D F le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro D F hn ⟨adj,bal⟩
    by_cases a : 1 ≤ D t
    · exact .here a
    have can : ∃ x y, 2 ≤ D x ∧ F x y ≠ 0 := by
      by_contra bad
      have s (z : V) : unitAt t z + (∑ y, F z y) ≤ ∑ x, F x z := by
        by_cases u : 2 ≤ D z
        · have l : z ≠ t := by intro q;subst z;omega
          have e (y) : F z y = 0 := by by_contra b; exact bad ⟨z,y,u,b⟩
          simp [e,unitAt,l]
        have := bal z
        by_cases l : z=t
        · subst z; omega
        simp [unitAt,l];omega
      have p := sum_le_sum (s:=univ) (fun z _ => s z)
      rw [sum_add_distrib, sum_comm (f:=fun x y => F x y)] at p
      simp [unitAt] at p
    obtain ⟨x,y,dx,pos⟩ := can
    have e := adj x y pos
    have ne : x ≠ y := fun l => irr x (l ▸ e)
    let B := fun z => D z + unitAt y z - 2*unitAt x z
    let G := fun i j => F i j - unitAt x i * unitAt y j
    have m (z) : B z + 2*unitAt x z = D z + unitAt y z := by
      apply Nat.sub_add_cancel
      by_cases l : z=x
      · subst z; simp [unitAt];omega
      · simp [unitAt,l]
    have r (i j) : G i j + unitAt x i * unitAt y j = F i j := by
      apply Nat.sub_add_cancel
      unfold unitAt;split_ifs <;> subst_vars <;> simp; omega
    have row (i) : (∑ j, G i j) + unitAt x i = ∑ j, F i j := by
      simp only [← r i]
      simp [sum_add_distrib,← mul_sum,unitAt]
    have col (j) : (∑ i, G i j) + unitAt y j = ∑ i, F i j := by
      have s := sum_congr (s₁:=univ) rfl (fun i _ => r i j)
      simpa [sum_add_distrib,← sum_mul,unitAt] using s
    have total := sum_congr (s₁:=univ) rfl (fun i _ => row i)
    simp [sum_add_distrib,unitAt] at total
    apply Reach.move e ne m
    apply ih (∑ i, ∑ j, G i j) (by omega) B G le_rfl
    exact ⟨fun i j q => adj i j (by have := r i j;omega),
      fun z => by have := bal z;have := row z;have := col z;have := m z;omega⟩
