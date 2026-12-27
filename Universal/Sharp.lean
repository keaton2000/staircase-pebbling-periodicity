import Universal.Staircase
namespace Strip
open Finset
open scoped Classical
noncomputable section

variable {w ph n : ℕ}

def column (x : Site w ph n) := x.val.1.val
lemma slice (j : ℕ) :
    (∑ x : Site w ph n, if column x = j then (1:ℝ) else 0) ≤ ↑((w+1)/2 : ℕ) := by
  let S := univ.filter (fun x : Site w ph n => column x = j)
  let f (x : Site w ph n) : Fin ((w+1)/2) := ⟨x.val.2.val/2,by omega⟩
  have inj : Set.InjOn f S := by
    rintro ⟨⟨i,a⟩,u⟩ hx ⟨⟨k,b⟩,v⟩ hy e
    simp only [S,mem_coe,mem_filter,column] at hx hy
    have l := congrArg Fin.val e
    simp only [f] at l
    simp only [live] at u v
    have ik : i=k := Fin.ext (by omega)
    subst k
    have ab : a=b := Fin.ext (by omega)
    subst b; rfl
  have q := card_le_card_of_injOn f (s:=S) (t:=univ) (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_fin] at q
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast q

theorem staircase_concentration {D : Site w ph n → ℕ}
    (o : Optimal (fun _ => True) edge D) (j : ℕ) :
    (∑ x : Site w ph n, if column x = j then D x else 0) ≤ 54*((w+1)/2)^2 := by
  by_cases z : w=0
  · have u (x : Site w ph n) : False := by have := x.val.2.isLt;omega
    rw [sum_eq_zero (fun x _ => (u x).elim)];omega
  let d := fun x : Site w ph n => column x-j+(j-column x)
  have g : Local edge d := by
    intro x y e
    have l : near (column x) (column y) := e.1
    unfold d;unfold near at l;omega
  have zero : shell d 0 ≤ ↑((w+1)/2 : ℕ) := by
    unfold shell
    simp only [show ∀ x, (d x=0) = (column x=j) by intro x;apply propext;unfold d;omega]
    exact slice _
  have side (r) : shell d (r+1) ≤ 2*↑((w+1)/2 : ℕ) := by
    rw [two_mul]
    apply le_trans _ (add_le_add (slice (w:=w) (ph:=ph) (n:=n) (j-(r+1))) (slice (w:=w) (ph:=ph) (n:=n) (j+r+1)))
    rw [← sum_add_distrib]
    apply sum_le_sum; intro i _
    unfold d
    split_ifs <;> first | norm_num;done | omega
  have a := concentration g o ((w+1)/2) (by omega) zero side
  have e : ball d D 0 = ((∑ x, if column x=j then D x else 0 : ℕ):ℝ) := by
    rw [Nat.cast_sum];apply sum_congr rfl; intro x _
    simp only [show (d x ≤ 0) = (column x=j) by apply propext;unfold d;omega]
    split <;> simp
  rw [e] at a
  exact_mod_cast a
#print axioms staircase_concentration
