import Universal
open Strip
open scoped Classical

namespace Audit
variable {V : Type} {E : V → V → Prop} {t : V} {D : V → ℕ}
noncomputable def play (D : V → ℕ) (x y z : V) :=
  if z=x then D z-2 else if z=y then D z+1 else D z
inductive Ordinary (E : V → V → Prop) (t : V) : (V → ℕ) → Prop
| occupied {D} : 0 < D t → Ordinary E t D
| step {D : V → ℕ} {x y} : E x y → 2 ≤ D x → Ordinary E t (play D x y) → Ordinary E t D

lemma equivalence (irr : ∀ x, ¬ E x x) : Reach E t D ↔ Ordinary E t D := by
  constructor
  · intro h
    induction h with
    | here v => exact .occupied v
    | @move A B x y e ne m _ ih =>
      have k := m x
      simp [unitAt,ne] at k
      have r : B = play A x y := by
        funext z
        have a := m z
        unfold unitAt at a
        unfold play
        split_ifs at * <;> first | omega | subst_vars;contradiction
      exact .step e (by omega) (r ▸ ih)
  · intro h
    induction h with
    | occupied v => exact .here v
    | @step A x y e k _ ih =>
      have ne : x ≠ y := fun h => irr x (h ▸ e)
      apply Reach.move e ne _ ih
      intro z
      unfold play unitAt
      split_ifs <;> subst_vars <;> first | omega | contradiction

def Minimum [Fintype V] (E : V → V → Prop) (k : ℕ) :=
  (∃ D, (∑ z, D z) = k ∧ ∀ t, Ordinary E t D) ∧
  ∀ B, (∑ z, B z) < k → ∃ t, ¬ Ordinary E t B

lemma bridge [Fintype V] (irr : ∀ x, ¬ E x x) {k : ℕ} (h : Exact E k) : Minimum E k := by
  obtain ⟨D,a,b,c⟩ := h
  refine ⟨⟨D,a,fun t => (equivalence irr).mp (b t)⟩,?_⟩
  intro B u
  by_contra! bad
  exact Nat.not_le_of_gt u (c B (fun t => (equivalence irr).mpr (bad t)))

theorem restated (w : ℕ) :
    ∃ p q N : ℕ, p > 0 ∧ ∀ ph : Fin 2, ∀ n ≥ N, ∃ k : ℕ,
      Minimum (edge (w:=w) (ph:=ph.val) (n:=n)) k ∧
      Minimum (edge (w:=w) (ph:=ph.val) (n:=n+p)) (k+q) := by
  obtain ⟨p,q,N,v,h⟩ := universal_staircase_pebbling w
  refine ⟨p,q,N,v,?_⟩
  intro ph n hn
  obtain ⟨k,a,b⟩ := h ph n hn
  exact ⟨k,bridge (by simp [edge,near]) a,bridge (by simp [edge,near]) b⟩
#print axioms restated

variable {w ph n : ℕ}
def Grid (w ph n : ℕ) := {z : ℤ × ℤ // 1 ≤ z.1+z.2 ∧ z.1+z.2 ≤ w ∧
  (ph:ℤ) ≤ z.1-z.2 ∧ z.1-z.2 < (ph:ℤ)+n}
def point (x : Site w ph n) : Grid w ph n :=
  let a := (x.val.2.val:ℤ)+1
  let c := (ph:ℤ)+x.val.1.val
  ⟨((a+c)/2,(a-c)/2),by
    have e := x.property
    unfold live at e
    dsimp [a,c]
    omega⟩

def coords (z : Grid w ph n) : Site w ph n := by
  obtain ⟨⟨i,j⟩,u⟩ := z
  dsimp at u
  exact ⟨(⟨(i-j-ph).toNat,by omega⟩,⟨(i+j-1).toNat,by omega⟩),by simp only [live];omega⟩

theorem bijective : Function.Bijective (point (w:=w) (ph:=ph) (n:=n)) := by
  have l : Function.LeftInverse coords (point (w:=w) (ph:=ph) (n:=n)) := by
    rintro ⟨⟨i,a⟩,u⟩
    simp only [live] at u
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp [coords,point] <;> omega
  have r : Function.RightInverse coords (point (w:=w) (ph:=ph) (n:=n)) := by
    rintro ⟨⟨i,j⟩,u⟩
    dsimp at u
    apply Subtype.ext
    apply Prod.ext <;> simp [coords,point] <;> omega
  exact ⟨l.injective,r.surjective⟩

theorem adjacency (x y : Site w ph n) : edge x y ↔
    |(point x).val.1-(point y).val.1| + |(point x).val.2-(point y).val.2| = 1 := by
  have a := x.property
  have b := y.property
  unfold live at a b
  simp only [edge,near,point, abs_eq_max_neg]
  omega
#print axioms bijective
#print axioms adjacency
