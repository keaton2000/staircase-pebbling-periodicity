import Universal.Sharp
open Strip
open scoped Classical

/-- For each width, both diagonal orientations share an eventual period
and increment for ordinary target-by-target optimal pebbling. -/
theorem universal_staircase_pebbling (w : ℕ) :
    ∃ p q N : ℕ, 0 < p ∧ ∀ ph : Fin 2, ∀ n ≥ N, ∃ k : ℕ,
      Exact (edge (w:=w) (ph:=ph.val) (n:=n)) k ∧
      Exact (edge (w:=w) (ph:=ph.val) (n:=n+p)) (k+q) := by
  obtain ⟨p,q,N,hp,s⟩ := staircase_periodicity w
  refine ⟨p,q,N,hp,fun ph n hn => ⟨_,exact_stair w ph n,?_⟩⟩
  rw [← s ph n hn]
  exact exact_stair w ph (n+p)

#print axioms universal_staircase_pebbling
