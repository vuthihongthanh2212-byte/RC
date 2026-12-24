import SlidingTiles.RC0000008

/-!
# RC-0000009. The number of interior neighborhoods

Theorem 8, Corollary 9 and Table 1.
-/

open Set
noncomputable section
namespace SlidingIFS

/-- `ν(α)`, the number of interior neighborhoods of `K_α` (meaningful when finite). -/
def nu (a : ℝ) : ℕ := (Nbhds a).ncard

/-- The points `e_j` with `j ≥ 1`. -/
def tail (a : ℝ) : Set Circ := {x | ∃ j : ℕ, 1 ≤ j ∧ x = e a j}

theorem types_eq (a : ℝ) :
    Types a = Prod.mk (e a 0) '' tail a ∪ (fun x => (x,e a 0)) '' tail a := by
  ext t
  constructor
  · rintro ⟨j,hj,rfl | rfl⟩
    · exact Or.inl ⟨_,⟨j,hj,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨j,hj,rfl⟩,rfl⟩
  · rintro (⟨_,⟨j,hj,rfl⟩,rfl⟩ | ⟨_,⟨j,hj,rfl⟩,rfl⟩)
    · exact ⟨j,hj,Or.inl rfl⟩
    · exact ⟨j,hj,Or.inr rfl⟩

theorem nu_eq_types (a : ℝ) : nu a = (Types a).ncard := by
  rw [nu, nbhds_eq_image, Set.ncard_image_of_injective _ (Nset_injOn a)]

theorem tail_subset (a : ℝ) : tail a ⊆ range (e a) := by
  rintro _ ⟨j,_,rfl⟩; exact ⟨j,rfl⟩

theorem range_eq (a : ℝ) : range (e a) = insert (e a 0) (tail a) := by
  apply Subset.antisymm
  · rintro _ ⟨j,rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact mem_insert _ _
    · exact Or.inr ⟨j,h,rfl⟩
  · exact insert_subset ⟨0,rfl⟩ (tail_subset a)

theorem zero_mem_tail {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    e (par p k m) 0 ∈ tail (par p k m) ↔ k ≤ 3 := by
  constructor
  · rintro ⟨j,hj,h⟩
    have := ((orbit_coincidence hm hc 0 hj).1 (by rw [zero_add]; exact h.symm)).1
    omega
  · intro hk
    refine ⟨P m,P_pos hm,?_⟩
    have := (orbit_coincidence hm hc 0 (P_pos hm)).2 ⟨by omega,dvd_rfl⟩
    rw [zero_add] at this
    exact this.symm

/-- The interior neighborhoods are finite in number for rational `α`. -/
theorem nbhds_finite {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    (Nbhds (par p k m)).Finite := by
  have h := (orbit_finite hm hc).subset (tail_subset _)
  rw [nbhds_eq_image, types_eq]
  exact ((h.image _).union (h.image _)).image _

/-- **Theorem 8**, rational case: `ν(α) = 2L(q) - 1` for `k ≤ 3` and `2L(q) - 2` for `k ≥ 4`. -/
theorem theorem_8 {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    nu (par p k m) = if k ≤ 3 then 2*L k m-1 else 2*L k m-2 := by
  set a := par p k m with ha
  have hfin := (orbit_finite hm hc).subset (tail_subset a)
  have hL := (lemma_7 hm hc).1
  have hi₁ : Function.Injective (Prod.mk (e a 0) : Circ → Circ × Circ) :=
    fun x y h => (Prod.mk.inj h).2
  have hi₂ : Function.Injective (fun x : Circ => (x,e a 0)) := fun x y h => (Prod.mk.inj h).1
  have hcount := Set.ncard_union_add_ncard_inter (Prod.mk (e a 0) '' tail a)
    ((fun x => (x,e a 0)) '' tail a) (hfin.image _) (hfin.image _)
  rw [Set.ncard_image_of_injective _ hi₁, Set.ncard_image_of_injective _ hi₂,
    ← types_eq, ← nu_eq_types] at hcount
  rw [← ha, range_eq] at hL
  have h0 := zero_mem_tail hm hc
  rw [← ha] at h0
  split_ifs with hk
  · have h0 := h0.2 hk
    rw [insert_eq_of_mem h0] at hL
    have hint : Prod.mk (e a 0) '' tail a ∩ (fun x => (x,e a 0)) '' tail a =
        {(e a 0,e a 0)} := by
      ext t
      constructor
      · rintro ⟨⟨x,_,rfl⟩,y,_,h⟩
        simp only [Prod.mk.injEq] at h
        rw [← h.2]; rfl
      · rintro rfl
        exact ⟨⟨_,h0,rfl⟩,_,h0,rfl⟩
    rw [hint, Set.ncard_singleton] at hcount
    omega
  · have h0 : e a 0 ∉ tail a := fun h => hk (h0.1 h)
    rw [Set.ncard_insert_of_not_mem h0 hfin] at hL
    have hint : Prod.mk (e a 0) '' tail a ∩ (fun x => (x,e a 0)) '' tail a = ∅ := by
      rw [eq_empty_iff_forall_not_mem]
      rintro t ⟨⟨x,hx,rfl⟩,y,hy,h⟩
      simp only [Prod.mk.injEq] at h
      exact h0 (h.1 ▸ hy)
    rw [hint, Set.ncard_empty] at hcount
    omega

/-- **Theorem 8**, irrational case: there are infinitely many interior neighborhoods. -/
theorem theorem_8_irrational {a : ℝ} (ha : Irrational a) : (Nbhds a).Infinite := by
  rw [nbhds_eq_image]
  apply Set.Infinite.image (Nset_injOn a).injOn
  apply (Set.infinite_range_of_injective
    (f := fun j : ℕ => (e a 0,e a (j+1))) ?_).mono
  · rintro _ ⟨j,rfl⟩
    exact ⟨j+1,by omega,Or.inl rfl⟩
  · intro i j h
    have := orbit_irrational ha (Prod.mk.inj h).2
    omega

/-! ### Corollary 9 -/

theorem P_one : P 1 = 1 := by
  rw [P, orderOf_eq_one_iff]; decide

theorem P_eq_one {m : ℕ} (h : P m = 1) : m = 1 := by
  have h₁ := (P_dvd_iff m 1).1 (by rw [h])
  have h₂ : (3*m:ℤ) ∣ 3 := by
    have := (dvd_neg (a := (3*m:ℤ))).2 h₁
    norm_num at this
    exact this
  have h₃ : 3*m ∣ 3 := by exact_mod_cast h₂
  have h₄ := Nat.le_of_dvd (by norm_num) h₃
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp at h₃
  · omega

theorem dvd_eight_iff {k m : ℕ} (hm : Odd m) : 2^k*m ∣ 8 ↔ k ≤ 3 ∧ m = 1 := by
  constructor
  · intro h
    have h₁ : 2^k ∣ 2^3 := (Dvd.intro _ rfl).trans h
    have h₂ : m ∣ 2^3 := (Dvd.intro_left _ rfl).trans h
    exact ⟨(Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h₁,
      Nat.Coprime.eq_one_of_dvd (((Nat.coprime_two_right).2 hm).pow_right 3) h₂⟩
  · rintro ⟨hk,rfl⟩
    rw [mul_one]
    exact pow_dvd_pow 2 hk

/-- **Corollary 9 (i).** `ν(p/q) = 1` if and only if `q` divides `8`. -/
theorem corollary_9_i {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    nu (par p k m) = 1 ↔ 2^k*m ∣ 8 := by
  have hP := P_pos hm
  rw [theorem_8 hm hc, dvd_eight_iff hm]
  constructor
  · intro h
    split_ifs at h with hk
    · rw [L] at h
      exact ⟨hk,P_eq_one (by omega)⟩
    · omega
  · rintro ⟨hk,rfl⟩
    rw [if_pos hk, L, P_one]; omega

/-- **Corollary 9 (ii)**, written without logarithm: `q ≤ 2^(L(q)+2)`. -/
theorem corollary_9_ii {k m : ℕ} (hm : Odd m) : 2^k*m ≤ 2^(L k m+2) := by
  have hP := P_pos hm
  obtain ⟨r,hr⟩ : ∃ r, P m = r+1 := ⟨P m-1,by omega⟩
  have hd := (P_dvd_iff m (P m)).1 dvd_rfl
  have hne : (-2:ℤ)^(P m)-1 ≠ 0 := by
    rw [hr, pow_succ]; omega
  have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
  have habs : |(-2:ℤ)^(P m)-1| ≤ 2^(P m)+1 := by
    calc _ ≤ |(-2:ℤ)^(P m)|+|1| := abs_sub _ _
      _ = _ := by rw [abs_pow]; norm_num
  have h₁ : 3*m ≤ 2*2^r+1 := by
    have := hle.trans habs
    rw [hr, pow_succ] at this
    have : (3*m:ℤ) ≤ 2*2^r+1 := by linarith
    exact_mod_cast this
  have h₂ : 1 ≤ 2^r := Nat.one_le_two_pow
  have h₃ : m ≤ 2^r := by omega
  calc 2^k*m ≤ 2^((k-3)+3)*2^r :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) h₃
    _ = 2^(L k m+2) := by rw [← pow_add, L, hr]; congr 1; omega

/-- **Corollary 9 (ii).** For each `C` only finitely many denominators `q` have `ν(p/q) ≤ C`. -/
theorem corollary_9_finite (C : ℕ) :
    {q : ℕ | ∃ (p : ℤ) (k m : ℕ), q = 2^k*m ∧ Odd m ∧ IsCoprime p (2^k*m : ℤ) ∧
      nu (par p k m) ≤ C}.Finite := by
  apply (Set.finite_Iic (2^(C+3))).subset
  rintro _ ⟨p,k,m,rfl,hm,hc,h⟩
  rw [theorem_8 hm hc] at h
  have hL : L k m ≤ C+1 := by
    split_ifs at h <;> omega
  exact (corollary_9_ii hm).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### Table 1 -/

theorem P_eq {m n : ℕ} (hn : 0 < n) (h : (3*m : ℤ) ∣ (-2)^n-1)
    (h' : ∀ d < n, 0 < d → ¬ (3*m : ℤ) ∣ (-2)^d-1) : P m = n := by
  have h₁ := (P_dvd_iff m n).2 h
  have h₂ := Nat.le_of_dvd hn h₁
  by_contra hne
  exact h' (P m) (by omega) (Nat.pos_of_dvd_of_pos h₁ hn) ((P_dvd_iff m _).1 dvd_rfl)

theorem P_values : P 3 = 3 ∧ P 5 = 4 ∧ P 7 = 6 ∧ P 9 = 9 ∧ P 11 = 5 ∧ P 13 = 12 ∧
    P 17 = 8 ∧ P 23 = 22 ∧ P 43 = 7 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    exact P_eq (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **Table 1.** The rows are `(k, m, L(q), ν)` with `q = 2^k m`, for
`q = 3, 5, 7, 8, 9, 11, 13, 16, 17, 23, 32, 43, 48, 64, 80`. -/
def table1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,3,3,5), (0,5,4,7), (0,7,6,11), (3,1,1,1), (0,9,9,17), (0,11,5,9), (0,13,12,23),
   (4,1,2,2), (0,17,8,15), (0,23,22,43), (5,1,3,4), (0,43,7,13), (4,3,4,6), (6,1,4,6),
   (4,5,5,8)]

theorem table_1 : ∀ t ∈ table1, ∀ p : ℤ, IsCoprime p (2^t.1*t.2.1 : ℤ) →
    L t.1 t.2.1 = t.2.2.1 ∧ nu (par p t.1 t.2.1) = t.2.2.2 := by
  obtain ⟨h3,h5,h7,h9,h11,h13,h17,h23,h43⟩ := P_values
  intro t ht p hc
  have hm : Odd t.2.1 := (by decide : ∀ t ∈ table1, Odd t.2.1) t ht
  rw [theorem_8 hm hc]
  simp only [table1, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [L, h3, h5, h7, h9, h11, h13, h17, h23, h43, P_one]

/-- The values quoted in the introduction. -/
theorem intro_values : nu (1/8) = 1 ∧ nu (1/3) = 5 ∧ nu (1/23) = 43 := by
  have h (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ table1) := (table_1 t ht 1 isCoprime_one_left).2
  have h₁ := h (3,1,1,1) (by simp [table1])
  have h₂ := h (0,3,3,5) (by simp [table1])
  have h₃ := h (0,23,22,43) (by simp [table1])
  norm_num [par] at h₁ h₂ h₃ ⊢
  exact ⟨h₁,h₂,h₃⟩

/-! ### Prime denominators -/

theorem P_eq_orderOf {m : ℕ} (h3 : ¬ 3 ∣ m) : P m = orderOf (-2 : ZMod m) := by
  have hc : IsCoprime (3:ℤ) m := by
    rw [Int.prime_three.coprime_iff_not_dvd]; exact_mod_cast h3
  apply Nat.dvd_right_iff_eq.1
  intro d
  rw [P_dvd_iff, orderOf_dvd_iff_pow_eq_one, ← sub_eq_zero]
  have h : ((-2 : ZMod m)^d-1) = (((-2)^d-1 : ℤ) : ZMod m) := by push_cast; rfl
  rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h => (Dvd.intro_left _ rfl).trans h,fun h => hc.mul_dvd (three_dvd d) h⟩

/-- For a prime `m > 3`: `L ≤ m - 1`, and `ν(p/m)` has the maximal value `2m - 3` if and only if
`-2` is a primitive root modulo `m`. -/
theorem prime_denominator {m : ℕ} (hp : m.Prime) (h3 : 3 < m) {p : ℤ} (hc : IsCoprime p m) :
    P m ≤ m-1 ∧ nu (par p 0 m) ≤ 2*m-3 ∧
      (nu (par p 0 m) = 2*m-3 ↔ orderOf (-2 : ZMod m) = m-1) := by
  haveI := Fact.mk hp
  have hodd : Odd m := hp.odd_of_ne_two (by omega)
  have h3m : ¬ 3 ∣ m := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    omega
  have hP := P_pos hodd
  have hne : (-2 : ZMod m) ≠ 0 := by
    have : ((-2 : ℤ) : ZMod m) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have := Int.le_of_dvd (by norm_num) ((dvd_neg).2 h)
      omega
    simpa using this
  have hle : P m ≤ m-1 := by
    rw [P_eq_orderOf h3m]
    exact Nat.le_of_dvd (by omega) (ZMod.orderOf_dvd_card_sub_one hne)
  rw [theorem_8 hodd (by simpa using hc), if_pos (by norm_num), ← P_eq_orderOf h3m, L]
  refine ⟨hle,by omega,?_⟩
  constructor <;> intro h <;> omega

end SlidingIFS

#print axioms SlidingIFS.theorem_8
#print axioms SlidingIFS.theorem_8_irrational
#print axioms SlidingIFS.corollary_9_i
#print axioms SlidingIFS.corollary_9_ii
#print axioms SlidingIFS.corollary_9_finite
#print axioms SlidingIFS.table_1
#print axioms SlidingIFS.prime_denominator
