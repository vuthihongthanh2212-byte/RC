import SlidingTiles.RC0000003
import Mathlib.Topology.Instances.AddCircle

/-!
# RC-0000004. Offsets of the lines

Section 2, Lemma 2 and formula (3): the offset of the line between two consecutive rows, its
behaviour `e ↦ -2e` under subdivision, and the ruler pattern.
-/

open Set
noncomputable section
namespace SlidingIFS

/-- Offsets are real numbers modulo 1. -/
abbrev Circ : Type := AddCircle (1:ℝ)

theorem circ_eq {x y : ℝ} : (x : Circ) = (y : Circ) ↔ ∃ k : ℤ, x = y+k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨-k,?_⟩
    simp at hk ⊢; linarith
  · rintro ⟨k,rfl⟩
    exact ⟨-k,by simp⟩

theorem circ_int (x : ℝ) (k : ℤ) : ((x+k : ℝ) : Circ) = x := circ_eq.2 ⟨k,rfl⟩

/-- `e_j = (-2)^j e₀ (mod 1)` with `e₀ = 8α/3`. -/
def e (a : ℝ) (j : ℕ) : Circ := (((-2:ℝ)^j*(8*a/3) : ℝ) : Circ)

theorem e_succ (a : ℝ) (j : ℕ) : e a (j+1) = (-2:ℤ) • e a j := by
  rw [e, e, ← AddCircle.coe_zsmul]
  congr 1
  rw [pow_succ]; simp; ring

/-- The offset of line number `k` (at height `-k 2⁻ⁿ`) on level `n`. -/
def off (a : ℝ) : ℕ → ℤ → Circ
  | 0, _ => (cc a : Circ)
  | n+1, k => if k % 2 = 1 then e a 0 else (-2:ℤ) • off a n (k/2)

/-- **Lemma 2**, new lines: `f₁⁻¹ f₂` is a translation with offset `4c = 8α/3`. -/
theorem lemma_2_new (a : ℝ) (p : Point) :
    f a .two p = f a .one (p.1+(2*a+1),p.2-1) ∧
    ((2*a+1+cc a : ℝ) : Circ) = ((4*cc a : ℝ) : Circ) ∧ ((4*cc a : ℝ) : Circ) = e a 0 := by
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext <;> simp [f, signed, positive, shift] <;> ring
  · exact circ_eq.2 ⟨1,by simp [cc]; ring⟩
  · rw [e]; congr 1; simp [cc]; ring

/-- **Lemma 2**, old lines: if `φ⁻¹ψ = τ_(d,-1)`, then `(φ f₂)⁻¹ (ψ f₁)` is the translation by
`(-2d-2α+1, -1)`, and the offset `e = d + c` becomes `-2e`. -/
theorem lemma_2_old (a d : ℝ) (p : Point) :
    ((f a .one p).1+d,(f a .one p).2-1) = f a .two (p.1+(-2*d-2*a+1),p.2-1) ∧
    ((-2*d-2*a+1+cc a : ℝ) : Circ) = (-2:ℤ) • ((d+cc a : ℝ) : Circ) := by
  constructor
  · apply Prod.ext <;> simp [f, signed, positive, shift] <;> ring
  · rw [← AddCircle.coe_zsmul]
    exact circ_eq.2 ⟨1,by simp [cc]; ring⟩

/-- The offset is `d + c (mod 1)` where `φ⁻¹ψ = τ_(d,-1)` for consecutive rows `φR`, `ψR`. -/
theorem consecutive (a : ℝ) (n : ℕ) (k : ℤ) :
    ∃ d : ℝ, (∀ p, rowMap a n (k+1) p = rowMap a n k (p.1+d,p.2-1)) ∧
      ((d+cc a : ℝ) : Circ) = off a n (k+1) := by
  induction n generalizing k with
  | zero =>
    refine ⟨0,fun p => ?_,by simp [off]⟩
    rw [rowMap_zero, rowMap_zero]
    apply Prod.ext <;> push_cast <;> ring
  | succ n ih =>
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨l,rfl⟩ : ∃ l, k = 2*l := ⟨k/2,by omega⟩
      refine ⟨2*a+1,fun p => ?_,?_⟩
      · have h := rowMap_succ a n l 0 (Or.inl rfl)
        rw [add_zero] at h
        rw [rowMap_succ a n l 1 (Or.inr rfl), h]
        simp only [half, one_ne_zero, if_true, if_false]
        rw [(lemma_2_new a p).1]
      · rw [(lemma_2_new a 0).2.1, (lemma_2_new a 0).2.2, off, if_pos (by omega)]
    · obtain ⟨l,rfl⟩ : ∃ l, k = 2*l+1 := ⟨k/2,by omega⟩
      obtain ⟨d,hd,ho⟩ := ih l
      refine ⟨-2*d-2*a+1,fun p => ?_,?_⟩
      · have h := rowMap_succ a n (l+1) 0 (Or.inl rfl) p
        rw [show 2*(l+1)+0 = 2*l+1+1 by ring] at h
        rw [h, rowMap_succ a n l 1 (Or.inr rfl), hd]
        simp only [half, one_ne_zero, if_true, if_false]
        rw [(lemma_2_old a d p).1]
      · rw [(lemma_2_old a d 0).2, ho, off, if_neg (by omega)]
        congr 2; omega

/-- **Formula (3).** The line at height `-k 2⁻ⁿ`, `k = 2^j (2m+1)`, `j < n`, has offset `e_j`. -/
theorem ruler (a : ℝ) {n j : ℕ} (hj : j < n) (m : ℤ) : off a n (2^j*(2*m+1)) = e a j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [off, if_pos (by omega)]
    | succ j =>
      have h : (2:ℤ)^(j+1)*(2*m+1) = 2*(2^j*(2*m+1)) := by rw [pow_succ]; ring
      rw [off, h, if_neg (by omega), Int.mul_ediv_cancel_left _ (by norm_num),
        ih (by omega), e_succ]

/-- The lines `y ∈ ℤ` have offset `(-2)ⁿ c` on level `n`. -/
theorem off_integer_line (a : ℝ) (n : ℕ) (m : ℤ) :
    off a n (2^n*m) = (((-2:ℝ)^n*cc a : ℝ) : Circ) := by
  induction n with
  | zero => simp [off]
  | succ n ih =>
    have h : (2:ℤ)^(n+1)*m = 2*(2^n*m) := by rw [pow_succ]; ring
    rw [off, h, if_neg (by omega), Int.mul_ediv_cancel_left _ (by norm_num), ih,
      ← AddCircle.coe_zsmul]
    congr 1; rw [pow_succ]; simp; ring

/-- The lines `y ∈ ℤ` have offset `e_{n-2}` for `n ≥ 2`. -/
theorem off_integer_line' (a : ℝ) (n : ℕ) (m : ℤ) :
    off a (n+2) (2^(n+2)*m) = e a n := by
  rw [off_integer_line, e]
  congr 1; rw [pow_add]; simp [cc]; ring

theorem exists_two_pow_mul_odd {k : ℤ} (hk : k ≠ 0) :
    ∃ (j : ℕ) (m : ℤ), k = 2^j*(2*m+1) := by
  induction h : k.natAbs using Nat.strong_induction_on generalizing k with
  | _ N ih =>
    rcases Int.emod_two_eq_zero_or_one k with h' | h'
    · obtain ⟨j,m,hm⟩ := ih (k/2).natAbs (by omega) (k := k/2) (by omega) rfl
      exact ⟨j+1,m,by rw [pow_succ]; linarith [show k = 2*(k/2) by omega]⟩
    · exact ⟨0,k/2,by omega⟩

/-- Every offset on a level `n ≥ 2` is one of `e₀, …, e_{n-1}`. -/
theorem off_mem (a : ℝ) {n : ℕ} (hn : 2 ≤ n) (k : ℤ) : ∃ j < n, off a n k = e a j := by
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+2 := ⟨n-2,by omega⟩
  by_cases h : ∃ m, k = 2^(n+2)*m
  · obtain ⟨m,rfl⟩ := h
    exact ⟨n,by omega,off_integer_line' a n m⟩
  · have h0 : k ≠ 0 := fun h0 => h ⟨0,by simp [h0]⟩
    obtain ⟨j,m,rfl⟩ := exists_two_pow_mul_odd h0
    have hj : j < n+2 := by
      by_contra hj
      apply h
      refine ⟨2^(j-(n+2))*(2*m+1),?_⟩
      rw [← mul_assoc, ← pow_add]
      congr 2; omega
    exact ⟨j,hj,ruler a hj m⟩

/-- The relative position of two rows of the same level is a translation. -/
theorem rowMap_rel (a : ℝ) (n : ℕ) (k : ℤ) (t : ℤ) :
    ∃ d : ℝ, ∀ p, rowMap a n (k+t) p = rowMap a n k (p.1+d,p.2-t) := by
  induction t using Int.induction_on with
  | hz => exact ⟨0,fun p => by simp⟩
  | hp i ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨d',hd',_⟩ := consecutive a n (k+i)
    refine ⟨d'+d,fun p => ?_⟩
    rw [← add_assoc, hd', hd]
    congr 1
    apply Prod.ext <;> push_cast <;> ring
  | hn i ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨d',hd',_⟩ := consecutive a n (k+(-i-1))
    refine ⟨d-d',fun p => ?_⟩
    have h := hd' (p.1-d',p.2+1)
    rw [show k+(-(i:ℤ)-1)+1 = k+-i by ring, hd] at h
    simp only [sub_add_cancel, add_sub_cancel_right] at h
    rw [← h]
    congr 1
    apply Prod.ext <;> push_cast <;> ring

end SlidingIFS

#print axioms SlidingIFS.consecutive
#print axioms SlidingIFS.ruler
#print axioms SlidingIFS.off_mem
