import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Order.Interval.Finset.Defs

/-!
# Finite type for a sliding affine IFS

Formalization of “Phân loại hữu hạn kiểu của một họ IFS affine phẳng”
(Dr.rer.nat Duymt and F-Group, 15 November 2026).
The classification applies to the four specific maps with β = -α/3.
-/

open Set
open scoped NNReal
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace SlidingIFS

abbrev Point := ℝ × ℝ
inductive Digit | one | two | three | four
  deriving DecidableEq, Fintype

def positive : Digit → Bool
  | .four => false
  | _ => true

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def shift (a : ℝ) : Digit → Point
  | .one => (a, 0)
  | .two => (0, -1/2)
  | .three => (1/2, -1/2)
  | .four => (1/2-a/3, -1)

def f (a : ℝ) (i : Digit) : Point ≃ Point where
  toFun p := (signed (positive i) (-(p.1+p.2)/2)+(shift a i).1,
    signed (positive i) (p.2/2)+(shift a i).2)
  invFun p := (signed (positive i) (-2*(p.1-(shift a i).1)-2*(p.2-(shift a i).2)),
    signed (positive i) (2*(p.2-(shift a i).2)))
  left_inv p := by cases i <;> apply Prod.ext <;> simp [signed, positive] <;> ring
  right_inv p := by cases i <;> apply Prod.ext <;> simp [signed, positive] <;> ring

/-- Leftmost symbols act outermost, so appending a digit composes on the right. -/
def word (a : ℝ) : List Digit → Point ≃ Point
  | [] => Equiv.refl _
  | i :: u => (word a u).trans (f a i)

def relative (a : ℝ) (u v : List Digit) : Point → Point :=
  fun p => (word a u).symm (word a v p)

def step (a : ℝ) (i j : Digit) (h : Point → Point) : Point → Point :=
  fun p => (f a i).symm (h (f a j p))

theorem word_snoc (a : ℝ) (u : List Digit) (i : Digit) :
    word a (u ++ [i]) = (f a i).trans (word a u) := by
  induction u with
  | nil => apply Equiv.ext; intro p; rfl
  | cons j u ih =>
    simp only [List.cons_append, word, ih]
    apply Equiv.ext; intro p; rfl

theorem relative_snoc (a : ℝ) (u v : List Digit) (i j : Digit) :
    relative a (u ++ [i]) (v ++ [j]) = step a i j (relative a u v) := by
  funext p
  unfold relative step
  rw [word_snoc, word_snoc]
  rfl

def affine (b : Bool) (x y : ℝ) : Point → Point :=
  fun p => (signed b p.1 + x, signed b p.2 + y)

theorem step_affine (a : ℝ) (i j : Digit) (b : Bool) (x y : ℝ) :
    let d := signed b (shift a j).1 + x - (shift a i).1
    let e := signed b (shift a j).2 + y - (shift a i).2
    step a i j (affine b x y) =
      affine ((positive i == positive j) == b)
        (signed (positive i) (-2*d-2*e)) (signed (positive i) (2*e)) := by
  cases i <;> cases j <;> cases b <;> funext p <;> apply Prod.ext <;>
    simp [step, f, affine, signed, positive, shift] <;> ring

def Words (a : ℝ) (n : ℕ) (h : Point → Point) : Prop :=
  ∃ u v, u.length = n ∧ v.length = n ∧ relative a u v = h

theorem words_zero (a : ℝ) : Words a 0 (affine true 0 0) := by
  refine ⟨[], [], rfl, rfl, ?_⟩
  funext p
  simp [relative, word, affine, signed]

theorem words_step {a : ℝ} {n : ℕ} {h : Point → Point} (hw : Words a n h) (i j : Digit) :
    Words a (n+1) (step a i j h) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hw
  exact ⟨u++[i],v++[j],by simp [hu],by simp [hv],relative_snoc a u v i j⟩

theorem words_succ {a : ℝ} {n : ℕ} {h : Point → Point} (hw : Words a (n+1) h) :
    ∃ i j g, Words a n g ∧ h = step a i j g := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hw
  cases u using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton u i =>
    cases v using List.reverseRecOn with
    | nil => simp at hv
    | append_singleton v j =>
      refine ⟨i,j,relative a u v,⟨u,v,?_,?_,rfl⟩,relative_snoc a u v i j⟩
      · simpa using hu
      · simpa using hv

/-- Relative maps at equal positive depth whose two pieces really intersect. -/
def Neighbors (a : ℝ) (K : Set Point) : Set (Point → Point) :=
  {h | (∃ n, Words a (n+1) h) ∧ (K ∩ h '' K).Nonempty}

theorem overlap_iff (a : ℝ) (K : Set Point) (u v : List Digit) :
    (word a u '' K ∩ word a v '' K).Nonempty ↔
      (K ∩ relative a u v '' K).Nonempty := by
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, ⟨y,hy,heq⟩⟩
    exact ⟨x,hx,y,hy,by simp [relative, heq]⟩
  · rintro ⟨_, hx, y,hy,rfl⟩
    exact ⟨word a v y, ⟨relative a u v y,hx,by simp [relative]⟩,y,hy,rfl⟩

def τ (m : ℤ) : Point → Point := affine true m 0
def reflection (c : ℝ) : Point → Point := affine false c (-2)

theorem translation_steps (a : ℝ) (m : ℤ) :
    step a .two .two (τ m) = τ (-2*m) ∧
    step a .two .three (τ m) = τ (-2*m-1) ∧
    step a .three .two (τ m) = τ (-2*m+1) ∧
    step a .three .three (τ m) = τ (-2*m) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [τ, step_affine] <;> funext p <;>
    apply Prod.ext <;> norm_num [τ, affine, signed, positive, shift] <;> ring

theorem reflection_steps (a c : ℝ) :
    step a .two .two (reflection c) = reflection (2-2*c) ∧
    step a .three .three (reflection c) = reflection (4-2*c) := by
  constructor <;> rw [reflection, step_affine] <;> funext p <;>
    apply Prod.ext <;> norm_num [reflection, affine, signed, positive, shift] <;> ring

theorem initial_step (a : ℝ) (m : ℤ) :
    step a .one .four (τ m) = reflection (1+8*a/3-2*m) := by
  rw [τ, step_affine]
  funext p
  apply Prod.ext <;> norm_num [reflection, affine, signed, positive, shift] <;> ring

def In23 (i : Digit) : Prop := i = .two ∨ i = .three

/-- Relative maps realized by two words of length n on the alphabet {2, 3}. -/
def Words23 (a : ℝ) (n : ℕ) (h : Point → Point) : Prop :=
  ∃ u v, u.length = n ∧ v.length = n ∧ relative a u v = h ∧
    (∀ i ∈ u, In23 i) ∧ (∀ j ∈ v, In23 j)

theorem words23_zero (a : ℝ) : Words23 a 0 (affine true 0 0) := by
  refine ⟨[], [], rfl, rfl, ?_, by simp, by simp⟩
  funext p
  simp [relative, word, affine, signed]

theorem words23_step {a : ℝ} {n : ℕ} {h : Point → Point} (hw : Words23 a n h)
    {i j : Digit} (hi : In23 i) (hj : In23 j) :
    Words23 a (n+1) (step a i j h) := by
  obtain ⟨u,v,hu,hv,rfl,hU,hV⟩ := hw
  refine ⟨u++[i],v++[j],by simp [hu],by simp [hv],relative_snoc a u v i j,?_,?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · exact hU k hk
    · simpa using (List.mem_singleton.mp hk) ▸ hi
  · intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · exact hV k hk
    · simpa using (List.mem_singleton.mp hk) ▸ hj

theorem words23_succ {a : ℝ} {n : ℕ} {h : Point → Point} (hw : Words23 a (n+1) h) :
    ∃ i j g, In23 i ∧ In23 j ∧ Words23 a n g ∧ h = step a i j g := by
  obtain ⟨u,v,hu,hv,rfl,hU,hV⟩ := hw
  cases u using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton u i =>
    cases v using List.reverseRecOn with
    | nil => simp at hv
    | append_singleton v j =>
      refine ⟨i,j,relative a u v,hU i (by simp),hV j (by simp),
        ⟨u,v,by simpa using hu,by simpa using hv,rfl,?_,?_⟩,relative_snoc a u v i j⟩
      · exact fun k hk => hU k (List.mem_append_left _ hk)
      · exact fun k hk => hV k (List.mem_append_left _ hk)

theorem translations23 (a : ℝ) (n : ℕ) (m : ℤ)
    (hm : |m| ≤ 2^n-1) : Words23 a n (τ m) := by
  induction n generalizing m with
  | zero =>
    norm_num at hm
    have : m = 0 := by omega
    subst m
    simpa [τ] using words23_zero a
  | succ n ih =>
    have he : (2 : ℤ)^(n+1) = 2 * 2^n := by rw [pow_succ]; ring
    rw [he, abs_le] at hm
    by_cases h₀ : m % 2 = 0
    · let k := -(m/2)
      have hk : |k| ≤ (2:ℤ)^n-1 := by rw [abs_le]; dsimp [k]; omega
      have hmk : -2*k = m := by dsimp [k]; omega
      simpa only [(translation_steps a k).1, hmk] using words23_step (ih k hk) (Or.inl rfl) (Or.inl rfl)
    · by_cases hpos : 0 ≤ m
      · let k := -(m/2)
        have hk : |k| ≤ (2:ℤ)^n-1 := by rw [abs_le]; dsimp [k]; omega
        have hmk : -2*k+1 = m := by dsimp [k]; omega
        simpa only [(translation_steps a k).2.2.1, hmk] using words23_step (ih k hk) (Or.inr rfl) (Or.inl rfl)
      · let k := -((m+1)/2)
        have hk : |k| ≤ (2:ℤ)^n-1 := by rw [abs_le]; dsimp [k]; omega
        have hmk : -2*k-1 = m := by dsimp [k]; omega
        simpa only [(translation_steps a k).2.1, hmk] using words23_step (ih k hk) (Or.inl rfl) (Or.inr rfl)

theorem translations23_exact (a : ℝ) (n : ℕ) (h : Point → Point) :
    Words23 a n h ↔ ∃ m : ℤ, |m| ≤ 2^n-1 ∧ h = τ m := by
  refine ⟨?_,?_⟩
  · induction n generalizing h with
    | zero =>
      rintro ⟨u,v,hu,hv,rfl,_,_⟩
      simp at hu hv
      subst u
      subst v
      refine ⟨0,by norm_num,?_⟩
      funext p
      simp [relative,word,τ,affine,signed]
    | succ n ih =>
      intro hw
      obtain ⟨i,j,g,hi,hj,hg,rfl⟩ := words23_succ hw
      obtain ⟨m,hm,rfl⟩ := ih g hg
      obtain ⟨h22,h23,h32,h33⟩ := translation_steps a m
      rw [abs_le] at hm
      have he : (2 : ℤ)^(n+1) = 2 * 2^n := by rw [pow_succ]; ring
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact ⟨-2*m,by rw [he,abs_le]; omega,h22⟩
      · exact ⟨-2*m-1,by rw [he,abs_le]; omega,h23⟩
      · exact ⟨-2*m+1,by rw [he,abs_le]; omega,h32⟩
      · exact ⟨-2*m,by rw [he,abs_le]; omega,h33⟩
  · rintro ⟨m,hm,rfl⟩
    exact translations23 a n m hm

theorem translations (a : ℝ) (n : ℕ) (m : ℤ)
    (hm : |m| ≤ 2^n-1) : Words a n (τ m) := by
  obtain ⟨u,v,hu,hv,he,_,_⟩ := translations23 a n m hm
  exact ⟨u,v,hu,hv,he⟩

theorem pow_two_large (n : ℕ) : (n : ℤ) + 1 ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ, Nat.cast_succ]; omega

theorem translation_realized (a : ℝ) (m : ℤ) : ∃ n, Words a n (τ m) := by
  refine ⟨m.natAbs, translations a _ _ ?_⟩
  have h := pow_two_large m.natAbs
  rw [Int.natCast_natAbs] at h
  omega

def base : Set Point := (fun x : ℝ => (x, -1)) '' Icc 0 1
def segment (c : ℝ) : Set Point :=
  (fun x : ℝ => (x, -1)) '' Icc (max 0 (c-1)) (min 1 c)

theorem segment_overlap {K : Set Point} (hb : base ⊆ K) (c : ℝ) :
    segment c ⊆ K ∩ reflection c '' K := by
  rintro p ⟨x,hx,rfl⟩
  have h₁ := max_le_iff.mp hx.1
  have h₂ := le_min_iff.mp hx.2
  refine ⟨hb ⟨x,⟨h₁.1,h₂.1⟩,rfl⟩, (c-x,-1), hb ⟨c-x,⟨by linarith [h₂.2],by linarith [h₁.2]⟩,rfl⟩, ?_⟩
  apply Prod.ext <;> simp [reflection, affine, signed] <;> ring

theorem segment_length {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 2) :
    min 1 c - max 0 (c-1) = min c (2-c) ∧ 0 < min c (2-c) := by
  rcases hc with ⟨hl,hr⟩
  constructor
  · by_cases h : c ≤ 1
    · rw [min_eq_right h,max_eq_left (by linarith),min_eq_left (by linarith)]; ring
    · rw [min_eq_left (by linarith),max_eq_right (by linarith),min_eq_right (by linarith)]; ring
  · exact lt_min hl (by linarith)

/-- The two branches keep every irrational starting value in (0, 2). -/
def next (c : ℝ) : ℝ := if c < 1 then 2-2*c else 4-2*c

theorem next_invariant {a c : ℝ} {n : ℕ}
    (hc : c ∈ Ioo (0:ℝ) 2) (hi : Irrational c) (hw : Words a n (reflection c)) :
    next c ∈ Ioo (0:ℝ) 2 ∧ Irrational (next c) ∧ Words a (n+1) (reflection (next c)) := by
  have hm : Irrational ((↑(2:ℤ) : ℝ)*c) := hi.intCast_mul (by decide)
  by_cases h : c < 1
  · simp only [next, if_pos h]
    refine ⟨⟨by linarith,by linarith [hc.1]⟩, ?_, ?_⟩
    · simpa using hm.intCast_sub 2
    · simpa only [(reflection_steps a c).1] using words_step hw .two .two
  · have h' : 1 < c := lt_of_le_of_ne (le_of_not_gt h) hi.ne_one.symm
    simp only [next, if_neg h]
    refine ⟨⟨by linarith [hc.2],by linarith⟩, ?_, ?_⟩
    · simpa using hm.intCast_sub 4
    · simpa only [(reflection_steps a c).2] using words_step hw .three .three

def orbit (c : ℝ) : ℕ → ℝ
  | 0 => c
  | n+1 => next (orbit c n)

theorem orbit_formula (c : ℝ) (n : ℕ) :
    ∃ k : ℤ, orbit c n = (-2:ℝ)^n*c+k := by
  induction n with
  | zero => exact ⟨0,by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    rw [orbit, next, hk, pow_succ]
    split
    · refine ⟨2-2*k,?_⟩
      push_cast
      ring
    · refine ⟨4-2*k,?_⟩
      push_cast
      ring

theorem orbit_injective {c : ℝ} (hc : Irrational c) : Function.Injective (orbit c) := by
  intro n m h
  obtain ⟨k,hk⟩ := orbit_formula c n
  obtain ⟨l,hl⟩ := orbit_formula c m
  rw [hk,hl] at h
  by_contra hn
  have hp : (-2:ℝ)^n ≠ (-2:ℝ)^m := by
    intro e
    have ea := congrArg abs e
    simp only [abs_pow, abs_neg, abs_two] at ea
    exact hn ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective ea)
  let z : ℤ := (-2)^n-(-2)^m
  have hz : (z:ℝ) = (-2:ℝ)^n-(-2:ℝ)^m := by dsimp [z]; push_cast; ring
  have hnz : (z:ℝ) ≠ 0 := by rw [hz]; exact sub_ne_zero.mpr hp
  apply hc.ne_rat (((l-k : ℤ) : ℚ) / (z : ℚ))
  push_cast
  apply (eq_div_iff hnz).2
  rw [hz]
  linarith only [h]

theorem irrational_neighbors {a : ℝ} {K : Set Point}
    (ha : Irrational a) (hb : base ⊆ K) :
    ∃ c : ℕ → ℝ, Function.Injective c ∧ ∀ n, c n ∈ Ioo 0 2 ∧ Irrational (c n) ∧
      reflection (c n) ∈ Neighbors a K ∧ segment (c n) ⊆ K ∩ reflection (c n) '' K := by
  let m : ℤ := ⌊4*a/3+1/2⌋
  let c₀ : ℝ := 1+8*a/3-2*m
  have hlo := Int.floor_le (4*a/3+1/2)
  have hhi := Int.lt_floor_add_one (4*a/3+1/2)
  have hi : Irrational c₀ := by
    have hh : Irrational (((8/3 : ℚ) : ℝ)*a) := ha.ratCast_mul (by norm_num)
    have hh' := hh.intCast_add (1-2*m)
    push_cast at hh' <;> norm_num at hh'
    convert hh' using 1 <;> dsimp [c₀] <;> ring
  have hc₀ : c₀ ∈ Ioo (0:ℝ) 2 := by
    change _ ≤ _ at hlo
    change _ < _ at hhi
    change (m:ℝ) ≤ 4*a/3+1/2 at hlo
    change 4*a/3+1/2 < (m:ℝ)+1 at hhi
    exact ⟨lt_of_le_of_ne (by dsimp [c₀]; linarith) hi.ne_zero.symm,by dsimp [c₀]; linarith⟩
  obtain ⟨n₀,hn₀⟩ := translation_realized a m
  have hstart : Words a (n₀+1) (reflection c₀) := by
    simpa only [initial_step] using words_step hn₀ .one .four
  have hall : ∀ n, orbit c₀ n ∈ Ioo 0 2 ∧ Irrational (orbit c₀ n) ∧
      Words a (n₀+n+1) (reflection (orbit c₀ n)) := by
    intro n
    induction n with
    | zero => simpa [orbit] using And.intro hc₀ (And.intro hi hstart)
    | succ n ih =>
      rcases ih with ⟨hbnd,hirr,hw⟩
      simpa only [orbit, Nat.add_assoc] using next_invariant hbnd hirr hw
  refine ⟨orbit c₀,orbit_injective hi,?_⟩
  intro n
  obtain ⟨hbnd,hirr,hw⟩ := hall n
  have hs := segment_overlap hb (orbit c₀ n)
  have hp := (segment_length hbnd).2
  have hl := (segment_length hbnd).1
  refine ⟨hbnd,hirr,⟨⟨_,hw⟩,?_⟩,hs⟩
  exact ⟨_, hs ⟨_, ⟨le_rfl, by linarith⟩,rfl⟩⟩

/-- A coordinate belongs to the lattice scaled by D. -/
def Grid (D x : ℝ) : Prop := ∃ z : ℤ, x*D = z

theorem grid_add {D x y : ℝ} (hx : Grid D x) (hy : Grid D y) : Grid D (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m+n,by push_cast; rw [add_mul,hm,hn]⟩

theorem grid_scale {D x : ℝ} (m : ℤ) (hx : Grid D x) : Grid D (m*x) := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨m*n,by push_cast; rw [mul_assoc,hn]⟩

theorem grid_neg {D x : ℝ} (hx : Grid D x) : Grid D (-x) := by
  simpa using grid_scale (-1) hx

theorem grid_sub {D x y : ℝ} (hx : Grid D x) (hy : Grid D y) : Grid D (x-y) := by
  simpa only [sub_eq_add_neg] using grid_add hx (grid_neg hy)

theorem grid_signed {D x : ℝ} (b : Bool) (hx : Grid D x) : Grid D (signed b x) := by
  cases b
  · exact grid_neg hx
  · exact hx

theorem grid_words {D a : ℝ} (ht : ∀ i, Grid D (shift a i).1 ∧ Grid D (shift a i).2)
    {n : ℕ} {h : Point → Point} (hw : Words a n h) :
    ∃ b x y, Grid D x ∧ Grid D y ∧ h = affine b x y := by
  induction n generalizing h with
  | zero =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hw
    simp at hu hv
    subst u
    subst v
    exact ⟨true,0,0,⟨0,by simp⟩,⟨0,by simp⟩,by funext p; simp [relative,word,affine,signed]⟩
  | succ n ih =>
    obtain ⟨i,j,g,hg,rfl⟩ := words_succ hw
    obtain ⟨b,x,y,hx,hy,rfl⟩ := ih hg
    have hd := grid_sub (grid_add (grid_signed b (ht j).1) hx) (ht i).1
    have he := grid_sub (grid_add (grid_signed b (ht j).2) hy) (ht i).2
    simp only [step_affine]
    exact ⟨_,_,_,grid_signed _ (grid_sub (by simpa using grid_scale (-2) hd)
      (by simpa using grid_scale 2 he)),grid_signed _ (by simpa using grid_scale 2 he),rfl⟩

theorem shift_on_grid (p q : ℤ) (hq : q ≠ 0) (i : Digit) :
    let a : ℝ := p/q
    let D : ℝ := 6*q
    Grid D (shift a i).1 ∧ Grid D (shift a i).2 := by
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  cases i
  · exact ⟨⟨6*p,by simp [shift]; field_simp; ring⟩,⟨0,by simp [shift]⟩⟩
  · exact ⟨⟨0,by simp [shift]⟩,⟨-3*q,by simp [shift]; ring⟩⟩
  · exact ⟨⟨3*q,by simp [shift]; ring⟩,⟨-3*q,by simp [shift]; ring⟩⟩
  · exact ⟨⟨3*q-2*p,by simp [shift]; field_simp; ring⟩,⟨-6*q,by simp [shift]⟩⟩

def gridBox (D R : ℝ) : Set (Bool × ℤ × ℤ) :=
  let m : ℤ := ⌊2*D*R⌋
  univ ×ˢ (Icc (-m) m ×ˢ Icc (-m) m)

def gridMap (D : ℝ) (p : Bool × ℤ × ℤ) : Point → Point :=
  affine p.1 ((p.2.1:ℝ)/D) ((p.2.2:ℝ)/D)

theorem neighbor_subset_grid {D a R : ℝ} {K : Set Point} (hD : 0 < D)
    (ht : ∀ i, Grid D (shift a i).1 ∧ Grid D (shift a i).2)
    (hb : ∀ z ∈ K, |z.1| ≤ R ∧ |z.2| ≤ R) :
    Neighbors a K ⊆ gridMap D '' gridBox D R := by
  rintro h ⟨⟨n,hw⟩,p,hp,q,hq,heq⟩
  obtain ⟨b,x,y,hx,hy,rfl⟩ := grid_words ht hw
  have hpx := (hb p hp).1
  have hpy := (hb p hp).2
  have hqx := (hb q hq).1
  have hqy := (hb q hq).2
  have ex := congrArg Prod.fst heq
  have ey := congrArg Prod.snd heq
  have bx : |x| ≤ 2*R := by
    cases b <;> simp [affine,signed] at ex <;> rw [abs_le] at * <;> constructor <;> linarith
  have by' : |y| ≤ 2*R := by
    cases b <;> simp [affine,signed] at ey <;> rw [abs_le] at * <;> constructor <;> linarith
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw'⟩ := hy
  have bb (t : ℝ) (j : ℤ) (he : t*D = j) (ha : |t| ≤ 2*R) :
      j ∈ Icc (-⌊2*D*R⌋) ⌊2*D*R⌋ := by
    have h : |(j:ℝ)| ≤ 2*D*R := by
      rw [← he, abs_mul, abs_of_pos hD]
      convert mul_le_mul_of_nonneg_right ha hD.le using 1 <;> ring
    have hh := abs_le.mp h
    have hj : -j ≤ ⌊2*D*R⌋ := Int.le_floor.mpr (by push_cast; linarith [hh.1])
    exact ⟨by omega,Int.le_floor.mpr hh.2⟩
  refine ⟨(b,z,w),⟨mem_univ _,bb x z hz bx,bb y w hw' by'⟩,?_⟩
  simp only [gridMap, (div_eq_iff hD.ne').2 hz.symm, (div_eq_iff hD.ne').2 hw'.symm]

theorem gridBox_finite (D R : ℝ) : (gridBox D R).Finite :=
  Set.finite_univ.prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))

theorem rational_neighbors {a : ℝ} {K : Set Point} (hK : IsCompact K)
    (ha : ∃ q : ℚ, a = q) : (Neighbors a K).Finite := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Point)
  let D : ℝ := 6 * r.den
  have hD : 0 < D := by dsimp [D]; positivity
  have ht : ∀ i, Grid D (shift (r:ℝ) i).1 ∧ Grid D (shift (r:ℝ) i).2 := by
    intro i
    have hh : (r:ℝ) = (r.num:ℝ)/(r.den:ℝ) := Rat.cast_def r
    rw [hh]
    simpa [D] using shift_on_grid r.num (r.den:ℤ) (by exact_mod_cast r.den_nz) i
  apply ((gridBox_finite D R).image (gridMap D)).subset (neighbor_subset_grid hD ht ?_)
  intro z hz
  have hh := Metric.mem_closedBall.mp (hR hz)
  rw [Prod.dist_eq, max_le_iff] at hh
  simpa [Real.dist_eq] using hh

theorem ncard_product {X Y : Type*} (A : Set X) (B : Set Y) :
    (A ×ˢ B).ncard = A.ncard * B.ncard := by
  simp only [Set.ncard, Set.encard, ENat.card_congr (Equiv.Set.prod A B),
    ENat.card_prod, ENat.toNat_mul]

theorem neighbor_count (p q : ℤ) (hq : 0 < q) {K : Set Point} {R : ℝ}
    (hb : ∀ z ∈ K, |z.1| ≤ R ∧ |z.2| ≤ R) :
    let D : ℝ := 6*q
    (Neighbors ((p:ℝ)/q) K).ncard ≤ 2*(2*⌊2*D*R⌋ + 1 : ℤ).toNat^2 := by
  dsimp only
  let D : ℝ := 6*q
  let m : ℤ := ⌊2*D*R⌋
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hD : 0 < D := by dsimp [D]; positivity
  have hs := neighbor_subset_grid hD (shift_on_grid p q hq.ne') hb
  calc
    _ ≤ (gridMap D '' gridBox D R).ncard :=
      Set.ncard_le_ncard hs ((gridBox_finite D R).image _)
    _ ≤ (gridBox D R).ncard := Set.ncard_image_le (gridBox_finite D R)
    _ = _ := by
      change (univ ×ˢ (Icc (-m) m ×ˢ Icc (-m) m) : Set (Bool × ℤ × ℤ)).ncard =
        2*(2*m+1).toNat^2
      have hh : (Icc (-m) m).ncard = (2*m+1).toNat := by
        calc
          _ = ((Finset.Icc (-m) m : Finset ℤ) : Set ℤ).ncard :=
            congrArg Set.ncard (Finset.coe_Icc _ _).symm
          _ = _ := by
            rw [Set.ncard_coe_Finset, Int.card_Icc, show m+1-(-m)=2*m+1 by ring]
      calc
        _ = (univ : Set Bool).ncard * (Icc (-m) m ×ˢ Icc (-m) m).ncard :=
          ncard_product _ _
        _ = _ := by
          rw [Set.ncard_prod (s := Icc (-m) m) (t := Icc (-m) m), hh, Set.ncard_univ,
            Nat.card_eq_fintype_card]
          simp [pow_two, mul_assoc]

theorem finite_iff_rational_of_base {a : ℝ} {K : Set Point}
    (hK : IsCompact K) (hb : base ⊆ K) :
    (Neighbors a K).Finite ↔ ∃ q : ℚ, a = q := by
  refine ⟨?_,rational_neighbors hK⟩
  intro hf
  by_contra h
  have ha : Irrational a := fun ⟨r,hr⟩ => h ⟨r,hr.symm⟩
  obtain ⟨c,hc,hn⟩ := irrational_neighbors ha hb
  have hi : Function.Injective (fun n => reflection (c n)) := by
    intro n m he
    apply hc
    have hh := congrArg (fun g : Point → Point => (g (0,0)).1) he
    simpa [reflection,affine,signed] using hh
  exact (Set.infinite_range_of_injective hi) (hf.subset (by
    rintro _ ⟨n,rfl⟩
    exact (hn n).2.2.1))

open TopologicalSpace Metric in
def unionImages {X I : Type*} [MetricSpace X] [Fintype I] [Nonempty I]
    (g : I → X → X) (hg : ∀ i, Continuous (g i)) (K : NonemptyCompacts X) :
    NonemptyCompacts X :=
  ⟨⟨⋃ i, g i '' (K : Set X), isCompact_iUnion (fun i => K.isCompact.image (hg i))⟩,
    by obtain ⟨x,hx⟩ := K.nonempty
       let i : I := Classical.choice inferInstance
       exact ⟨g i x,mem_iUnion.2 ⟨i,mem_image_of_mem _ hx⟩⟩⟩

open TopologicalSpace Metric in
theorem unionImages_lip {X I : Type*} [MetricSpace X] [Fintype I] [Nonempty I]
    {g : I → X → X} {q : ℝ≥0} (hg : ∀ i, LipschitzWith q (g i)) :
    LipschitzWith q (unionImages g (fun i => (hg i).continuous)) := by
  apply LipschitzWith.of_dist_le_mul
  intro K L
  rw [NonemptyCompacts.dist_eq, NonemptyCompacts.dist_eq]
  have aux (S T : NonemptyCompacts X) :
      ∀ x ∈ ⋃ i, g i '' (S : Set X), ∃ y ∈ ⋃ i, g i '' (T : Set X),
        dist x y ≤ (q:ℝ) * hausdorffDist (S : Set X) (T : Set X) := by
    intro x hx
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨w,hw,he⟩ := T.isCompact.exists_infDist_eq_dist T.nonempty z
    refine ⟨g i w, mem_iUnion.mpr ⟨i,w,hw,rfl⟩, (hg i).dist_le_mul _ _ |>.trans ?_⟩
    rw [← he]
    apply mul_le_mul_of_nonneg_left _ q.coe_nonneg
    exact infDist_le_hausdorffDist_of_mem hz
      (hausdorffEdist_ne_top_of_nonempty_of_bounded S.nonempty T.nonempty
        S.isCompact.isBounded T.isCompact.isBounded)
  refine hausdorffDist_le_of_mem_dist (mul_nonneg q.coe_nonneg hausdorffDist_nonneg) (aux K L) ?_
  rw [hausdorffDist_comm (s := (K : Set X))]
  exact aux L K

open TopologicalSpace Metric in
theorem unique_invariant {X I : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Fintype I] [Nonempty I] {g : I → X → X} {q : ℝ≥0} (hq : q < 1)
    (hg : ∀ i, LipschitzWith q (g i)) :
    ∃! K : NonemptyCompacts X, (K : Set X) = ⋃ i, g i '' (K : Set X) := by
  letI : Inhabited X := ⟨Classical.choice inferInstance⟩
  let H := unionImages g (fun i => (hg i).continuous)
  have hh : ContractingWith q H := ⟨hq,unionImages_lip hg⟩
  let K := hh.fixedPoint H
  have hf : H K = K := hh.fixedPoint_isFixedPt
  refine ⟨K,congrArg (fun S : NonemptyCompacts X => (S : Set X)) hf.symm,?_⟩
  intro S hs
  apply hh.fixedPoint_unique
  exact SetLike.coe_injective hs.symm

/-- The change of coordinates diagonalizing the common linear part. -/
def shear : Point ≃ Point where
  toFun p := (p.1+p.2/2,p.2)
  invFun p := (p.1-p.2/2,p.2)
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp

theorem shear_cont : Continuous shear := by
  change Continuous (fun p : Point => (p.1+p.2/2,p.2))
  fun_prop

theorem shear_inv_cont : Continuous shear.symm := by
  change Continuous (fun p : Point => (p.1-p.2/2,p.2))
  fun_prop

instance : Nonempty Digit := ⟨.one⟩

def conjugate (a : ℝ) (i : Digit) (p : Point) : Point := shear (f a i (shear.symm p))

theorem conjugate_formula (a : ℝ) (i : Digit) (p : Point) :
    conjugate a i p =
      (signed (positive i) (-p.1/2)+(shift a i).1+(shift a i).2/2,
       signed (positive i) (p.2/2)+(shift a i).2) := by
  cases i <;> apply Prod.ext <;> simp [conjugate,shear,f,signed,positive] <;> ring

theorem conjugate_lip (a : ℝ) (i : Digit) : LipschitzWith (1/2) (conjugate a i) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [conjugate_formula, Prod.dist_eq, Real.dist_eq]
  rw [max_le_iff]
  have hf : |p.1-q.1| ≤ max |p.1-q.1| |p.2-q.2| := le_max_left _ _
  have hs : |p.2-q.2| ≤ max |p.1-q.1| |p.2-q.2| := le_max_right _ _
  cases i <;> simp only [positive,signed,if_true,if_false,Bool.false_eq_true,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] <;>
    constructor <;> rw [abs_le] <;> constructor <;>
    linarith [neg_abs_le (p.1-q.1),le_abs_self (p.1-q.1),
      neg_abs_le (p.2-q.2),le_abs_self (p.2-q.2)]

def Invariant (a : ℝ) (K : Set Point) : Prop := K = ⋃ i, f a i '' K

open TopologicalSpace in
theorem attractor_exists_unique (a : ℝ) :
    ∃! K : Set Point, IsCompact K ∧ K.Nonempty ∧ Invariant a K := by
  obtain ⟨S,hS,hu⟩ := unique_invariant (by exact_mod_cast (by norm_num : (1/2 : ℝ) < 1) : (1/2 : ℝ≥0) < 1) (conjugate_lip a)
  let K := shear.symm '' (S : Set Point)
  have hk : Invariant a K := by
    unfold Invariant
    conv_lhs => unfold K; rw [hS, image_iUnion]
    apply congrArg (fun s : Digit → Set Point => ⋃ i, s i)
    funext i
    rw [image_image, image_image]
    apply congrArg (fun g : Point → Point => g '' _)
    funext p
    simp [conjugate, Function.comp_def]
  refine ⟨K,⟨S.isCompact.image shear_inv_cont,S.nonempty.image _,hk⟩,?_⟩
  rintro T ⟨ht,hn,hi⟩
  let V : NonemptyCompacts Point := ⟨⟨shear '' T,ht.image shear_cont⟩,hn.image _⟩
  have hv : (V : Set Point) = ⋃ i, conjugate a i '' (V : Set Point) := by
    change shear '' T = ⋃ i, conjugate a i '' (shear '' T)
    conv_lhs => rw [hi, image_iUnion]
    apply congrArg (fun s : Digit → Set Point => ⋃ i, s i)
    funext i
    rw [image_image, image_image]
    apply congrArg (fun g : Point → Point => g '' _)
    funext p
    simp [conjugate, Function.comp_def]
  have hs' := congrArg (fun W : NonemptyCompacts Point => shear.symm '' (W : Set Point)) (hu V hv)
  change shear.symm '' (shear '' T) = K at hs'
  simpa [image_image, Function.comp_def] using hs'

theorem image_mem_invariant {a : ℝ} {K : Set Point} (h : Invariant a K)
    (i : Digit) {p : Point} (hp : p ∈ K) : f a i p ∈ K := by
  rw [h]
  exact mem_iUnion.mpr ⟨i,p,hp,rfl⟩

def vertical (i : Digit) (y : ℝ) : ℝ :=
  signed (positive i) (y/2) + (shift 0 i).2

theorem vertical_lip (i : Digit) : LipschitzWith (1/2) (vertical i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  cases i <;> norm_num [vertical,signed,positive,shift,Real.dist_eq] <;>
    rw [abs_le] <;> constructor <;> linarith [neg_abs_le (x-y),le_abs_self (x-y)]

open TopologicalSpace in
theorem vertical_projection {a : ℝ} {K : Set Point} (hc : IsCompact K)
    (hn : K.Nonempty) (hi : Invariant a K) : Prod.snd '' K = Icc (-1:ℝ) 0 := by
  obtain ⟨S,_,hu⟩ := unique_invariant (by exact_mod_cast (by norm_num : (1/2 : ℝ) < 1) : (1/2 : ℝ≥0) < 1) vertical_lip
  let Y : NonemptyCompacts ℝ := ⟨⟨Prod.snd '' K,hc.image continuous_snd⟩,hn.image _⟩
  let J : NonemptyCompacts ℝ := ⟨⟨Icc (-1) 0,isCompact_Icc⟩,⟨0,by norm_num⟩⟩
  have hY : (Y : Set ℝ) = ⋃ i, vertical i '' (Y : Set ℝ) := by
    change Prod.snd '' K = ⋃ i, vertical i '' (Prod.snd '' K)
    conv_lhs => rw [hi,image_iUnion]
    apply congrArg (fun s : Digit → Set ℝ => ⋃ i, s i)
    funext i
    rw [image_image,image_image]
    apply congrArg (fun g : Point → ℝ => g '' K)
    funext p
    cases i <;> rfl
  have hJ : (J : Set ℝ) = ⋃ i, vertical i '' (J : Set ℝ) := by
    ext y
    change (y ∈ Icc (-1:ℝ) 0) ↔ y ∈ ⋃ i, vertical i '' Icc (-1:ℝ) 0
    constructor
    · intro hy
      by_cases hh : y ≤ -1/2
      · exact mem_iUnion.mpr ⟨.two,2*y+1,⟨by linarith [hy.1],by linarith⟩,
          by norm_num [vertical,signed,positive,shift]; ring⟩
      · exact mem_iUnion.mpr ⟨.one,2*y,⟨by linarith,by linarith [hy.2]⟩,
          by norm_num [vertical,signed,positive,shift]⟩
    · intro hy
      obtain ⟨i,y,hy₀,rfl⟩ := mem_iUnion.mp hy
      have ⟨hl,hr⟩ := Set.mem_Icc.mp hy₀
      cases i <;> constructor <;> norm_num [vertical,signed,positive,shift] <;> linarith
  exact congrArg (fun W : NonemptyCompacts ℝ => (W : Set ℝ)) ((hu Y hY).trans (hu J hJ).symm)

def fiber (K : Set Point) (y : ℝ) : Set ℝ := {x | (x,y) ∈ K}

theorem fiber_compact {K : Set Point} (hc : IsCompact K) (y : ℝ) :
    IsCompact (fiber K y) := by
  have he : fiber K y = Prod.fst '' (K ∩ Prod.snd ⁻¹' {y}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,y),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨hz,he⟩,rfl⟩
      change z = y at he
      simpa [fiber,← he] using hz
  rw [he]
  exact (hc.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst

theorem fiber_nonempty {K : Set Point} {y : ℝ} (h : y ∈ Prod.snd '' K) :
    (fiber K y).Nonempty := by
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := h
  exact ⟨x,hz⟩

theorem scalar_lip (b : ℝ) : LipschitzWith (1/2) (fun x : ℝ => -x/2+b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  norm_num [Real.dist_eq]
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (x-y),le_abs_self (x-y)]

open TopologicalSpace in
theorem top_fiber {a : ℝ} {K : Set Point} (hc : IsCompact K)
    (hn : K.Nonempty) (hi : Invariant a K) : fiber K 0 = {2*a/3} := by
  have hy := vertical_projection hc hn hi
  have vb (p : Point) (hp : p ∈ K) : p.2 ∈ Icc (-1:ℝ) 0 := by
    rw [← hy]
    exact mem_image_of_mem _ hp
  let E : NonemptyCompacts ℝ := ⟨⟨fiber K 0,fiber_compact hc _⟩,
    fiber_nonempty (by rw [hy]; norm_num)⟩
  let P : NonemptyCompacts ℝ := ⟨⟨{2*a/3},isCompact_singleton⟩,singleton_nonempty _⟩
  let g : Unit → ℝ → ℝ := fun _ x => -x/2+a
  obtain ⟨S,_,hu⟩ := unique_invariant (by exact_mod_cast (by norm_num : (1/2 : ℝ) < 1) : (1/2 : ℝ≥0) < 1)
    (g := g) (fun _ => scalar_lip a)
  have hE : (E : Set ℝ) = ⋃ i, g i '' (E : Set ℝ) := by
    ext x
    constructor
    · intro hx
      change (x,0) ∈ K at hx
      rw [hi] at hx
      obtain ⟨i,p,hp,he⟩ := mem_iUnion.mp hx
      have hn' := vb p hp
      have hh := congrArg Prod.snd he
      have hx' := congrArg Prod.fst he
      cases i <;> norm_num [f, signed, positive, shift] at hh hx'
      · have hz : p.2 = 0 := by linarith
        exact mem_iUnion.mpr ⟨(),p.1,by change (p.1,0) ∈ K; rw [← hz]; exact hp,
          by dsimp [g]; rw [hz] at hx'; linarith⟩
      · linarith [hn'.2]
      · linarith [hn'.2]
      · linarith [hn'.1]
    · intro hx
      obtain ⟨_,y,hy',rfl⟩ := mem_iUnion.mp hx
      have hh := image_mem_invariant hi .one hy'
      simpa [E,fiber,g,f,signed,positive,shift] using hh
  have hP : (P : Set ℝ) = ⋃ i, g i '' (P : Set ℝ) := by
    ext x
    constructor
    · rintro (rfl : x = 2*a/3)
      exact mem_iUnion.mpr ⟨(),2*a/3,rfl,by dsimp [g]; ring⟩
    · intro hx
      obtain ⟨_,y,(rfl : y = 2*a/3),rfl⟩ := mem_iUnion.mp hx
      change -(2*a/3)/2+a = 2*a/3
      ring
  exact congrArg (fun W : NonemptyCompacts ℝ => (W : Set ℝ)) ((hu E hE).trans (hu P hP).symm)

def bottomMap : Fin 3 → ℝ → ℝ
  | 0 => fun x => -x/2+1/2
  | 1 => fun x => -x/2+1
  | 2 => fun _ => 1/2

theorem bottom_lip (i : Fin 3) : LipschitzWith (1/2) (bottomMap i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact scalar_lip _
  · exact scalar_lip _
  · change LipschitzWith (1/2) (fun _ : ℝ => (1/2:ℝ))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_self]
    positivity

open TopologicalSpace in
theorem bottom_fiber {a : ℝ} {K : Set Point} (hc : IsCompact K)
    (hn : K.Nonempty) (hi : Invariant a K) : fiber K (-1) = Icc (0:ℝ) 1 := by
  have hy := vertical_projection hc hn hi
  have ht := top_fiber hc hn hi
  have vb (p : Point) (hp : p ∈ K) : p.2 ∈ Icc (-1:ℝ) 0 := by
    rw [← hy]
    exact mem_image_of_mem _ hp
  let E : NonemptyCompacts ℝ := ⟨⟨fiber K (-1),fiber_compact hc _⟩,
    fiber_nonempty (by rw [hy]; norm_num)⟩
  let J : NonemptyCompacts ℝ := ⟨⟨Icc 0 1,isCompact_Icc⟩,⟨0,by norm_num⟩⟩
  obtain ⟨S,_,hu⟩ := unique_invariant (by exact_mod_cast (by norm_num : (1/2 : ℝ) < 1) : (1/2 : ℝ≥0) < 1) bottom_lip
  have hE : (E : Set ℝ) = ⋃ i, bottomMap i '' (E : Set ℝ) := by
    ext x
    constructor
    · intro hx
      change (x,-1) ∈ K at hx
      rw [hi] at hx
      obtain ⟨i,p,hp,he⟩ := mem_iUnion.mp hx
      have hn' := vb p hp
      have hh := congrArg Prod.snd he
      have hx' := congrArg Prod.fst he
      cases i <;> norm_num [f,signed,positive,shift] at hh hx'
      · linarith [hn'.1]
      · have hz : p.2 = -1 := by linarith
        refine mem_iUnion.mpr ⟨0,p.1,by change (p.1,-1) ∈ K; rw [← hz]; exact hp,?_⟩
        change -p.1/2+1/2 = x
        rw [hz] at hx'
        linarith
      · have hz : p.2 = -1 := by linarith
        refine mem_iUnion.mpr ⟨1,p.1,by change (p.1,-1) ∈ K; rw [← hz]; exact hp,?_⟩
        change -p.1/2+1 = x
        rw [hz] at hx'
        linarith
      · have hz : p.2 = 0 := by linarith
        have hmem : p.1 ∈ fiber K 0 := by change (p.1,0) ∈ K; rw [← hz]; exact hp
        have hxx : p.1 = 2*a/3 := by rwa [ht] at hmem
        obtain ⟨z,hz'⟩ := E.nonempty
        refine mem_iUnion.mpr ⟨2,z,hz',?_⟩
        change 1/2 = x
        rw [hz,hxx] at hx'
        linarith
    · intro hx
      obtain ⟨i,y,hy',rfl⟩ := mem_iUnion.mp hx
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl|rfl
      · have hh := image_mem_invariant hi .two hy'
        change (bottomMap 0 y,-1) ∈ K
        convert hh using 1 <;> apply Prod.ext <;> norm_num [bottomMap,f,signed,positive,shift] <;> ring
      · have hh := image_mem_invariant hi .three hy'
        change (bottomMap 1 y,-1) ∈ K
        convert hh using 1 <;> apply Prod.ext <;> norm_num [bottomMap,f,signed,positive,shift] <;> ring
      · have hp : (2*a/3,0) ∈ K := by change 2*a/3 ∈ fiber K 0; simp [ht]
        have hh := image_mem_invariant hi .four hp
        change (bottomMap 2 y,-1) ∈ K
        convert hh using 1 <;> apply Prod.ext <;> norm_num [bottomMap,f,signed,positive,shift] <;> ring
  have hJ : (J : Set ℝ) = ⋃ i, bottomMap i '' (J : Set ℝ) := by
    ext x
    change x ∈ Icc (0:ℝ) 1 ↔ x ∈ ⋃ i, bottomMap i '' Icc (0:ℝ) 1
    constructor
    · intro hx
      by_cases h : x ≤ 1/2
      · exact mem_iUnion.mpr ⟨0,1-2*x,⟨by linarith,by linarith [hx.1]⟩,
          by change -(1-2*x)/2+1/2=x; ring⟩
      · exact mem_iUnion.mpr ⟨1,2-2*x,⟨by linarith [hx.2],by linarith⟩,
          by change -(2-2*x)/2+1=x; ring⟩
    · intro hx
      obtain ⟨i,x,hx₀,rfl⟩ := mem_iUnion.mp hx
      have ⟨hl,hr⟩ := Set.mem_Icc.mp hx₀
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl|rfl <;> constructor <;> change _ ≤ _ <;>
        norm_num [bottomMap] <;> linarith
  exact congrArg (fun W : NonemptyCompacts ℝ => (W : Set ℝ)) ((hu E hE).trans (hu J hJ).symm)

def attractor (a : ℝ) : Set Point := (attractor_exists_unique a).exists.choose

theorem attractor_spec (a : ℝ) :
    IsCompact (attractor a) ∧ (attractor a).Nonempty ∧ Invariant a (attractor a) :=
  (attractor_exists_unique a).exists.choose_spec

theorem attractor_base (a : ℝ) : base ⊆ attractor a := by
  have ⟨hc,hn,hi⟩ := attractor_spec a
  rintro _ ⟨x,hx,rfl⟩
  change x ∈ fiber (attractor a) (-1)
  rwa [bottom_fiber hc hn hi]

/-- Theorem 1.1: classification of the specific four-map IFS for every real parameter. -/
theorem finite_type_iff_rational (a : ℝ) :
    (Neighbors a (attractor a)).Finite ↔ ∃ q : ℚ, a = q :=
  finite_iff_rational_of_base (attractor_spec a).1 (attractor_base a)

/-- The irrational case includes a witnessed intersection segment for every map. -/
theorem irrational_attractor_neighbors {a : ℝ} (ha : Irrational a) :
    ∃ c : ℕ → ℝ, Function.Injective c ∧ ∀ n, c n ∈ Ioo 0 2 ∧ Irrational (c n) ∧
      reflection (c n) ∈ Neighbors a (attractor a) ∧
      segment (c n) ⊆ attractor a ∩ reflection (c n) '' attractor a :=
  irrational_neighbors ha (attractor_base a)


def linear (p : Point) : Point := (-(p.1+p.2)/2,p.2/2)
def sqdist (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def euclideanRatio : ℝ := (1+Real.sqrt 5)/4

theorem linear_square (p : Point) : linear (linear p) = (p.1/4,p.2/4) := by
  apply Prod.ext <;> simp [linear] <;> ring

theorem euclideanRatio_bounds : 0 < euclideanRatio ∧ euclideanRatio < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5:ℝ)
  unfold euclideanRatio
  constructor
  · positivity
  · nlinarith

theorem euclidean_contraction (a : ℝ) (i : Digit) (p q : Point) :
    sqdist (f a i p) (f a i q) ≤ euclideanRatio^2 * sqdist p q := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5:ℝ)
  have hh := mul_nonneg (show 0 ≤ 1+Real.sqrt 5 by positivity)
    (sq_nonneg ((p.1-q.1)-(Real.sqrt 5-1)/2*(p.2-q.2)))
  have factored (x y : ℝ) :
      8 * (euclideanRatio^2*(x^2+y^2)-((x+y)/2)^2-(y/2)^2) =
        (1+Real.sqrt 5)*(x-(Real.sqrt 5-1)/2*y)^2 := by
    unfold euclideanRatio
    linear_combination ((x^2)/2 + x*y + (3-Real.sqrt 5)*y^2/4) * hs
  have hf : sqdist (f a i p) (f a i q) = (((p.1-q.1)+(p.2-q.2))/2)^2+((p.2-q.2)/2)^2 := by
    cases i <;> simp [sqdist,f,signed,positive,shift] <;> ring
  rw [hf]
  unfold sqdist
  linarith only [factored (p.1-q.1) (p.2-q.2), hh]

theorem zero_parameter_triangle :
    attractor 0 = {p : Point | 0 ≤ p.1 ∧ p.1 ≤ -p.2 ∧ -p.2 ≤ 1} := by
  let T : Set Point := {p | 0 ≤ p.1 ∧ p.1 ≤ -p.2 ∧ -p.2 ≤ 1}
  have hc : IsCompact T := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_snd.neg).inter
          (isClosed_le continuous_snd.neg continuous_const))
    · apply Metric.isBounded_closedBall (x := (0:Point)) (r := 1) |>.subset
      intro p hp
      rcases hp with ⟨h₁,h₂,h₃⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
      simp only [Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, abs_le]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hi : Invariant 0 T := by
    ext p
    constructor
    · intro hp
      have ⟨h₁,h₂,h₃⟩ := hp
      have aux (i : Digit) (hx : (f 0 i).symm p ∈ T) : p ∈ ⋃ j, f 0 j '' T :=
        mem_iUnion.mpr ⟨i,_,hx,Equiv.apply_symm_apply _ _⟩
      by_cases h : -(1/2:ℝ) ≤ p.2
      · apply aux .one
        change 0 ≤ _ ∧ _ ≤ -_ ∧ -_ ≤ (1:ℝ)
        norm_num [f, shift, signed, positive]
        exact ⟨by linarith,by linarith,by linarith⟩
      · by_cases h' : p.1 ≥ 1/2
        · apply aux .three
          change 0 ≤ _ ∧ _ ≤ -_ ∧ -_ ≤ (1:ℝ)
          norm_num [f, shift, signed, positive]
          exact ⟨by linarith,by linarith,by linarith⟩
        · by_cases h'' : p.1 + p.2 ≥ -(1/2:ℝ)
          · apply aux .four
            change 0 ≤ _ ∧ _ ≤ -_ ∧ -_ ≤ (1:ℝ)
            norm_num [f, shift, signed, positive]
            exact ⟨by linarith,by linarith,by linarith⟩
          · apply aux .two
            change 0 ≤ _ ∧ _ ≤ -_ ∧ -_ ≤ (1:ℝ)
            norm_num [f, shift, signed, positive]
            exact ⟨by linarith,by linarith,by linarith⟩
    · intro hp
      obtain ⟨i,p,hp₀,rfl⟩ := mem_iUnion.mp hp
      have ⟨h₁,h₂,h₃⟩ := hp₀
      cases i <;> change 0 ≤ _ ∧ _ ≤ -_ ∧ -_ ≤ (1:ℝ) <;>
        norm_num [f, shift, signed, positive] <;>
        exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨S,_,hu⟩ := attractor_exists_unique 0
  exact (hu _ (attractor_spec 0)).trans (hu T ⟨hc,⟨(0,0),by norm_num [T]⟩,hi⟩).symm


def euclideanDist (p q : Point) : ℝ :=
  dist ((WithLp.equiv 2 Point).symm p) ((WithLp.equiv 2 Point).symm q)

theorem euclideanDist_formula (p q : Point) : euclideanDist p q = Real.sqrt (sqdist p q) := by
  rw [euclideanDist, WithLp.prod_dist_eq_of_L2]
  simp [Real.dist_eq, sqdist]

theorem euclidean_lip (a : ℝ) (i : Digit) (p q : Point) :
    euclideanDist (f a i p) (f a i q) ≤ euclideanRatio * euclideanDist p q := by
  simp only [euclideanDist_formula]
  have hr := euclideanRatio_bounds.1.le
  calc
    _ ≤ Real.sqrt (euclideanRatio^2 * sqdist p q) :=
      Real.sqrt_le_sqrt (euclidean_contraction a i p q)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

def maxShift (a : ℝ) : ℝ :=
  max (euclideanDist (shift a .one) 0) (max (euclideanDist (shift a .two) 0)
    (max (euclideanDist (shift a .three) 0) (euclideanDist (shift a .four) 0)))

theorem shift_le_max (a : ℝ) (i : Digit) :
    euclideanDist (shift a i) 0 ≤ maxShift a := by
  unfold maxShift
  cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem explicit_radius (a : ℝ) {p : Point} (hp : p ∈ attractor a) :
    euclideanDist p 0 ≤ maxShift a / (1-euclideanRatio) := by
  have ⟨hc,hn,hi⟩ := attractor_spec a
  let g : Point → ℝ := fun z => euclideanDist z 0
  have hg : Continuous g := by
    simp only [g,euclideanDist_formula,sqdist]
    fun_prop
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn hg.continuousOn
  have hmax : ∀ z ∈ attractor a, g z ≤ g x := fun z hz => hm hz
  have hx' := hx
  rw [hi] at hx'
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hx'
  have hf0 : f a i 0 = shift a i := by
    cases i <;> apply Prod.ext <;> norm_num [f,signed,positive]
  have hbound : g x ≤ euclideanRatio * g x + maxShift a := by
    calc
      g x = euclideanDist (f a i y) 0 := by rw [he]
      _ ≤ euclideanDist (f a i y) (f a i 0) + euclideanDist (f a i 0) 0 :=
        dist_triangle _ _ _
      _ ≤ euclideanRatio * g y + maxShift a := by
        rw [hf0] at ⊢
        apply add_le_add
        · rw [← hf0]
          exact euclidean_lip a i y 0
        · exact shift_le_max _ _
      _ ≤ euclideanRatio * g x + maxShift a :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hmax _ hy)
          euclideanRatio_bounds.1.le) _
  apply (hmax _ hp).trans
  apply (le_div_iff₀ (sub_pos.mpr euclideanRatio_bounds.2)).2
  linarith only [hbound]

theorem coordinate_le_euclidean (p : Point) :
    |p.1| ≤ euclideanDist p 0 ∧ |p.2| ≤ euclideanDist p 0 := by
  rw [euclideanDist_formula]
  simp only [sqdist,Prod.fst_zero,Prod.snd_zero,sub_zero]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Theorem 4.2: the lattice cardinality bound, with radius measured in the Euclidean metric. -/
theorem attractor_neighbor_count (p q : ℤ) (hq : 0 < q) {R : ℝ}
    (hR : ∀ z ∈ attractor ((p:ℝ)/q), euclideanDist z 0 ≤ R) :
    let D : ℝ := 6*q
    (Neighbors ((p:ℝ)/q) (attractor ((p:ℝ)/q))).ncard ≤
      2*(2*⌊2*D*R⌋ + 1 : ℤ).toNat^2 :=
  neighbor_count p q hq fun z hz =>
    ⟨(coordinate_le_euclidean z).1.trans (hR z hz),
      (coordinate_le_euclidean z).2.trans (hR z hz)⟩

theorem infinitely_many_segment_neighbors {a : ℝ} (ha : Irrational a) :
    {h ∈ Neighbors a (attractor a) | ∃ l r : ℝ, l < r ∧
      (fun x : ℝ => (x,-1)) '' Icc l r ⊆ attractor a ∩ h '' attractor a}.Infinite := by
  obtain ⟨c,hc,hn⟩ := irrational_attractor_neighbors ha
  have hi : Function.Injective (fun n => reflection (c n)) := by
    intro n m he
    apply hc
    have hh := congrArg (fun g : Point → Point => (g (0,0)).1) he
    simpa [reflection,affine,signed] using hh
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  obtain ⟨hb,_,hm,hs⟩ := hn n
  obtain ⟨he,hp⟩ := segment_length hb
  exact ⟨hm,_,_,by linarith,hs⟩

theorem irrational_example : Irrational (Real.sqrt 2 / 10) := by
  have h := irrational_sqrt_two.div_natCast (m := 10) (by decide)
  simpa using h

theorem irrational_example_first_three :
    let c : ℝ := 1 + 8*(Real.sqrt 2/10)/3
    orbit c 0 = 1+4*Real.sqrt 2/15 ∧ orbit c 1 = 2-8*Real.sqrt 2/15 ∧
      orbit c 2 = 16*Real.sqrt 2/15 := by
  dsimp only
  have hp := Real.sqrt_nonneg (2:ℝ)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl : 0 < Real.sqrt (2:ℝ) := by positivity
  have hu : Real.sqrt (2:ℝ) < 15/8 := by nlinarith
  simp only [orbit, next, if_neg (by linarith only [hl] :
    ¬1+8*(Real.sqrt 2/10)/3 < 1), if_neg (by linarith only [hu] :
    ¬4-2*(1+8*(Real.sqrt 2/10)/3) < 1)]
  constructor
  · ring
  · constructor <;> ring

theorem conjugate_euclidean_similarity (a : ℝ) (i : Digit) (p q : Point) :
    euclideanDist (conjugate a i p) (conjugate a i q) = (1/2)*euclideanDist p q := by
  simp only [euclideanDist_formula]
  have h : sqdist (conjugate a i p) (conjugate a i q) = (1/2:ℝ)^2*sqdist p q := by
    simp only [conjugate_formula, sqdist]
    cases i <;> simp [signed,positive] <;> ring
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]

theorem equal_length_relative_affine (a : ℝ) (u v : List Digit) (h : u.length = v.length) :
    ∃ b x y, relative a u v = affine b x y := by
  obtain ⟨b,x,y,_,_,hr⟩ := grid_words (D := 0) (a := a)
    (fun i => ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩)
    (show Words a u.length (relative a u v) from ⟨u,v,rfl,h.symm,rfl⟩)
  exact ⟨b,x,y,hr⟩

theorem euclidean_ratio_sharp (a : ℝ) (i : Digit) :
    ∃ p : Point, p ≠ 0 ∧ euclideanDist (f a i p) (f a i 0) =
      euclideanRatio * euclideanDist p 0 := by
  let p : Point := ((Real.sqrt 5-1)/2,1)
  refine ⟨p,fun h => by have hh := congrArg Prod.snd h; norm_num [p] at hh,?_⟩
  simp only [euclideanDist_formula]
  have hh : sqdist (f a i p) (f a i 0) = euclideanRatio^2 * sqdist p 0 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    cases i <;> simp [p,sqdist,f,signed,positive,shift,euclideanRatio] <;>
      linear_combination (-(Real.sqrt 5)^2/64 - 3/64) * hs
  rw [hh,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq euclideanRatio_bounds.1.le]

theorem zero_parameter_finite :
    (Neighbors 0 (attractor 0)).Finite :=
  (finite_type_iff_rational 0).2 ⟨0,by norm_num⟩

/-- Relative maps are transported by conjugacy, along with their witnessed overlap. -/
theorem conjugation_preserves_overlap (e : Point ≃ Point) (K : Set Point) (h : Point → Point) :
    ((e '' K) ∩ (fun z => e (h (e.symm z))) '' (e '' K)).Nonempty ↔
      (K ∩ h '' K).Nonempty := by
  constructor
  · rintro ⟨_, ⟨p,hp,rfl⟩,z,⟨q,hq,rfl⟩,he⟩
    refine ⟨p,hp,q,hq,e.injective ?_⟩
    simpa using he
  · rintro ⟨_,hp,q,hq,rfl⟩
    exact ⟨e (h q),⟨h q,hp,rfl⟩,e q,⟨q,hq,rfl⟩,by simp⟩

def conjugatedRelative (e : Point ≃ Point) (h : Point → Point) : Point → Point :=
  fun z => e (h (e.symm z))

theorem conjugatedRelative_injective (e : Point ≃ Point) :
    Function.Injective (conjugatedRelative e) := by
  intro h g he
  funext p
  apply e.injective
  have hp := congrFun he (e p)
  simpa [conjugatedRelative] using hp

theorem conjugation_preserves_finite_type (e : Point ≃ Point) (a : ℝ) (K : Set Point) :
    {h : Point → Point |
        (∃ n g, Words a (n+1) g ∧ h = conjugatedRelative e g) ∧
        ((e '' K) ∩ h '' (e '' K)).Nonempty}.Finite ↔ (Neighbors a K).Finite := by
  have he :
      {h : Point → Point |
        (∃ n g, Words a (n+1) g ∧ h = conjugatedRelative e g) ∧
        ((e '' K) ∩ h '' (e '' K)).Nonempty} = conjugatedRelative e '' Neighbors a K := by
    ext h
    constructor
    · rintro ⟨⟨n,g,hw,rfl⟩,hi⟩
      exact ⟨g,⟨⟨n,hw⟩,(conjugation_preserves_overlap e K g).1 hi⟩,rfl⟩
    · rintro ⟨g,⟨⟨n,hw⟩,hi⟩,rfl⟩
      exact ⟨⟨n,g,hw,rfl⟩,(conjugation_preserves_overlap e K g).2 hi⟩
  rw [he]
  exact Set.finite_image_iff (conjugatedRelative_injective e).injOn

end SlidingIFS

#print axioms SlidingIFS.finite_type_iff_rational
#print axioms SlidingIFS.irrational_attractor_neighbors
#print axioms SlidingIFS.attractor_neighbor_count
#print axioms SlidingIFS.infinitely_many_segment_neighbors
