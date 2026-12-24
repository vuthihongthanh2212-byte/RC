import SlidingTiles.RC0000004

/-!
# RC-0000005. Transitive subdivisions

Theorem 4: on which levels does the symmetry group of the subdivided tiling act transitively?
-/

open Set
noncomputable section
namespace SlidingIFS

/-- The subdivision is transitive on level `n`: the maps `S(X) = ±X + v` with `S F_n = F_n`
act transitively on `F_n`. -/
def TransitiveOn (a : ℝ) (n : ℕ) : Prop :=
  ∀ φ ∈ Level a n, ∀ ψ ∈ Level a n, ∃ S : Point → Point,
    (∃ b x y, S = affine b x y) ∧ (fun χ => S ∘ χ) '' Level a n = Level a n ∧ S ∘ φ = ψ

theorem R_comp (a : ℝ) (b b' : Bool) (i j : ℤ) :
    ∃ b'' l, ∀ p, R a b i (R a b' j p) = R a b'' l p := by
  cases b <;> cases b'
  · exact ⟨true,i-j,fun p => by
      simp only [R_true, R_false]; apply Prod.ext <;> push_cast <;> ring⟩
  · exact ⟨false,i-j,fun p => by
      simp only [R_true, R_false]; apply Prod.ext <;> push_cast <;> ring⟩
  · exact ⟨false,i+j,fun p => by
      simp only [R_true, R_false]; apply Prod.ext <;> push_cast <;> ring⟩
  · exact ⟨true,i+j,fun p => by
      simp only [R_true]; apply Prod.ext <;> push_cast <;> ring⟩

theorem R_inv (a : ℝ) (b : Bool) (i : ℤ) :
    ∃ l, (∀ p, R a b l (R a b i p) = p) ∧ ∀ p, R a b i (R a b l p) = p := by
  cases b
  · exact ⟨i,fun p => by simp [R_false],fun p => by simp [R_false]⟩
  · exact ⟨-i,fun p => by simp [R_true],fun p => by simp [R_true]⟩

/-- If all offsets agree, the rows are `φ τ_(tD,-t) R` for a fixed `D`. -/
theorem equal_offsets_rel {a : ℝ} {n : ℕ} (h : ∀ k l, off a n k = off a n l) :
    ∃ D : ℝ, ∀ k t : ℤ, ∃ i : ℤ, ∀ p,
      rowMap a n (k+t) p = rowMap a n k (p.1+t*D+i,p.2-t) := by
  obtain ⟨D,_,hD⟩ := consecutive a n 0
  refine ⟨D,fun k t => ?_⟩
  have step (l : ℤ) : ∃ i : ℤ, ∀ p, rowMap a n (l+1) p = rowMap a n l (p.1+D+i,p.2-1) := by
    obtain ⟨d,hd,ho⟩ := consecutive a n l
    rw [h _ (0+1), ← hD] at ho
    obtain ⟨i,hi⟩ := circ_eq.1 ho
    refine ⟨i,fun p => ?_⟩
    rw [hd]
    congr 2; linarith
  induction t using Int.induction_on with
  | hz => exact ⟨0,fun p => by simp⟩
  | hp t ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨i',hi'⟩ := step (k+t)
    refine ⟨i+i',fun p => ?_⟩
    rw [← add_assoc, hi', hi]
    congr 1
    apply Prod.ext <;> push_cast <;> ring
  | hn t ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨i',hi'⟩ := step (k+(-t-1))
    refine ⟨i-i',fun p => ?_⟩
    have h₁ := hi' (p.1-D-i',p.2+1)
    rw [show k+(-(t:ℤ)-1)+1 = k+-t by ring, hi] at h₁
    have h₂ : ((p.1-D-i'+D+i',p.2+1-1) : Point) = p := by
      apply Prod.ext <;> simp only <;> ring
    simp only at h₁
    rw [h₂] at h₁
    rw [← h₁]
    congr 1
    apply Prod.ext <;> push_cast <;> ring

/-- The map which carries row `k` to row `l` by an element of the row group. -/
def carry (a : ℝ) (n : ℕ) (k l : ℤ) (b : Bool) (r : ℤ) : Point → Point :=
  fun p => rowMap a n l (R a b r ((rowMap a n k).symm p))

theorem carry_affine (a : ℝ) (n : ℕ) (k l : ℤ) (b : Bool) (r : ℤ) :
    ∃ x y, carry a n k l b r = affine b x y := by
  obtain ⟨ξ,hξ⟩ := rowMap_X a n k
  obtain ⟨η,hη⟩ := rowMap_X a n l
  have h2 : (2:ℝ)^n ≠ 0 := by positivity
  have main : ∀ p, ∃ q, p = rowMap a n k q ∧ (rowMap a n k).symm p = q :=
    fun p => ⟨(rowMap a n k).symm p,by simp,rfl⟩
  cases b
  · refine ⟨(-1/2)^n*(cc a+r-1/2)+ξ+η-(-1-k-l)/2^n/2,(-1-k-l)/2^n,?_⟩
    funext p
    obtain ⟨q,rfl,hq⟩ := main p
    have h₁ := hξ q
    have h₂ := hη (R a false r q)
    have h₃ := rowMap_snd a n k q
    have h₄ := rowMap_snd a n l (R a false r q)
    have h₅ : (carry a n k l false r (rowMap a n k q)) = rowMap a n l (R a false r q) := by
      simp [carry]
    rw [h₅]
    simp only [X, R_false] at h₁ h₂ h₄ ⊢
    have hy : (rowMap a n l (cc a+r-q.1,-1-q.2)).2 =
        -(rowMap a n k q).2+(-1-k-l)/2^n := by rw [h₄, h₃]; field_simp; ring
    apply Prod.ext
    · simp only [affine, signed, Bool.false_eq_true, if_false]
      linear_combination h₂+h₁-hy/2
    · simpa [affine, signed] using hy
  · refine ⟨(-1/2)^n*r-ξ+η-(k-l)/2^n/2,(k-l)/2^n,?_⟩
    funext p
    obtain ⟨q,rfl,hq⟩ := main p
    have h₁ := hξ q
    have h₂ := hη (R a true r q)
    have h₃ := rowMap_snd a n k q
    have h₄ := rowMap_snd a n l (R a true r q)
    have h₅ : (carry a n k l true r (rowMap a n k q)) = rowMap a n l (R a true r q) := by
      simp [carry]
    rw [h₅]
    simp only [X, R_true] at h₁ h₂ h₄ ⊢
    have hy : (rowMap a n l (q.1+r,q.2)).2 =
        (rowMap a n k q).2+(k-l)/2^n := by rw [h₄, h₃]; ring
    apply Prod.ext
    · simp only [affine, signed, if_true]
      linear_combination h₂-h₁-hy/2
    · simpa [affine, signed] using hy

theorem carry_level {a : ℝ} {n : ℕ} (h : ∀ k l, off a n k = off a n l) (k l : ℤ) (b : Bool)
    (r : ℤ) {χ : Point → Point} (hχ : χ ∈ Level a n) : carry a n k l b r ∘ χ ∈ Level a n := by
  obtain ⟨D,hD⟩ := equal_offsets_rel h
  rw [level_eq_rows] at hχ
  obtain ⟨m,b',j,rfl⟩ := hχ
  obtain ⟨i,hi⟩ := hD k (m-k)
  rw [add_sub_cancel] at hi
  have h₀ (p : Point) : carry a n k l b r (rowMap a n m p) =
      rowMap a n l (R a b r (p.1+((m-k : ℤ):ℝ)*D+i,p.2-((m-k : ℤ):ℝ))) := by
    simp only [carry]; rw [hi]; simp
  suffices hs : ∃ m' i', ∀ p, carry a n k l b r (rowMap a n m p) =
      rowMap a n m' (R a b i' p) by
    obtain ⟨m',i',hs⟩ := hs
    obtain ⟨b'',l',hc⟩ := R_comp a b b' i' j
    have : carry a n k l b r ∘ (rowMap a n m ∘ R a b' j) = rowMap a n m' ∘ R a b'' l' := by
      funext p
      simp only [Function.comp]
      rw [hs, hc]
    rw [this]
    exact rowMap_R_mem a n m' b'' l'
  cases b
  · obtain ⟨i',hi'⟩ := hD l (-(m-k))
    refine ⟨l+-(m-k),r-i-i',fun p => ?_⟩
    rw [h₀, hi']
    congr 1
    simp only [R_false]
    apply Prod.ext <;> push_cast <;> ring
  · obtain ⟨i',hi'⟩ := hD l (m-k)
    refine ⟨l+(m-k),i+r-i',fun p => ?_⟩
    rw [h₀, hi']
    congr 1
    simp only [R_true]
    apply Prod.ext <;> push_cast <;> ring

/-- First part of the proof of Theorem 4: the subdivision is transitive on level `n` if and
only if all lines on this level have the same offset. -/
theorem transitive_iff_offsets (a : ℝ) (n : ℕ) :
    TransitiveOn a n ↔ ∀ k l, off a n k = off a n l := by
  constructor
  · intro h
    suffices hs : ∀ k l, off a n (k+1) = off a n (l+1) by
      intro k l
      simpa using hs (k-1) (l-1)
    intro k l
    obtain ⟨S,_,hS,he⟩ := h _ (rowMap_R_mem a n k true 0) _ (rowMap_R_mem a n l true 0)
    obtain ⟨d,hd,ho⟩ := consecutive a n k
    obtain ⟨d',hd',ho'⟩ := consecutive a n l
    have hm : S ∘ (rowMap a n (k+1) ∘ R a true 0) ∈ Level a n := by
      rw [← hS]; exact ⟨_,rowMap_R_mem a n (k+1) true 0,rfl⟩
    rw [level_eq_rows] at hm
    obtain ⟨l',b,j,hj⟩ := hm
    have key (p : Point) : rowMap a n l (p.1+d,p.2-1) = rowMap a n l' (R a b j p) := by
      have h₁ := congrFun hj p
      have h₂ := congrFun he (p.1+d,p.2-1)
      simp only [Function.comp, R_true, Int.cast_zero, add_zero, hd] at h₁ h₂
      rw [← h₁, ← h₂]
    have h2 : (2:ℝ)^n ≠ 0 := by positivity
    have y₀ := congrArg Prod.snd (key (0,0))
    have y₁ := congrArg Prod.snd (key (0,1))
    rw [rowMap_snd, rowMap_snd, div_left_inj' h2] at y₀ y₁
    cases b
    · simp only [R_false] at y₀ y₁
      exfalso; linarith
    · simp only [R_true] at y₀ y₁
      have : l' = l+1 := by
        have : (l':ℝ) = ((l+1 : ℤ):ℝ) := by push_cast; linarith
        exact_mod_cast this
      subst this
      have hx := key (0,0)
      rw [hd', R_true] at hx
      have := congrArg Prod.fst ((rowMap a n l).injective hx)
      simp only at this
      rw [← ho, ← ho']
      exact circ_eq.2 ⟨j,by linarith⟩
  · intro h φ hφ ψ hψ
    rw [level_eq_rows] at hφ hψ
    obtain ⟨k,b,i,rfl⟩ := hφ
    obtain ⟨l,b',i',rfl⟩ := hψ
    obtain ⟨i₁,hi₁,_⟩ := R_inv a b i
    obtain ⟨c,r,hc⟩ := R_comp a b' b i' i₁
    obtain ⟨x,y,hxy⟩ := carry_affine a n k l c r
    refine ⟨carry a n k l c r,⟨c,x,y,hxy⟩,?_,?_⟩
    · apply Subset.antisymm
      · rintro _ ⟨χ,hχ,rfl⟩
        exact carry_level h k l c r hχ
      · intro χ hχ
        obtain ⟨r',_,hr'⟩ := R_inv a c r
        refine ⟨carry a n l k c r' ∘ χ,carry_level h l k c r' hχ,?_⟩
        funext p
        simp [carry, hr']
    · funext p
      simp only [Function.comp, carry, Equiv.symm_apply_apply]
      rw [← hc, hi₁]

theorem trans_zero (a : ℝ) : TransitiveOn a 0 :=
  (transitive_iff_offsets a 0).2 fun _ _ => rfl

theorem trans_one (a : ℝ) : TransitiveOn a 1 ↔ ∃ z : ℤ, 4*a = z := by
  rw [transitive_iff_offsets]
  have h₁ (k : ℤ) (hk : k % 2 = 1) : off a 1 k = ((8*a/3 : ℝ) : Circ) := by
    rw [off, if_pos hk, e]; simp
  have h₀ (k : ℤ) (hk : ¬ k % 2 = 1) : off a 1 k = ((-4*a/3 : ℝ) : Circ) := by
    rw [off, if_neg hk, off, ← AddCircle.coe_zsmul]; congr 1; simp [cc]; ring
  constructor
  · intro h
    have := h 1 0
    rw [h₁ 1 (by norm_num), h₀ 0 (by norm_num)] at this
    obtain ⟨z,hz⟩ := circ_eq.1 this
    exact ⟨z,by linarith⟩
  · rintro ⟨z,hz⟩
    have he : ((8*a/3 : ℝ) : Circ) = ((-4*a/3 : ℝ) : Circ) := circ_eq.2 ⟨z,by linarith⟩
    intro k l
    by_cases hk : k % 2 = 1 <;> by_cases hl : l % 2 = 1
    · rw [h₁ k hk, h₁ l hl]
    · rw [h₁ k hk, h₀ l hl, he]
    · rw [h₀ k hk, h₁ l hl, he]
    · rw [h₀ k hk, h₀ l hl]

theorem trans_ge_two (a : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    TransitiveOn a n ↔ ∃ z : ℤ, 8*a = z := by
  rw [transitive_iff_offsets]
  constructor
  · intro h
    have := h (2^0*(2*0+1)) (2^1*(2*0+1))
    rw [ruler a (by omega) 0, ruler a (by omega) 0, e, e] at this
    obtain ⟨z,hz⟩ := circ_eq.1 this
    exact ⟨z,by simp at hz; linarith⟩
  · rintro ⟨z,hz⟩
    have he (j : ℕ) : e a j = e a 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← ih, e, e]
        refine circ_eq.2 ⟨-(-2)^j*z,?_⟩
        push_cast
        rw [← hz, pow_succ]; ring
    intro k l
    obtain ⟨i,_,hi⟩ := off_mem a hn k
    obtain ⟨j,_,hj⟩ := off_mem a hn l
    rw [hi, hj, he, he j]

theorem den_dvd_iff (r : ℚ) (N : ℕ) : (∃ z : ℤ, (N:ℝ)*(r:ℝ) = z) ↔ r.den ∣ N := by
  have hd : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hr : r*r.den = r.num := Rat.mul_den_eq_num r
  constructor
  · rintro ⟨z,hz⟩
    have hz : (N:ℚ)*r = z := by exact_mod_cast hz
    have h : (N:ℤ)*r.num = z*r.den := by
      have : (N:ℚ)*r.num = z*r.den := by rw [← hr, ← hz]; ring
      exact_mod_cast this
    have h₁ : (r.den:ℤ) ∣ r.num*N := ⟨z,by linarith⟩
    have hc : IsCoprime (r.den:ℤ) r.num :=
      (Int.isCoprime_iff_gcd_eq_one.2
        (show Int.gcd r.num (r.den:ℤ) = 1 from r.reduced)).symm
    exact_mod_cast hc.dvd_of_dvd_mul_left h₁
  · rintro ⟨t,rfl⟩
    refine ⟨t*r.num,?_⟩
    have : ((r.den*t : ℕ):ℚ)*r = ((t*r.num : ℤ):ℚ) := by push_cast; rw [← hr]; ring
    exact_mod_cast this

/-- **Theorem 4.** For `α = p/q` in lowest terms the subdivision is transitive on every level
if and only if `q ∣ 4`, and transitive on all levels `n ≥ 2` if and only if `q ∣ 8`. For
irrational `α` it is not transitive on any level `n ≥ 1`. -/
theorem theorem_4 :
    (∀ r : ℚ, (∀ n, TransitiveOn (r:ℝ) n) ↔ r.den ∣ 4) ∧
    (∀ r : ℚ, (∀ n ≥ 2, TransitiveOn (r:ℝ) n) ↔ r.den ∣ 8) ∧
    (∀ a : ℝ, Irrational a → ∀ n ≥ 1, ¬ TransitiveOn a n) := by
  have h4 (r : ℚ) : (∃ z : ℤ, 4*(r:ℝ) = z) ↔ r.den ∣ 4 := by
    simpa using den_dvd_iff r 4
  have h8 (r : ℚ) : (∃ z : ℤ, 8*(r:ℝ) = z) ↔ r.den ∣ 8 := by
    simpa using den_dvd_iff r 8
  refine ⟨fun r => ⟨fun h => (h4 r).1 ((trans_one _).1 (h 1)),fun h n => ?_⟩,
    fun r => ⟨fun h => (h8 r).1 ((trans_ge_two _ le_rfl).1 (h 2 le_rfl)),
      fun h n hn => (trans_ge_two _ hn).2 ((h8 r).2 h)⟩,?_⟩
  · rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact trans_zero _
      · exact (trans_one _).2 ((h4 r).2 h)
    · exact (trans_ge_two _ hn).2 ((h8 r).2 (h.trans (by norm_num)))
  · intro a ha n hn ht
    rcases Nat.lt_or_ge n 2 with hn' | hn'
    · obtain rfl : n = 1 := by omega
      obtain ⟨z,hz⟩ := (trans_one a).1 ht
      exact ha ⟨z/4,by push_cast; linarith⟩
    · obtain ⟨z,hz⟩ := (trans_ge_two a hn').1 ht
      exact ha ⟨z/8,by push_cast; linarith⟩

end SlidingIFS

#print axioms SlidingIFS.transitive_iff_offsets
#print axioms SlidingIFS.theorem_4
