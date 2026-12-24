import SlidingTiles.RC0000006

/-!
# RC-0000007. The types which occur

Proposition 6: interior neighborhoods correspond to types, and the types are exactly
`(e₀, e_j)` and `(e_j, e₀)` with `j ≥ 1`. Proposition 3 follows.
-/

open Set
noncomputable section
namespace SlidingIFS

theorem circ_rep (B : Circ) : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (s : Circ) = B := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective B
  exact ⟨Int.fract x,Int.fract_nonneg x,Int.fract_lt_one x,
    circ_eq.2 ⟨-⌊x⌋,by push_cast; rw [Int.fract]; ring⟩⟩

theorem affine_inj {b b' : Bool} {x y x' y' : ℝ} (h : affine b x y = affine b' x' y') :
    b = b' ∧ x = x' ∧ y = y' := by
  have h₀ := congrFun h (0,0)
  have h₁ := congrArg Prod.fst (congrFun h (1,0))
  cases b <;> cases b' <;> simp [affine, signed] at h₀ h₁ ⊢ <;>
    first | exact h₀ | (exfalso; linarith [h₀.1])

theorem down_mem (a : ℝ) (A B : Circ) (t : ℝ) : affine true t (-1) ∈ Nset a A B ↔
    ((t+cc a : ℝ) : Circ) = B ∧ 0 ≤ t+cc a ∧ t+cc a ≤ 1 := by
  constructor
  · rintro ((⟨b,k,h,_⟩ | (⟨s,_,_,h⟩ | ⟨t',ht,hr,h⟩)) | (⟨t',_,_,h⟩ | ⟨_,h⟩))
    · obtain ⟨rfl,_,h⟩ := affine_inj h
      norm_num at h
    · exact absurd (affine_inj h).1 (by simp)
    · obtain ⟨_,rfl,_⟩ := affine_inj h
      exact ⟨ht,hr⟩
    · have := (affine_inj h).2.2
      norm_num at this
    · exact absurd (affine_inj h).1 (by simp)
  · rintro ⟨ht,hr⟩
    exact Or.inl (Or.inr (Or.inr ⟨t,ht,hr,rfl⟩))

theorem up_mem (a : ℝ) (A B : Circ) (t : ℝ) : affine true (-t) 1 ∈ Nset a A B ↔
    ((t+cc a : ℝ) : Circ) = A ∧ 0 ≤ t+cc a ∧ t+cc a ≤ 1 := by
  constructor
  · rintro ((⟨b,k,h,_⟩ | (⟨s,_,_,h⟩ | ⟨t',_,_,h⟩)) | (⟨t',ht,hr,h⟩ | ⟨_,h⟩))
    · obtain ⟨rfl,_,h⟩ := affine_inj h
      norm_num at h
    · exact absurd (affine_inj h).1 (by simp)
    · have := (affine_inj h).2.2
      norm_num at this
    · obtain ⟨_,h',_⟩ := affine_inj h
      obtain rfl : t = t' := by linarith
      exact ⟨ht,hr⟩
    · exact absurd (affine_inj h).1 (by simp)
  · rintro ⟨ht,hr⟩
    exact Or.inr (Or.inl ⟨t,ht,hr,rfl⟩)

/-- The neighborhood determines the type. -/
theorem Nset_injective {a : ℝ} {A B A' B' : Circ} (h : Nset a A B = Nset a A' B') :
    A = A' ∧ B = B' := by
  constructor
  · obtain ⟨s,h₀,h₁,rfl⟩ := circ_rep A
    have hm := (up_mem a s B (s-cc a)).2 ⟨by simp,by linarith,by linarith⟩
    rw [h] at hm
    simpa using ((up_mem a A' B' (s-cc a)).1 hm).1
  · obtain ⟨s,h₀,h₁,rfl⟩ := circ_rep B
    have hm := (down_mem a A s (s-cc a)).2 ⟨by simp,by linarith,by linarith⟩
    rw [h] at hm
    simpa using ((down_mem a A' B' (s-cc a)).1 hm).1

/-- The type of a piece is well defined for interior pieces. -/
theorem type_unique {a : ℝ} {w : List Digit} (hw : InteriorWord a w) {A B A' B' : Circ}
    (h : HasType a w A B) (h' : HasType a w A' B') : A = A' ∧ B = B' :=
  Nset_injective ((lemma_5 hw h).symm.trans (lemma_5 hw h'))

/-- The types (5). -/
def Types (a : ℝ) : Set (Circ × Circ) :=
  {t | ∃ j : ℕ, 1 ≤ j ∧ (t = (e a 0,e a j) ∨ t = (e a j,e a 0))}

theorem interior_heights {a : ℝ} {p : Point} (hp : p ∈ interior (K a)) :
    -1 < p.2 ∧ p.2 < 0 := by
  obtain ⟨ε,hε,h⟩ := open_box isOpen_interior hp
  have up := K_strip (interior_subset (h (p.1-ε/4,p.2+ε/2)
    (by simp only [X]; rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> simp only <;> linarith)))
  have dn := K_strip (interior_subset (h (p.1+ε/4,p.2-ε/2)
    (by simp only [X]; rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> simp only <;> linarith)))
  simp only at up dn
  constructor <;> linarith

/-- An interior piece of level `n` lies between the lines `k` and `k+1`, `0 < k < k+1 < 2ⁿ`. -/
theorem interior_row {a : ℝ} {w : List Digit} (hw : InteriorWord a w) {k : ℤ} {b : Bool} {j : ℤ}
    (he : (word a w : Point → Point) = rowMap a w.length k ∘ R a b j) :
    0 < k ∧ k+1 < 2^w.length := by
  have hp : (0:ℝ) < 2^w.length := by positivity
  have hb : ((0,-1) : Point) ∈ K a := K_bot.2 (by norm_num)
  have key : ∀ q ∈ K a, -1 < ((R a b j q).2-k)/2^w.length ∧
      ((R a b j q).2-k)/2^w.length < 0 := by
    intro q hq
    have h := interior_heights (hw ⟨q,hq,rfl⟩)
    rw [he] at h
    simpa only [Function.comp, rowMap_snd] using h
  have h₁ := key _ (apex_mem a)
  have h₂ := key _ hb
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp] at h₁ h₂
  have : (0:ℝ) < k ∧ (k:ℝ)+1 < 2^w.length := by
    cases b <;> simp only [R_true, R_false] at h₁ h₂ <;> constructor <;>
      linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  exact ⟨by exact_mod_cast this.1,by exact_mod_cast this.2⟩

theorem interior_type {a : ℝ} {w : List Digit} (hw : InteriorWord a w) {A B : Circ}
    (ht : HasType a w A B) : (A,B) ∈ Types a := by
  obtain ⟨k,b,i,he,rfl,rfl⟩ := ht
  obtain ⟨hk₀,hk₁⟩ := interior_row hw he
  set n := w.length
  have odd (l : ℤ) (hl : l % 2 = 1) (h : 0 < l ∧ l < 2^n) : off a n l = e a 0 := by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at h; norm_num at h; omega
      · exact h0
    have := ruler a hn (l/2)
    rwa [show (2:ℤ)^0*(2*(l/2)+1) = l by norm_num; omega] at this
  have even (l : ℤ) (hl : l % 2 = 0) (h : 0 < l ∧ l < 2^n) :
      ∃ j, 1 ≤ j ∧ off a n l = e a j := by
    obtain ⟨j,m,rfl⟩ := exists_two_pow_mul_odd h.1.ne'
    have hp : (0:ℤ) < 2^j := by positivity
    have hm : 1 ≤ 2*m+1 := by
      have := (mul_pos_iff_of_pos_left hp).1 h.1
      omega
    have hjn : j < n := by
      have : (2:ℤ)^j < 2^n := by nlinarith [h.2]
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).1 this
    refine ⟨j,?_,ruler a hjn m⟩
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exfalso; rw [pow_zero, one_mul] at hl; omega
    · exact h0
  have r₀ : 0 < k ∧ k < 2^n := ⟨hk₀,by omega⟩
  have r₁ : 0 < k+1 ∧ k+1 < 2^n := ⟨by omega,hk₁⟩
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · have h₁ := odd (k+1) (by omega) r₁
    obtain ⟨j,hj,h₂⟩ := even k h r₀
    refine ⟨j,hj,?_⟩
    cases b <;> simp [h₁, h₂]
  · have h₁ := odd k h r₀
    obtain ⟨j,hj,h₂⟩ := even (k+1) (by omega) r₁
    refine ⟨j,hj,?_⟩
    cases b <;> simp [h₁, h₂]

/-- All types (5) occur, even among the small pieces near a given interior point. -/
theorem types_occur (a : ℝ) {t : Circ × Circ} (ht : t ∈ Types a) :
    ∃ w, InteriorWord a w ∧ HasType a w t.1 t.2 := by
  obtain ⟨q,hq⟩ := K_interior_nonempty a
  obtain ⟨ε,hε,hbox⟩ := open_box isOpen_interior hq
  obtain ⟨M,hM0,hM⟩ := K_bounded a
  have main (j : ℕ) (hj : 1 ≤ j) (b : Bool) : ∃ w, InteriorWord a w ∧
      HasType a w (if b then e a j else e a 0) (if b then e a 0 else e a j) := by
    obtain ⟨N,hN⟩ := approx a (|cc a|+M+1) j hε
    let n := max N (j+1)
    have hn : j < n := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
    obtain ⟨m,i,h⟩ := hN n (le_max_left _ _) q
    set k : ℤ := 2^j*(2*m+1) with hk
    have hin : ∀ z ∈ K a, rowMap a n k (R a b i z) ∈ interior (K a) := by
      intro z hz
      have h₁ := abs_le.1 (hM z hz).2
      have h₂ := K_strip hz
      have h₃ := abs_nonneg (cc a)
      cases b
      · have he : R a false i z = R a true i (cc a-z.1,-1-z.2) := by
          simp only [R_true, R_false]; apply Prod.ext <;> ring
        rw [he]
        simp only [X] at h₁
        obtain ⟨h₄,h₅⟩ := h (cc a-z.1,-1-z.2)
          (by simp only [X]; rw [abs_le]
              constructor <;> linarith [neg_abs_le (cc a),le_abs_self (cc a)])
          (by rw [abs_le]; constructor <;> simp only <;> linarith)
        exact hbox _ h₄ h₅
      · obtain ⟨h₄,h₅⟩ := h z (by rw [abs_le]; constructor <;> linarith)
          (by rw [abs_le]; constructor <;> linarith)
        exact hbox _ h₄ h₅
    obtain ⟨g,hg,w,hw,he⟩ := rowMap_R_mem a n k b i
    have hid : g = id := gam_eq_id hg
      ⟨_,hin _ (apex_mem a),word a w (cc a,0),word_mem w (apex_mem a),(congrFun he _).symm⟩
    subst hid
    have he' : (word a w : Point → Point) = rowMap a w.length k ∘ R a b i := by
      rw [hw, he]; rfl
    refine ⟨w,?_,k,b,i,he',?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [he', hw]; exact hin z hz
    · have o₁ : off a n k = e a j := ruler a hn m
      have o₂ : off a n (k+1) = e a 0 := by
        have hev : k % 2 = 0 := by
          obtain ⟨j',rfl⟩ : ∃ j', j = j'+1 := ⟨j-1,by omega⟩
          rw [hk, pow_succ, show (2:ℤ)^j'*2*(2*m+1) = 2*(2^j'*(2*m+1)) by ring]
          omega
        have := ruler a (show 0 < n by omega) (k/2)
        rwa [show (2:ℤ)^0*(2*(k/2)+1) = k+1 by norm_num; omega] at this
      rw [hw]
      cases b <;> simp [o₁, o₂]
  obtain ⟨j,hj,rfl | rfl⟩ := ht
  · simpa using main j hj false
  · simpa using main j hj true

/-- The set of interior neighborhoods of `K_α`. -/
def Nbhds (a : ℝ) : Set (Set (Point → Point)) := {N | ∃ w, InteriorWord a w ∧ N = Nbhd a w}

/-- **Proposition 6.** Two interior pieces have the same neighborhood if and only if they have
the same type, and the types which occur are exactly those in (5). -/
theorem proposition_6 (a : ℝ) :
    (∀ w w' A B A' B', InteriorWord a w → InteriorWord a w' → HasType a w A B →
      HasType a w' A' B' → (Nbhd a w = Nbhd a w' ↔ (A,B) = (A',B'))) ∧
    {t : Circ × Circ | ∃ w, InteriorWord a w ∧ HasType a w t.1 t.2} = Types a := by
  constructor
  · intro w w' A B A' B' hw hw' h h'
    rw [lemma_5 hw h, lemma_5 hw' h', Prod.mk.injEq]
    exact ⟨Nset_injective,fun ⟨h₁,h₂⟩ => by rw [h₁, h₂]⟩
  · ext t
    exact ⟨fun ⟨_,hw,h⟩ => interior_type hw h,types_occur a⟩

theorem nbhds_eq_image (a : ℝ) :
    Nbhds a = (fun t : Circ × Circ => Nset a t.1 t.2) '' Types a := by
  ext N
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨A,B,h⟩ := hasType_exists a w
    exact ⟨(A,B),interior_type hw h,(lemma_5 hw h).symm⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨w,hw,h⟩ := types_occur a ht
    exact ⟨w,hw,(lemma_5 hw h).symm⟩

theorem Nset_injOn (a : ℝ) :
    Function.Injective (fun t : Circ × Circ => Nset a t.1 t.2) := by
  rintro ⟨A,B⟩ ⟨A',B'⟩ h
  obtain ⟨h₁,h₂⟩ := Nset_injective h
  exact Prod.ext h₁ h₂

/-- **Proposition 3.** If the subdivision is transitive on all sufficiently large levels, then
all interior pieces have the same neighborhood. -/
theorem proposition_3 {a : ℝ} (h : ∃ N, ∀ n ≥ N, TransitiveOn a n) {w w' : List Digit}
    (hw : InteriorWord a w) (hw' : InteriorWord a w') : Nbhd a w = Nbhd a w' := by
  obtain ⟨N,hN⟩ := h
  have he (j : ℕ) : e a j = e a 0 := by
    have ht := (transitive_iff_offsets a _).1 (hN (max N (j+1)) (le_max_left _ _))
    have hj : j < max N (j+1) := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
    rw [← ruler a hj 0, ← ruler a (show 0 < max N (j+1) by omega) 0]
    exact ht _ _
  have key {w : List Digit} (hw : InteriorWord a w) : Nbhd a w = Nset a (e a 0) (e a 0) := by
    obtain ⟨A,B,hT⟩ := hasType_exists a w
    obtain ⟨j,_,hj⟩ := interior_type hw hT
    rw [he j, or_self, Prod.mk.injEq] at hj
    rw [lemma_5 hw hT, hj.1, hj.2]
  rw [key hw, key hw']

end SlidingIFS

#print axioms SlidingIFS.proposition_6
#print axioms SlidingIFS.proposition_3
