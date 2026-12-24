import SlidingTiles.RC0000009

/-!
# RC-0000010. The number of neighbor maps

Proposition 10: for `|α| < 1/2` the tile `K_α` has `4L(q)+8` or `4L(q)+4` neighbor maps.
-/

open Set
open scoped Classical
noncomputable section
namespace SlidingIFS

/-- The neighbor maps `f_u⁻¹ f_v` with `|u| = |v|`, `u₁ ≠ v₁` and `K_u ∩ K_v ≠ ∅`. -/
def NeighborMaps (a : ℝ) : Set (Point → Point) :=
  {h | ∃ (i j : Digit) (u v : List Digit), i ≠ j ∧ u.length = v.length ∧
    (word a (i::u) '' K a ∩ word a (j::v) '' K a).Nonempty ∧ h = relative a (i::u) (j::v)}

theorem relative_append (a : ℝ) (c u v : List Digit) :
    relative a (c++u) (c++v) = relative a u v := by
  funext p
  apply (word a (c++u)).injective
  rw [word_relative, word_append, word_append, word_relative]

theorem strip_prefix {u v : List Digit} (hl : u.length = v.length) (hne : u ≠ v) :
    ∃ c i j u' v', i ≠ j ∧ u = c++i::u' ∧ v = c++j::v' ∧ u'.length = v'.length := by
  induction u generalizing v with
  | nil => exact absurd (List.length_eq_zero_iff.1 hl.symm).symm hne
  | cons i u ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      have hl' : u.length = v.length := by simpa using hl
      by_cases h : i = j
      · subst h
        obtain ⟨c,i',j',u',v',h₁,h₂,h₃,h₄⟩ := ih hl' (fun h => hne (by rw [h]))
        exact ⟨i::c,i',j',u',v',h₁,by rw [h₂]; rfl,by rw [h₃]; rfl,h₄⟩
      · exact ⟨[],i,j,u,v,h,rfl,rfl,hl'⟩

theorem interior_word_exists (a : ℝ) : ∃ w, InteriorWord a w := by
  obtain ⟨w,hw,_⟩ := types_occur a (t := (e a 0,e a 1)) ⟨1,le_rfl,Or.inl rfl⟩
  exact ⟨w,hw⟩

/-- Every neighbor map belongs to the neighborhood of an interior piece, and conversely. -/
theorem neighborMaps_eq (a : ℝ) :
    NeighborMaps a = {h | ∃ t ∈ Types a, h ∈ Nset a t.1 t.2} := by
  ext h
  constructor
  · rintro ⟨i,j,u,v,hij,hl,⟨_,⟨x,hx,rfl⟩,y,hy,hxy⟩,rfl⟩
    obtain ⟨c,hc⟩ := interior_word_exists a
    have hw : InteriorWord a (c++i::u) := by
      rintro _ ⟨p,hp,rfl⟩
      rw [word_append]
      exact hc ⟨_,word_mem _ hp,rfl⟩
    obtain ⟨A,B,hT⟩ := hasType_exists a (c++i::u)
    refine ⟨(A,B),interior_type hw hT,?_⟩
    rw [← lemma_5 hw hT]
    refine ⟨c++j::v,by simp [hl],?_,?_,(relative_append a c _ _).symm⟩
    · intro he
      have := List.append_cancel_left he
      exact hij (List.cons.inj this).1.symm
    · exact ⟨_,⟨y,hy,rfl⟩,x,hx,by rw [word_append, word_append, hxy]⟩
  · rintro ⟨t,ht,hh⟩
    obtain ⟨w,hw,hT⟩ := types_occur a ht
    rw [← lemma_5 hw hT] at hh
    obtain ⟨v,hl,hne,⟨_,⟨y,hy,rfl⟩,x,hx,hxy⟩,rfl⟩ := hh
    obtain ⟨c,i,j,u',v',hij,rfl,rfl,hl'⟩ := strip_prefix hl.symm hne.symm
    refine ⟨i,j,u',v',hij,hl',⟨_,⟨x,hx,rfl⟩,y,hy,?_⟩,relative_append a c _ _⟩
    rw [word_append, word_append] at hxy
    exact ((word a c).injective hxy).symm

/-! ### Neighbors in the same row -/

/-- A closed set which is mapped into itself contains the attractor. -/
theorem K_subset {a : ℝ} {T : Set Point} (hT : IsClosed T) {q : Point} (hq : q ∈ T)
    (h : ∀ i, ∀ p ∈ T, f a i p ∈ T) : K a ⊆ T := by
  have hw : ∀ w : List Digit, word a w q ∈ T := by
    intro w
    induction w with
    | nil => exact hq
    | cons i w ih => exact h i _ ih
  intro z₀ hz₀
  rw [← hT.closure_eq, mem_closure_iff]
  intro W hW hzW
  obtain ⟨ε,hε,hbox⟩ := open_box hW hzW
  obtain ⟨M,hM0,hM⟩ := K_bounded a
  obtain ⟨n,hn⟩ := small_pow (M+|X q|+|q.2|+1) hε
  obtain ⟨w,hwl,z,hz,rfl⟩ := word_cover n hz₀
  obtain ⟨h₁,h₂⟩ := level_contract (word_mem_level a w) q z
  have hlt := hn n le_rfl
  have b₁ := abs_le.1 (hM z hz).2
  have b₂ := K_strip hz
  rw [hwl] at h₁ h₂
  refine ⟨word a w q,hbox _ ?_ ?_,hw w⟩
  · rw [h₁]
    refine lt_of_le_of_lt ?_ hlt
    gcongr
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (X q),le_abs_self (X q),abs_nonneg q.2]
  · rw [h₂]
    refine lt_of_le_of_lt ?_ hlt
    gcongr
    rw [abs_le]
    constructor <;> linarith [neg_abs_le q.2,le_abs_self q.2,abs_nonneg (X q)]

/-- The region `Q` of the paper for `α ≥ 0`. -/
theorem K_subset_Q {a : ℝ} (ha : 0 ≤ a) {p : Point} (hp : p ∈ K a) :
    -cc a ≤ p.1 ∧ p.1 ≤ -p.2+2*cc a := by
  let T : Set Point := {p | (-1 ≤ p.2 ∧ p.2 ≤ 0) ∧ -cc a ≤ p.1 ∧ p.1 ≤ -p.2+2*cc a}
  have hT : IsClosed T :=
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)).inter
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst (continuous_snd.neg.add continuous_const)))
  have hs : K a ⊆ T := by
    refine K_subset hT (q := (0,0)) ?_ ?_
    · refine ⟨by norm_num,?_,?_⟩ <;> simp only [cc] <;> linarith
    · rintro i p ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      simp only [cc] at h₃ h₄
      cases i <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
        norm_num [f, signed, positive, shift, cc] <;> linarith
  exact (hs hp).2

/-- The reflected region for `α ≤ 0`. -/
theorem K_subset_Q' {a : ℝ} (ha : a ≤ 0) {p : Point} (hp : p ∈ K a) :
    2*cc a ≤ p.1 ∧ p.1 ≤ -p.2-cc a := by
  let T : Set Point := {p | (-1 ≤ p.2 ∧ p.2 ≤ 0) ∧ 2*cc a ≤ p.1 ∧ p.1 ≤ -p.2-cc a}
  have hT : IsClosed T :=
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)).inter
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst (continuous_snd.neg.sub continuous_const)))
  have hs : K a ⊆ T := by
    refine K_subset hT (q := (0,0)) ?_ ?_
    · refine ⟨by norm_num,?_,?_⟩ <;> simp only [cc] <;> linarith
    · rintro i p ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      simp only [cc] at h₃ h₄
      cases i <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
        norm_num [f, signed, positive, shift, cc] <;> linarith
  exact (hs hp).2

/-- The four neighbors in the row: `τ₁, τ₋₁, ρ₀, ρ₁`. -/
def rowTriples (a : ℝ) : Finset (Bool × ℝ × ℝ) :=
  {(true,1,0), (true,-1,0), (false,cc a,-1), (false,cc a+1,-1)}

def affT (t : Bool × ℝ × ℝ) : Point → Point := affine t.1 t.2.1 t.2.2

theorem affT_injective : Function.Injective affT := by
  rintro ⟨b,x,y⟩ ⟨b',x',y'⟩ h
  obtain ⟨h₁,h₂,h₃⟩ := affine_inj h
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem row_neighbors {a : ℝ} (ha : |a| < 1/2) :
    {h | ∃ b k, h = R a b k ∧ h ≠ id ∧ Meets a h} = affT '' (rowTriples a : Set _) := by
  have ha' := abs_lt.1 ha
  have hb₀ : ((0,-1) : Point) ∈ K a := K_bot.2 (by norm_num)
  have hb₁ : ((1,-1) : Point) ∈ K a := K_bot.2 (by norm_num)
  ext h
  constructor
  · rintro ⟨b,k,rfl,hne,x,hx,y,hy,hxy⟩
    have hy₂ := K_strip hy
    have bd : (b = true → -2 < (k:ℝ) ∧ (k:ℝ) < 2) ∧
        (b = false → -1 < (k:ℝ) ∧ (k:ℝ) < 2) := by
      constructor
      · rintro rfl
        rw [R_true] at hxy
        subst hxy
        rcases le_total 0 a with h0 | h0
        · have h₁ := K_subset_Q h0 hx
          have h₂ := K_subset_Q h0 hy
          simp only [cc] at h₁ h₂
          constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ha'.1,ha'.2]
        · have h₁ := K_subset_Q' h0 hx
          have h₂ := K_subset_Q' h0 hy
          simp only [cc] at h₁ h₂
          constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ha'.1,ha'.2]
      · rintro rfl
        rw [R_false] at hxy
        subst hxy
        rcases le_total 0 a with h0 | h0
        · have h₁ := K_subset_Q h0 hx
          have h₂ := K_subset_Q h0 hy
          simp only [cc] at h₁ h₂
          constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ha'.1,ha'.2]
        · have h₁ := K_subset_Q' h0 hx
          have h₂ := K_subset_Q' h0 hy
          simp only [cc] at h₁ h₂
          constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,ha'.1,ha'.2]
    cases b
    · obtain ⟨h₁,h₂⟩ := bd.2 rfl
      have h₁ : -1 < k := by exact_mod_cast h₁
      have h₂ : k < 2 := by exact_mod_cast h₂
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact ⟨(false,cc a,-1),by simp [rowTriples],by simp [affT, R]⟩
      · exact ⟨(false,cc a+1,-1),by simp [rowTriples],by simp [affT, R]⟩
    · obtain ⟨h₁,h₂⟩ := bd.1 rfl
      have h₁ : -2 < k := by exact_mod_cast h₁
      have h₂ : k < 2 := by exact_mod_cast h₂
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by omega
      · exact absurd (by funext p; simp [R_true]) hne
      · exact ⟨(true,1,0),by simp [rowTriples],by simp [affT, R]⟩
      · exact ⟨(true,-1,0),by simp [rowTriples],by simp [affT, R]⟩
  · rintro ⟨t,ht,rfl⟩
    have hid (b : Bool) (k : ℤ) (h : b = false ∨ k ≠ 0) : R a b k ≠ id := by
      intro h'
      have h'' : R a b k = R a true 0 := by rw [h']; funext p; simp [R_true]
      obtain ⟨rfl,rfl⟩ := R_injective h''
      simp at h
    simp only [rowTriples, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨true,1,by simp [affT, R],?_,(1,-1),hb₁,(0,-1),hb₀,by simp [affT, affine, signed]⟩
      have := hid true 1 (Or.inr (by norm_num))
      simpa [affT, R] using this
    · refine ⟨true,-1,by simp [affT, R],?_,(0,-1),hb₀,(1,-1),hb₁,by simp [affT, affine, signed]⟩
      have := hid true (-1) (Or.inr (by norm_num))
      simpa [affT, R] using this
    · refine ⟨false,0,by simp [affT, R],?_,(0,-1),hb₀,(cc a,0),apex_mem a,
        by simp [affT, affine, signed]⟩
      have := hid false 0 (Or.inl rfl)
      simpa [affT, R] using this
    · refine ⟨false,1,by simp [affT, R],?_,(1,-1),hb₁,(cc a,0),apex_mem a,
        by simp [affT, affine, signed]⟩
      have := hid false 1 (Or.inl rfl)
      simpa [affT, R] using this

/-! ### Neighbors across a line with offset `A` -/

/-- A representative in `[0,1)` of an offset. -/
def rep (A : Circ) : ℝ := (circ_rep A).choose

theorem rep_spec (A : Circ) : 0 ≤ rep A ∧ rep A < 1 ∧ ((rep A : ℝ) : Circ) = A :=
  (circ_rep A).choose_spec

theorem rep_zero : rep 0 = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := rep_spec 0
  obtain ⟨z,hz⟩ := circ_eq.1 (h₂.trans (by simp : (0:Circ) = ((0:ℝ):Circ)))
  rw [zero_add] at hz
  rw [hz] at h₀ h₁ ⊢
  have h₀ : 0 ≤ z := by exact_mod_cast h₀
  have h₁ : z < 1 := by exact_mod_cast h₁
  have : z = 0 := by omega
  simp [this]

theorem rep_pos {A : Circ} (h : A ≠ 0) : 0 < rep A := by
  obtain ⟨h₀,_,h₂⟩ := rep_spec A
  refine lt_of_le_of_ne h₀ fun h' => h ?_
  rw [← h₂, ← h']; simp

theorem eq_rep_add {A : Circ} {s : ℝ} (h : (s : Circ) = A) : ∃ z : ℤ, s = rep A+z :=
  circ_eq.1 (h.trans (rep_spec A).2.2.symm)

/-- Lemma 5 (ii) as a finite list. -/
def baseTriples (a : ℝ) (A : Circ) : Finset (Bool × ℝ × ℝ) :=
  if A = 0 then {(false,0,-2), (false,1,-2), (false,2,-2), (true,-cc a,-1), (true,1-cc a,-1)}
  else {(false,rep A,-2), (false,rep A+1,-2), (true,rep A-cc a,-1)}

/-- Lemma 5 (iii) as a finite list. -/
def apexTriples (a : ℝ) (A : Circ) : Finset (Bool × ℝ × ℝ) :=
  if A = 0 then {(true,cc a,1), (true,cc a-1,1), (false,2*cc a,0)}
  else {(true,cc a-rep A,1)}

theorem unit_shift {A : Circ} {s : ℝ} (h : (s : Circ) = A) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    s = rep A ∨ (A = 0 ∧ s = 1) := by
  obtain ⟨z,hz⟩ := eq_rep_add h
  obtain ⟨r₀,r₁,_⟩ := rep_spec A
  have e₁ : ((-1:ℤ):ℝ) < z := by push_cast; linarith
  have e₂ : (z:ℝ) < (2:ℤ) := by push_cast; linarith
  have e₁ : -1 < z := by exact_mod_cast e₁
  have e₂ : z < 2 := by exact_mod_cast e₂
  obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
  · left; simpa using hz
  · right
    push_cast at hz
    have : rep A = 0 := by linarith
    refine ⟨?_,by linarith⟩
    by_contra hA
    exact absurd this (rep_pos hA).ne'

theorem base_part (a : ℝ) (B : Circ) :
    ({h | ∃ s : ℝ, (s : Circ) = B ∧ (0 ≤ s ∧ s ≤ 2) ∧ h = affine false s (-2)} ∪
     {h | ∃ t : ℝ, ((t+cc a : ℝ) : Circ) = B ∧ (0 ≤ t+cc a ∧ t+cc a ≤ 1) ∧
        h = affine true t (-1)}) = affT '' (baseTriples a B : Set _) := by
  obtain ⟨r₀,r₁,r₂⟩ := rep_spec B
  have r₃ : ((rep B+1 : ℝ) : Circ) = B := by
    have := circ_int (rep B) 1
    push_cast at this
    rw [this, r₂]
  ext h
  constructor
  · rintro (⟨s,hs,⟨h₀,h₁⟩,rfl⟩ | ⟨t,ht,⟨h₀,h₁⟩,rfl⟩)
    · refine ⟨(false,s,-2),?_,rfl⟩
      have hs' : s ≤ 1 ∨ 1 ≤ s := le_total _ _
      have hcase : s = rep B ∨ s = rep B+1 ∨ (B = 0 ∧ s = 2) := by
        rcases hs' with h | h
        · rcases unit_shift hs h₀ h with h' | ⟨h',h''⟩
          · exact Or.inl h'
          · right; left; rw [h', rep_zero, h'']; norm_num
        · have : ((s-1 : ℝ) : Circ) = B := by
            rw [← hs]; exact circ_eq.2 ⟨-1,by push_cast; ring⟩
          rcases unit_shift this (by linarith) (by linarith) with h' | ⟨h',h''⟩
          · right; left; linarith
          · right; right; exact ⟨h',by linarith⟩
      unfold baseTriples
      split_ifs with hB
      · rw [hB, rep_zero] at hcase
        rcases hcase with rfl | rfl | ⟨_,rfl⟩ <;> simp
      · rcases hcase with rfl | rfl | ⟨h,_⟩
        · simp
        · simp
        · exact absurd h hB
    · refine ⟨(true,t,-1),?_,rfl⟩
      have hcase := unit_shift ht h₀ h₁
      unfold baseTriples
      split_ifs with hB
      · rw [hB, rep_zero] at hcase
        rcases hcase with h | ⟨_,h⟩
        · obtain rfl : t = -cc a := by linarith
          simp
        · obtain rfl : t = 1-cc a := by linarith
          simp
      · rcases hcase with h | ⟨h,_⟩
        · obtain rfl : t = rep B-cc a := by linarith
          simp
        · exact absurd h hB
  · rintro ⟨t,ht,rfl⟩
    unfold baseTriples at ht
    split_ifs at ht with hB
    · subst hB
      rw [rep_zero] at r₂ r₃
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨0,r₂,by norm_num,rfl⟩
      · exact Or.inl ⟨1,by simp,by norm_num,rfl⟩
      · refine Or.inl ⟨2,?_,by norm_num,rfl⟩
        rw [← r₂]; exact circ_eq.2 ⟨2,by norm_num⟩
      · exact Or.inr ⟨-cc a,by simp,by norm_num,rfl⟩
      · exact Or.inr ⟨1-cc a,by simp,by norm_num,rfl⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inl ⟨rep B,r₂,⟨r₀,by linarith⟩,rfl⟩
      · exact Or.inl ⟨rep B+1,r₃,⟨by linarith,by linarith⟩,rfl⟩
      · exact Or.inr ⟨rep B-cc a,by simpa using r₂,⟨by linarith,by linarith⟩,rfl⟩

theorem apex_part (a : ℝ) (A : Circ) :
    ({h | ∃ t : ℝ, ((t+cc a : ℝ) : Circ) = A ∧ (0 ≤ t+cc a ∧ t+cc a ≤ 1) ∧
        h = affine true (-t) 1} ∪
     {h | A = 0 ∧ h = affine false (2*cc a) 0}) = affT '' (apexTriples a A : Set _) := by
  obtain ⟨r₀,r₁,r₂⟩ := rep_spec A
  ext h
  constructor
  · rintro (⟨t,ht,⟨h₀,h₁⟩,rfl⟩ | ⟨h0,rfl⟩)
    · refine ⟨(true,-t,1),?_,rfl⟩
      have hcase := unit_shift ht h₀ h₁
      unfold apexTriples
      split_ifs with hA
      · rw [hA, rep_zero] at hcase
        rcases hcase with h | ⟨_,h⟩
        · obtain rfl : t = -cc a := by linarith
          simp
        · obtain rfl : t = 1-cc a := by linarith
          simp
      · rcases hcase with h | ⟨h,_⟩
        · obtain rfl : t = rep A-cc a := by linarith
          simp
        · exact absurd h hA
    · refine ⟨(false,2*cc a,0),?_,rfl⟩
      unfold apexTriples
      rw [if_pos h0]; simp
  · rintro ⟨t,ht,rfl⟩
    unfold apexTriples at ht
    split_ifs at ht with hA
    · subst hA
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inl ⟨-cc a,by simp,by norm_num,by simp [affT]⟩
      · refine Or.inl ⟨1-cc a,?_,by norm_num,by simp [affT]⟩
        rw [show (1-cc a+cc a : ℝ) = 0+((1:ℤ):ℝ) by push_cast; ring, circ_int]; simp
      · exact Or.inr ⟨rfl,rfl⟩
    · simp only [Finset.coe_singleton, mem_singleton_iff] at ht
      subst ht
      exact Or.inl ⟨rep A-cc a,by simpa using r₂,⟨by linarith,by linarith⟩,by simp [affT]⟩

/-- Lemma 5 as a finite list, for `|α| < 1/2`. -/
theorem Nset_eq_triples {a : ℝ} (ha : |a| < 1/2) (A B : Circ) :
    Nset a A B = affT '' ((rowTriples a ∪ baseTriples a B ∪ apexTriples a A : Finset _) : Set _) := by
  rw [Finset.coe_union, Finset.coe_union, image_union, image_union, ← row_neighbors ha,
    ← base_part, ← apex_part]
  rfl

theorem rowTriples_card (a : ℝ) : (rowTriples a).card = 4 := by
  unfold rowTriples
  repeat rw [Finset.card_insert_of_not_mem]
  · simp
  all_goals norm_num

theorem baseTriples_card (a : ℝ) (A : Circ) :
    (baseTriples a A).card = if A = 0 then 5 else 3 := by
  unfold baseTriples
  split_ifs
  · repeat rw [Finset.card_insert_of_not_mem]
    · simp
    all_goals norm_num
    all_goals try (intro h; linarith)
  · repeat rw [Finset.card_insert_of_not_mem]
    · simp
    all_goals norm_num

theorem apexTriples_card (a : ℝ) (A : Circ) :
    (apexTriples a A).card = if A = 0 then 3 else 1 := by
  unfold apexTriples
  split_ifs
  · repeat rw [Finset.card_insert_of_not_mem]
    · simp
    all_goals norm_num
    all_goals try (intro h; linarith)
  · simp

theorem row_shape {a : ℝ} {t : Bool × ℝ × ℝ} (h : t ∈ rowTriples a) :
    (t.1 = true ∧ t.2.2 = 0) ∨ (t.1 = false ∧ t.2.2 = -1) := by
  simp only [rowTriples, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem base_shape {a : ℝ} {A : Circ} {t : Bool × ℝ × ℝ} (h : t ∈ baseTriples a A) :
    (t.1 = false ∧ t.2.2 = -2 ∧ ((t.2.1 : ℝ) : Circ) = A) ∨
    (t.1 = true ∧ t.2.2 = -1 ∧ ((t.2.1+cc a : ℝ) : Circ) = A) := by
  have hm : affT t ∈ affT '' (baseTriples a A : Set _) := ⟨t,h,rfl⟩
  rw [← base_part] at hm
  obtain ⟨b,x,y⟩ := t
  rcases hm with ⟨s,hs,_,he⟩ | ⟨s,hs,_,he⟩
  · obtain ⟨rfl,rfl,rfl⟩ := affine_inj he
    exact Or.inl ⟨rfl,rfl,hs⟩
  · obtain ⟨rfl,rfl,rfl⟩ := affine_inj he
    exact Or.inr ⟨rfl,rfl,hs⟩

theorem apex_shape {a : ℝ} {A : Circ} {t : Bool × ℝ × ℝ} (h : t ∈ apexTriples a A) :
    (t.1 = true ∧ t.2.2 = 1 ∧ ((-t.2.1+cc a : ℝ) : Circ) = A) ∨
    (t.1 = false ∧ t.2.2 = 0 ∧ A = 0) := by
  have hm : affT t ∈ affT '' (apexTriples a A : Set _) := ⟨t,h,rfl⟩
  rw [← apex_part] at hm
  obtain ⟨b,x,y⟩ := t
  rcases hm with ⟨s,hs,_,he⟩ | ⟨h0,he⟩
  · obtain ⟨rfl,rfl,rfl⟩ := affine_inj he
    exact Or.inl ⟨rfl,rfl,by simpa using hs⟩
  · obtain ⟨rfl,rfl,rfl⟩ := affine_inj he
    exact Or.inr ⟨rfl,rfl,h0⟩

theorem row_disjoint (a : ℝ) (A B : Circ) :
    Disjoint (rowTriples a) (baseTriples a B ∪ apexTriples a A) := by
  rw [Finset.disjoint_left]
  intro t h h'
  have h₁ := row_shape h
  rcases Finset.mem_union.1 h' with h' | h'
  · rcases base_shape h' with ⟨h₂,h₃,_⟩ | ⟨h₂,h₃,_⟩ <;>
      rcases h₁ with ⟨h₄,h₅⟩ | ⟨h₄,h₅⟩ <;> rw [h₂] at h₄ <;> rw [h₃] at h₅ <;>
      first | exact absurd h₄ (by decide) | (norm_num at h₅)
  · rcases apex_shape h' with ⟨h₂,h₃,_⟩ | ⟨h₂,h₃,_⟩ <;>
      rcases h₁ with ⟨h₄,h₅⟩ | ⟨h₄,h₅⟩ <;> rw [h₂] at h₄ <;> rw [h₃] at h₅ <;>
      first | exact absurd h₄ (by decide) | (norm_num at h₅)

theorem base_apex_disjoint (a : ℝ) (A B : Circ) :
    Disjoint (baseTriples a B) (apexTriples a A) := by
  rw [Finset.disjoint_left]
  intro t h h'
  rcases base_shape h with ⟨h₂,h₃,_⟩ | ⟨h₂,h₃,_⟩ <;>
    rcases apex_shape h' with ⟨h₄,h₅,_⟩ | ⟨h₄,h₅,_⟩ <;> rw [h₂] at h₄ <;> rw [h₃] at h₅ <;>
    first | exact absurd h₄ (by decide) | (norm_num at h₅)

/-- All maps in Lemma 5 (ii) and (iii) for one offset. -/
def lineTriples (a : ℝ) (A : Circ) : Finset (Bool × ℝ × ℝ) := baseTriples a A ∪ apexTriples a A

theorem lineTriples_card (a : ℝ) (A : Circ) :
    (lineTriples a A).card = if A = 0 then 8 else 4 := by
  rw [lineTriples, Finset.card_union_of_disjoint (base_apex_disjoint a A A),
    baseTriples_card, apexTriples_card]
  split_ifs <;> rfl

theorem lineTriples_disjoint (a : ℝ) {A B : Circ} (hAB : A ≠ B) :
    Disjoint (lineTriples a A) (lineTriples a B) := by
  rw [Finset.disjoint_left]
  intro t h h'
  apply hAB
  rcases Finset.mem_union.1 h with h | h <;> rcases Finset.mem_union.1 h' with h' | h'
  · rcases base_shape h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
      rcases base_shape h' with ⟨h₄,h₅,h₆⟩ | ⟨h₄,h₅,h₆⟩
    · rw [← h₃, h₆]
    · rw [h₁] at h₄; exact absurd h₄ (by decide)
    · rw [h₁] at h₄; exact absurd h₄ (by decide)
    · rw [← h₃, h₆]
  · exact absurd h' (Finset.disjoint_left.1 (base_apex_disjoint a B A) h)
  · exact absurd h (Finset.disjoint_left.1 (base_apex_disjoint a A B) h')
  · rcases apex_shape h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
      rcases apex_shape h' with ⟨h₄,h₅,h₆⟩ | ⟨h₄,h₅,h₆⟩
    · rw [← h₃, h₆]
    · rw [h₁] at h₄; exact absurd h₄ (by decide)
    · rw [h₁] at h₄; exact absurd h₄ (by decide)
    · rw [h₃, h₆]

theorem neighborMaps_eq_triples {a : ℝ} (ha : |a| < 1/2) (O : Finset Circ)
    (hO : (O : Set Circ) = range (e a)) :
    NeighborMaps a = affT '' ((rowTriples a ∪ O.biUnion (lineTriples a) : Finset _) : Set _) := by
  have hmem (j : ℕ) : e a j ∈ O := by
    have : e a j ∈ (O : Set Circ) := by rw [hO]; exact ⟨j,rfl⟩
    exact this
  rw [neighborMaps_eq]
  ext h
  constructor
  · rintro ⟨⟨A,B⟩,ht,hh⟩
    have hAB : A ∈ O ∧ B ∈ O := by
      obtain ⟨j,_,h | h⟩ := ht <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;>
        exact ⟨hmem _,hmem _⟩
    rw [Nset_eq_triples ha] at hh
    obtain ⟨t,ht,rfl⟩ := hh
    refine ⟨t,?_,rfl⟩
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at ht
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
    rcases ht with (ht | ht) | ht
    · exact Or.inl ht
    · exact Or.inr ⟨B,hAB.2,Finset.mem_union_left _ ht⟩
    · exact Or.inr ⟨A,hAB.1,Finset.mem_union_right _ ht⟩
  · rintro ⟨t,ht,rfl⟩
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at ht
    rcases ht with ht | ⟨A,hA,ht⟩
    · refine ⟨(e a 0,e a 1),⟨1,le_rfl,Or.inl rfl⟩,?_⟩
      rw [Nset_eq_triples ha]
      exact ⟨t,Finset.mem_union_left _ (Finset.mem_union_left _ ht),rfl⟩
    · have hA' : A ∈ (O : Set Circ) := hA
      rw [hO] at hA'
      obtain ⟨j,rfl⟩ := hA'
      have both : ∃ X Y, (e a j,Y) ∈ Types a ∧ (X,e a j) ∈ Types a := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact ⟨e a 1,e a 1,⟨1,le_rfl,Or.inl rfl⟩,⟨1,le_rfl,Or.inr rfl⟩⟩
        · exact ⟨e a 0,e a 0,⟨j,hj,Or.inr rfl⟩,⟨j,hj,Or.inl rfl⟩⟩
      obtain ⟨X,Y,h₁,h₂⟩ := both
      rcases Finset.mem_union.1 ht with ht | ht
      · refine ⟨_,h₂,?_⟩
        rw [Nset_eq_triples ha]
        exact ⟨t,Finset.mem_union_left _ (Finset.mem_union_right _ ht),rfl⟩
      · refine ⟨_,h₁,?_⟩
        rw [Nset_eq_triples ha]
        exact ⟨t,Finset.mem_union_right _ ht,rfl⟩

/-- `0` belongs to the orbit if and only if `q` is a power of 2 and `3 ∣ p`. -/
theorem zero_mem_orbit {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    (0 : Circ) ∈ range (e (par p k m)) ↔ m = 1 ∧ (3:ℤ) ∣ p := by
  have key (j : ℕ) : e (par p k m) j = 0 ↔ (3*2^k*m : ℤ) ∣ ((-2)^j)*(8*p) := by
    have := par_eq_dvd (p := p) (k := k) hm ((-2)^j) 0
    rw [sub_zero] at this
    rw [← this, e]; push_cast; simp
  have hcp : IsCoprime (m:ℤ) p := (IsCoprime.of_mul_right_right hc).symm
  have hm2 : IsCoprime (m:ℤ) 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast (Nat.coprime_two_right).2 hm
  have h32 : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  constructor
  · rintro ⟨j,hj⟩
    rw [key] at hj
    have e8 : ((-2:ℤ)^j)*(8*p) = (-2)^j*2^3*p := by ring
    rw [e8] at hj
    constructor
    · have h₁ : (m:ℤ) ∣ (-2)^j*2^3*p := Dvd.dvd.trans ⟨3*2^k,by ring⟩ hj
      have h₂ := hcp.dvd_of_dvd_mul_right h₁
      have h₃ : IsCoprime (m:ℤ) ((-2)^j*2^3) :=
        IsCoprime.mul_right hm2.neg_right.pow_right hm2.pow_right
      have h₄ := h₃.isUnit_of_dvd h₂
      have := Int.isUnit_iff_natAbs_eq.1 h₄
      simpa using this
    · have h₁ : (3:ℤ) ∣ (-2)^j*2^3*p := Dvd.dvd.trans ⟨2^k*m,by ring⟩ hj
      exact (IsCoprime.mul_right h32.neg_right.pow_right h32.pow_right).dvd_of_dvd_mul_left h₁
  · rintro ⟨rfl,t,rfl⟩
    refine ⟨k,(key k).2 ⟨(-1)^k*8*t,?_⟩⟩
    rw [show (-2:ℤ) = (-1)*2 by norm_num, mul_pow]; push_cast; ring

/-- **Proposition 10.** Let `α = p/q` in lowest terms, `|α| < 1/2`. If `q` is a power of 2 and
`3 ∣ p`, then `K_α` has `4L(q)+8` neighbor maps. Otherwise there are `4L(q)+4` neighbor maps, and
every interior piece has exactly eight neighbors. -/
theorem proposition_10 {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ))
    (ha : |par p k m| < 1/2) :
    ((m = 1 ∧ (3:ℤ) ∣ p) → (NeighborMaps (par p k m)).ncard = 4*L k m+8) ∧
    (¬ (m = 1 ∧ (3:ℤ) ∣ p) → (NeighborMaps (par p k m)).ncard = 4*L k m+4 ∧
      ∀ w, InteriorWord (par p k m) w → (Nbhd (par p k m) w).ncard = 8) := by
  have h0 := zero_mem_orbit hm hc
  have hL := (lemma_7 hm hc).1
  set a := par p k m
  let O := (orbit_finite hm hc).toFinset
  have hO : (O : Set Circ) = range (e a) := (orbit_finite hm hc).coe_toFinset
  have hcard : O.card = L k m := by
    rw [← hL, ← hO, Set.ncard_coe_Finset]
  have h0' : (0:Circ) ∈ O ↔ m = 1 ∧ (3:ℤ) ∣ p := by
    rw [← h0, ← hO]; rfl
  have hdis : Disjoint (rowTriples a) (O.biUnion (lineTriples a)) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun A _ => row_disjoint a A A
  have hcount : (NeighborMaps a).ncard = 4+∑ A ∈ O, (if A = 0 then 8 else 4) := by
    rw [neighborMaps_eq_triples ha O hO, Set.ncard_image_of_injective _ affT_injective,
      Set.ncard_coe_Finset, Finset.card_union_of_disjoint hdis, rowTriples_card,
      Finset.card_biUnion (fun A _ B _ h => lineTriples_disjoint a h)]
    simp only [lineTriples_card]
  constructor
  · intro h
    have hz := h0'.2 h
    rw [hcount, ← Finset.add_sum_erase _ _ hz, if_pos rfl,
      Finset.sum_congr rfl (fun A hA => if_neg (Finset.ne_of_mem_erase hA)),
      Finset.sum_const, Finset.card_erase_of_mem hz, hcard, smul_eq_mul]
    have : 0 < L k m := by rw [← hcard]; exact Finset.card_pos.2 ⟨0,hz⟩
    omega
  · intro h
    have hz : (0:Circ) ∉ O := fun h' => h (h0'.1 h')
    have hne : ∀ A ∈ O, A ≠ 0 := fun A hA h' => hz (h' ▸ hA)
    constructor
    · rw [hcount, Finset.sum_congr rfl (fun A hA => if_neg (hne A hA)),
        Finset.sum_const, hcard, smul_eq_mul]
      omega
    · intro w hw
      obtain ⟨A,B,hT⟩ := hasType_exists a w
      have hAB : A ≠ 0 ∧ B ≠ 0 := by
        have hmem (j : ℕ) : e a j ≠ 0 := by
          apply hne
          have : e a j ∈ (O : Set Circ) := by rw [hO]; exact ⟨j,rfl⟩
          exact this
        obtain ⟨j,_,h | h⟩ := interior_type hw hT <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;>
          exact ⟨hmem _,hmem _⟩
      rw [lemma_5 hw hT, Nset_eq_triples ha, Set.ncard_image_of_injective _ affT_injective,
        Set.ncard_coe_Finset, Finset.union_assoc,
        Finset.card_union_of_disjoint (row_disjoint a A B),
        Finset.card_union_of_disjoint (base_apex_disjoint a A B), rowTriples_card,
        baseTriples_card, apexTriples_card, if_neg hAB.1, if_neg hAB.2]

/-- The numbers `12, 8, 8, 16, 12, 20` of neighbor maps for `α = 0, 1/8, 1/4, 1/3, 3/8, 2/5`. -/
theorem neighbor_map_values :
    (NeighborMaps 0).ncard = 12 ∧ (NeighborMaps (1/8)).ncard = 8 ∧
    (NeighborMaps (1/4)).ncard = 8 ∧ (NeighborMaps (1/3)).ncard = 16 ∧
    (NeighborMaps (3/8)).ncard = 12 ∧ (NeighborMaps (2/5)).ncard = 20 := by
  have o1 : Odd 1 := odd_one
  have o3 : Odd 3 := by decide
  have o5 : Odd 5 := by decide
  have a₀ := (proposition_10 (p := 0) (k := 0) o1
    (by norm_num; exact isCoprime_one_right) (by norm_num [par])).1
    (by norm_num)
  have a₁ := ((proposition_10 (p := 1) (k := 3) o1 isCoprime_one_left
    (by norm_num [par, abs_lt])).2 (by norm_num)).1
  have a₂ := ((proposition_10 (p := 1) (k := 2) o1 isCoprime_one_left
    (by norm_num [par, abs_lt])).2 (by norm_num)).1
  have a₃ := ((proposition_10 (p := 1) (k := 0) o3 isCoprime_one_left
    (by norm_num [par, abs_lt])).2 (by norm_num)).1
  have a₄ := (proposition_10 (p := 3) (k := 3) o1 ⟨3,-1,by norm_num⟩
    (by norm_num [par, abs_lt])).1 (by norm_num)
  have a₅ := ((proposition_10 (p := 2) (k := 0) o5 ⟨-2,1,by norm_num⟩
    (by norm_num [par, abs_lt])).2 (by norm_num)).1
  norm_num [par, L, P_one, P_values.1, P_values.2.1] at a₀ a₁ a₂ a₃ a₄ a₅ ⊢
  exact ⟨a₀,a₁,a₂,a₃,a₄,a₅⟩

end SlidingIFS

#print axioms SlidingIFS.proposition_10
#print axioms SlidingIFS.neighbor_map_values
