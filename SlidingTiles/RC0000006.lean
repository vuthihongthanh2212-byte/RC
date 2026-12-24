import SlidingTiles.RC0000005

/-!
# RC-0000006. The neighborhood of an interior piece

Lemma 5: the neighborhood of an interior piece is given by its type, the pair of offsets of
the lines through its apex and through its base. Also formula (1) of the introduction.
-/

open Set
noncomputable section
namespace SlidingIFS

/-- `K_w` is an interior piece: it is contained in `int K_α`. -/
def InteriorWord (a : ℝ) (w : List Digit) : Prop := word a w '' K a ⊆ interior (K a)

/-- The neighborhood `N_w = {f_w⁻¹ f_v : |v| = |w|, v ≠ w, K_v ∩ K_w ≠ ∅}`. -/
def Nbhd (a : ℝ) (w : List Digit) : Set (Point → Point) :=
  {h | ∃ v : List Digit, v.length = w.length ∧ v ≠ w ∧
    (word a v '' K a ∩ word a w '' K a).Nonempty ∧ h = relative a w v}

/-- `K_α ∩ h(K_α) ≠ ∅`. -/
def Meets (a : ℝ) (h : Point → Point) : Prop := (K a ∩ h '' K a).Nonempty

theorem word_relative (a : ℝ) (w v : List Digit) (p : Point) :
    word a w (relative a w v p) = word a v p := by simp [relative]

/-- All pieces of `F_n` which meet an interior piece belong to `K_α`. -/
theorem nbhd_eq_level {a : ℝ} {w : List Digit} (hw : InteriorWord a w) :
    Nbhd a w = {h | h ≠ id ∧ Meets a h ∧ word a w ∘ h ∈ Level a w.length} := by
  ext h
  constructor
  · rintro ⟨v,hl,hne,hm,rfl⟩
    refine ⟨fun he => hne ?_,?_,?_⟩
    · apply word_injective hl
      funext p
      rw [← word_relative a w v p, he]; rfl
    · rw [inter_comm] at hm
      exact (overlap_iff a (K a) w v).1 hm
    · refine ⟨id,id_mem_Gam a,v,hl,?_⟩
      funext p; exact word_relative a w v p
  · rintro ⟨hne,⟨x,hx,y,hy,hxy⟩,g,hg,v,hv,he⟩
    have hp : word a w x = g (word a v y) := by
      have := congrFun he y
      simp only [Function.comp] at this
      rw [← hxy, this]
    have hid : g = id := gam_eq_id hg
      ⟨word a w x,hw ⟨x,hx,rfl⟩,word a v y,word_mem v hy,hp.symm⟩
    subst hid
    have hh : h = relative a w v := by
      funext p
      have := congrFun he p
      simp only [Function.comp, id] at this
      simp [relative, ← this]
    refine ⟨v,hv,?_,⟨word a v y,⟨y,hy,rfl⟩,x,hx,hp⟩,hh⟩
    rintro rfl
    apply hne
    rw [hh]; funext p; simp [relative]

/-- **Formula (1)** (Bandt): `N_{vw} = N_w` for every word `v` and every interior piece. -/
theorem formula_1 {a : ℝ} (v : List Digit) {w : List Digit} (hw : InteriorWord a w) :
    InteriorWord a (v++w) ∧ Nbhd a (v++w) = Nbhd a w := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    rw [word_append]
    obtain ⟨E,hE⟩ := word_homeo a v
    refine interior_maximal ?_ (E.isOpenMap _ isOpen_interior)
      ⟨word a w p,hw ⟨p,hp,rfl⟩,congrFun hE _⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [hE]; exact word_mem v (interior_subset hq)
  · have hrel (u : List Digit) : relative a (v++w) (v++u) = relative a w u := by
      funext p
      apply (word a (v++w)).injective
      rw [word_relative, word_append, word_append, word_relative]
    ext h
    constructor
    · rintro ⟨u',hl,hne,⟨_,⟨y,hy,rfl⟩,x,hx,hxy⟩,rfl⟩
      obtain ⟨u₁,u₂,rfl,hu₁⟩ : ∃ u₁ u₂, u' = u₁++u₂ ∧ u₁.length = v.length :=
        ⟨u'.take v.length,u'.drop v.length,(List.take_append_drop _ _).symm,by
          rw [List.length_take, hl]; simp⟩
      rw [word_append, word_append] at hxy
      have hm : (word a v '' interior (K a) ∩ word a u₁ '' K a).Nonempty :=
        ⟨_,⟨_,hw ⟨x,hx,rfl⟩,rfl⟩,_,word_mem u₂ hy,hxy.symm⟩
      have hu := word_injective hu₁.symm
        (level_interior_disjoint (word_mem_level a v) (hu₁ ▸ word_mem_level a u₁) hm)
      subst hu
      refine ⟨u₂,by simpa using hl,fun h => hne (by rw [h]),?_,hrel u₂⟩
      exact ⟨_,⟨y,hy,rfl⟩,x,hx,(word a v).injective hxy⟩
    · rintro ⟨u,hl,hne,⟨_,⟨y,hy,rfl⟩,x,hx,hxy⟩,rfl⟩
      refine ⟨v++u,by simp [hl],fun h => hne (List.append_cancel_left h),?_,(hrel u).symm⟩
      exact ⟨_,⟨y,hy,rfl⟩,x,hx,by rw [word_append, word_append, hxy]⟩

/-! ### Types -/

/-- The piece `K_w` has type `(A, B)`: `A` is the offset of the line through its apex, `B` the
offset of the line through its base. For `f_w = φ τ_j` the apex is on the upper line `k` of
the row, for `f_w = φ ρ_j` the piece is upside down. -/
def HasType (a : ℝ) (w : List Digit) (A B : Circ) : Prop :=
  ∃ k b j, (word a w : Point → Point) = rowMap a w.length k ∘ R a b j ∧
    A = off a w.length (if b then k else k+1) ∧ B = off a w.length (if b then k+1 else k)

theorem hasType_exists (a : ℝ) (w : List Digit) : ∃ A B, HasType a w A B := by
  have h := word_mem_level a w
  rw [level_eq_rows] at h
  obtain ⟨k,b,j,h⟩ := h
  exact ⟨_,_,k,b,j,h,rfl,rfl⟩

/-- The list of maps in Lemma 5. -/
def Nset (a : ℝ) (A B : Circ) : Set (Point → Point) :=
  {h | ∃ b k, h = R a b k ∧ h ≠ id ∧ Meets a h} ∪
  ({h | ∃ s : ℝ, (s : Circ) = B ∧ (0 ≤ s ∧ s ≤ 2) ∧ h = affine false s (-2)} ∪
   {h | ∃ t : ℝ, ((t+cc a : ℝ) : Circ) = B ∧ (0 ≤ t+cc a ∧ t+cc a ≤ 1) ∧
      h = affine true t (-1)}) ∪
  ({h | ∃ t : ℝ, ((t+cc a : ℝ) : Circ) = A ∧ (0 ≤ t+cc a ∧ t+cc a ≤ 1) ∧
      h = affine true (-t) 1} ∪
   {h | A = 0 ∧ h = affine false (2*cc a) 0})

theorem aff_true (x y : ℝ) (p : Point) : affine true x y p = (p.1+x,p.2+y) := by
  simp [affine, signed]
theorem aff_false (x y : ℝ) (p : Point) : affine false x y p = (-p.1+x,-p.2+y) := by
  simp [affine, signed]

theorem meets_down (a t : ℝ) :
    Meets a (affine true t (-1)) ↔ 0 ≤ t+cc a ∧ t+cc a ≤ 1 := by
  constructor
  · rintro ⟨_,hx,⟨x,y⟩,hy,rfl⟩
    rw [aff_true] at hx
    have h₁ := K_strip hx
    have h₂ := K_strip hy
    simp only at h₁ h₂
    obtain rfl : y = 0 := by linarith
    rw [K_top.1 hy] at hx
    have := K_bot.1 (by simpa using hx)
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨(t+cc a,-1),K_bot.2 ⟨h₁,h₂⟩,_,apex_mem a,?_⟩
    rw [aff_true]; apply Prod.ext <;> simp; ring

theorem meets_up (a t : ℝ) :
    Meets a (affine true (-t) 1) ↔ 0 ≤ t+cc a ∧ t+cc a ≤ 1 := by
  rw [← meets_down]
  constructor
  · rintro ⟨_,hx,p,hp,rfl⟩
    refine ⟨p,hp,_,hx,?_⟩
    rw [aff_true, aff_true]; apply Prod.ext <;> simp
  · rintro ⟨_,hx,p,hp,rfl⟩
    refine ⟨p,hp,_,hx,?_⟩
    rw [aff_true, aff_true]; apply Prod.ext <;> simp

theorem meets_base (a s : ℝ) : Meets a (affine false s (-2)) ↔ 0 ≤ s ∧ s ≤ 2 := by
  constructor
  · rintro ⟨_,hx,⟨x,y⟩,hy,rfl⟩
    rw [aff_false] at hx
    have h₁ := K_strip hx
    have h₂ := K_strip hy
    simp only at h₁ h₂
    obtain rfl : y = -1 := by linarith
    have h₃ := K_bot.1 hy
    have h₄ := K_bot.1 (show (-x+s,-1) ∈ K a by convert hx using 2; norm_num)
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨(s/2,-1),K_bot.2 ⟨by linarith,by linarith⟩,(s/2,-1),
      K_bot.2 ⟨by linarith,by linarith⟩,?_⟩
    rw [aff_false]; apply Prod.ext <;> simp <;> ring

theorem meets_apex (a s : ℝ) : Meets a (affine false s 0) ↔ s = 2*cc a := by
  constructor
  · rintro ⟨_,hx,⟨x,y⟩,hy,rfl⟩
    rw [aff_false] at hx
    have h₁ := K_strip hx
    have h₂ := K_strip hy
    simp only at h₁ h₂
    obtain rfl : y = 0 := by linarith
    have h₃ := K_top.1 hy
    have h₄ := K_top.1 (show (-x+s,0) ∈ K a by simpa using hx)
    linarith
  · rintro rfl
    refine ⟨_,apex_mem a,_,apex_mem a,?_⟩
    rw [aff_false]; apply Prod.ext <;> simp; ring

/-- The union of the three cosets (4). -/
def Coset (a : ℝ) (A B : Circ) (h : Point → Point) : Prop :=
  (∃ b k, h = R a b k) ∨
  ((∃ s : ℝ, (s : Circ) = B ∧ h = affine false s (-2)) ∨
   (∃ t : ℝ, ((t+cc a : ℝ) : Circ) = B ∧ h = affine true t (-1))) ∨
  ((∃ t : ℝ, ((t+cc a : ℝ) : Circ) = A ∧ h = affine true (-t) 1) ∨
   (∃ s : ℝ, ((2*cc a-s : ℝ) : Circ) = A ∧ h = affine false s 0))

theorem coset_meets (a : ℝ) (A B : Circ) (h : Point → Point) :
    (h ≠ id ∧ Meets a h ∧ Coset a A B h) ↔ h ∈ Nset a A B := by
  have hy {b : Bool} {x y : ℝ} (hb : b = false ∨ y ≠ 0) : affine b x y ≠ id := by
    intro he
    have h₀ := congrArg Prod.snd (congrFun he (0,0))
    have h₁ := congrArg Prod.snd (congrFun he (0,1))
    rcases hb with rfl | hb
    · simp [affine, signed] at h₀ h₁; linarith
    · cases b <;> simp [affine, signed] at h₀ <;> exact hb h₀
  constructor
  · rintro ⟨hne,hm,(⟨b,k,rfl⟩ | (⟨s,hs,rfl⟩ | ⟨t,ht,rfl⟩) | (⟨t,ht,rfl⟩ | ⟨s,hs,rfl⟩))⟩
    · exact Or.inl (Or.inl ⟨b,k,rfl,hne,hm⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨s,hs,(meets_base a s).1 hm,rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨t,ht,(meets_down a t).1 hm,rfl⟩))
    · exact Or.inr (Or.inl ⟨t,ht,(meets_up a t).1 hm,rfl⟩)
    · have := (meets_apex a s).1 hm
      subst this
      exact Or.inr (Or.inr ⟨by rw [← hs]; simp,rfl⟩)
  · rintro ((⟨b,k,rfl,hne,hm⟩ | (⟨s,hs,hr,rfl⟩ | ⟨t,ht,hr,rfl⟩)) | (⟨t,ht,hr,rfl⟩ | ⟨h0,rfl⟩))
    · exact ⟨hne,hm,Or.inl ⟨b,k,rfl⟩⟩
    · exact ⟨hy (Or.inl rfl),(meets_base a s).2 hr,Or.inr (Or.inl (Or.inl ⟨s,hs,rfl⟩))⟩
    · exact ⟨hy (Or.inr (by norm_num)),(meets_down a t).2 hr,
        Or.inr (Or.inl (Or.inr ⟨t,ht,rfl⟩))⟩
    · exact ⟨hy (Or.inr (by norm_num)),(meets_up a t).2 hr,
        Or.inr (Or.inr (Or.inl ⟨t,ht,rfl⟩))⟩
    · exact ⟨hy (Or.inl rfl),(meets_apex a _).2 rfl,
        Or.inr (Or.inr (Or.inr ⟨_,by rw [h0]; simp,rfl⟩))⟩

/-- Only the row of the piece and the two adjacent rows matter, and they are the cosets (4). -/
theorem level_iff_coset {a : ℝ} {n : ℕ} {k : ℤ} {b : Bool} {j : ℤ} {h : Point → Point}
    (hm : Meets a h) :
    ((rowMap a n k ∘ R a b j) ∘ h ∈ Level a n) ↔
      Coset a (off a n (if b then k else k+1)) (off a n (if b then k+1 else k)) h := by
  obtain ⟨d,hd,ho⟩ := consecutive a n k
  obtain ⟨d₀,hd₀,ho₀⟩ := consecutive a n (k-1)
  rw [sub_add_cancel] at hd₀ ho₀
  have hup (p : Point) : rowMap a n (k-1) p = rowMap a n k (p.1-d₀,p.2+1) := by
    rw [hd₀]; congr 1; apply Prod.ext <;> simp
  rw [level_eq_rows]
  constructor
  · rintro ⟨k',b',j',he⟩
    have he (p : Point) : rowMap a n k (R a b j (h p)) = rowMap a n k' (R a b' j' p) :=
      congrFun he p
    have hk : k' = k ∨ k' = k+1 ∨ k' = k-1 := by
      obtain ⟨x,hx,y,hy,rfl⟩ := hm
      have h₀ := congrArg Prod.snd (he y)
      rw [rowMap_snd, rowMap_snd, div_left_inj' (by positivity)] at h₀
      have s₁ := K_strip hx
      have s₂ := K_strip hy
      have bd (b : Bool) (j : ℤ) {q : Point} (hq : -1 ≤ q.2 ∧ q.2 ≤ 0) :
          -1 ≤ (R a b j q).2 ∧ (R a b j q).2 ≤ 0 := by
        cases b <;> simp only [R_true, R_false] <;> constructor <;> linarith [hq.1,hq.2]
      have t₁ := bd b j s₁
      have t₂ := bd b' j' s₂
      have e₁ : ((k'-k : ℤ):ℝ) ≤ (1:ℤ) := by push_cast; linarith
      have e₂ : ((-1:ℤ):ℝ) ≤ ((k'-k : ℤ):ℝ) := by push_cast; linarith
      have e₁ : k'-k ≤ 1 := by exact_mod_cast e₁
      have e₂ : -1 ≤ k'-k := by exact_mod_cast e₂
      omega
    rcases hk with rfl | rfl | rfl
    · left
      obtain ⟨l,hl,_⟩ := R_inv a b j
      obtain ⟨b'',m,hc⟩ := R_comp a b b' l j'
      refine ⟨b'',m,funext fun p => ?_⟩
      rw [← hc, ← (rowMap a n k').injective (he p), hl]
    · right
      have he (p : Point) := (rowMap a n k).injective ((he p).trans (hd _))
      cases b
      · right
        simp only [Bool.false_eq_true, if_false, ← ho]
        cases b'
        · left
          refine ⟨d+j'-j,circ_eq.2 ⟨j'-j,by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_false, Prod.mk.injEq] at h₁
          rw [aff_true]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
        · right
          refine ⟨cc a+j-j'-d,circ_eq.2 ⟨j'-j,by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_false, R_true, Prod.mk.injEq] at h₁
          rw [aff_false]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
      · left
        simp only [if_true, ← ho]
        cases b'
        · left
          refine ⟨cc a+d+j'-j,circ_eq.2 ⟨j'-j,by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_false, R_true, Prod.mk.injEq] at h₁
          rw [aff_false]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
        · right
          refine ⟨d+j'-j,circ_eq.2 ⟨j'-j,by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_true, Prod.mk.injEq] at h₁
          rw [aff_true]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
    · right
      have he (p : Point) := (rowMap a n k).injective ((he p).trans (hup _))
      cases b
      · left
        simp only [Bool.false_eq_true, if_false, ← ho₀]
        cases b'
        · right
          refine ⟨d₀+j-j',circ_eq.2 ⟨j-j',by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_false, Prod.mk.injEq] at h₁
          rw [aff_true]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
        · left
          refine ⟨cc a+d₀+j-j',circ_eq.2 ⟨j-j',by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_false, R_true, Prod.mk.injEq] at h₁
          rw [aff_false]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
      · right
        simp only [if_true, ← ho₀]
        cases b'
        · right
          refine ⟨cc a+j'-j-d₀,circ_eq.2 ⟨j-j',by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_false, R_true, Prod.mk.injEq] at h₁
          rw [aff_false]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
        · left
          refine ⟨d₀+j-j',circ_eq.2 ⟨j-j',by push_cast; ring⟩,funext fun p => ?_⟩
          have h₁ := he p
          simp only [R_true, Prod.mk.injEq] at h₁
          rw [aff_true]
          apply Prod.ext <;> simp only <;> linarith [h₁.1,h₁.2]
  · rintro (⟨b',k',rfl⟩ | (⟨s,hs,rfl⟩ | ⟨t,ht,rfl⟩) | (⟨t,ht,rfl⟩ | ⟨s,hs,rfl⟩))
    · obtain ⟨b'',l,hc⟩ := R_comp a b b' j k'
      exact ⟨k,b'',l,funext fun p => congrArg _ (hc p)⟩
    · cases b
      · simp only [Bool.false_eq_true, if_false, ← ho₀] at hs
        obtain ⟨i,hi⟩ := circ_eq.1 hs
        refine ⟨k-1,true,j-i,funext fun p => ?_⟩
        simp only [Function.comp, hup]
        congr 1
        simp only [R_true, R_false, aff_false]
        apply Prod.ext <;> push_cast <;> linarith
      · simp only [if_true, ← ho] at hs
        obtain ⟨i,hi⟩ := circ_eq.1 hs
        refine ⟨k+1,false,j+i,funext fun p => ?_⟩
        simp only [Function.comp, hd]
        congr 1
        simp only [R_true, R_false, aff_false]
        apply Prod.ext <;> push_cast <;> linarith
    · cases b
      · simp only [Bool.false_eq_true, if_false, ← ho₀] at ht
        obtain ⟨i,hi⟩ := circ_eq.1 ht
        refine ⟨k-1,false,j-i,funext fun p => ?_⟩
        simp only [Function.comp, hup]
        congr 1
        simp only [R_false, aff_true]
        apply Prod.ext <;> push_cast <;> linarith
      · simp only [if_true, ← ho] at ht
        obtain ⟨i,hi⟩ := circ_eq.1 ht
        refine ⟨k+1,true,j+i,funext fun p => ?_⟩
        simp only [Function.comp, hd]
        congr 1
        simp only [R_true, aff_true]
        apply Prod.ext <;> push_cast <;> linarith
    · cases b
      · simp only [Bool.false_eq_true, if_false, ← ho] at ht
        obtain ⟨i,hi⟩ := circ_eq.1 ht
        refine ⟨k+1,false,j+i,funext fun p => ?_⟩
        simp only [Function.comp, hd]
        congr 1
        simp only [R_false, aff_true]
        apply Prod.ext <;> push_cast <;> linarith
      · simp only [if_true, ← ho₀] at ht
        obtain ⟨i,hi⟩ := circ_eq.1 ht
        refine ⟨k-1,true,j-i,funext fun p => ?_⟩
        simp only [Function.comp, hup]
        congr 1
        simp only [R_true, aff_true]
        apply Prod.ext <;> push_cast <;> linarith
    · cases b
      · simp only [Bool.false_eq_true, if_false, ← ho] at hs
        obtain ⟨i,hi⟩ := circ_eq.1 hs
        refine ⟨k+1,true,j+i,funext fun p => ?_⟩
        simp only [Function.comp, hd]
        congr 1
        simp only [R_true, R_false, aff_false]
        apply Prod.ext <;> push_cast <;> linarith
      · simp only [if_true, ← ho₀] at hs
        obtain ⟨i,hi⟩ := circ_eq.1 hs
        refine ⟨k-1,false,j-i,funext fun p => ?_⟩
        simp only [Function.comp, hup]
        congr 1
        simp only [R_true, R_false, aff_false]
        apply Prod.ext <;> push_cast <;> linarith

/-- **Lemma 5.** The neighborhood of an interior piece of type `(A, B)` is `Nset a A B`. -/
theorem lemma_5 {a : ℝ} {w : List Digit} (hw : InteriorWord a w) {A B : Circ}
    (ht : HasType a w A B) : Nbhd a w = Nset a A B := by
  obtain ⟨k,b,j,he,rfl,rfl⟩ := ht
  rw [nbhd_eq_level hw]
  ext h
  rw [← coset_meets, mem_setOf_eq]
  refine and_congr_right fun _ => and_congr_right fun hm => ?_
  rw [he, level_iff_coset hm]

end SlidingIFS

#print axioms SlidingIFS.formula_1
#print axioms SlidingIFS.lemma_5
