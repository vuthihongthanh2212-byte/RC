import SlidingTiles.RC0000002

/-!
# RC-0000003. The tiles `K_α` and their crystallographic tiling

Facts (i) and (ii) of the introduction, proved here for every real `α`: position of `K_α`
in its strip, `K_α` is the closure of its interior, and the sets `g(K_α)`, `g ∈ Γ_α`,
tile the plane.
-/

open Set
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace SlidingIFS

/-- The tile `K_α`. -/
abbrev K (a : ℝ) : Set Point := attractor a

/-! ### Fact (i): the strip, the apex and the base -/

theorem K_compact (a : ℝ) : IsCompact (K a) := (attractor_spec a).1
theorem K_invariant (a : ℝ) : Invariant a (K a) := (attractor_spec a).2.2

theorem K_strip {a : ℝ} {p : Point} (hp : p ∈ K a) : -1 ≤ p.2 ∧ p.2 ≤ 0 := by
  have ⟨hc,hn,hi⟩ := attractor_spec a
  have h : p.2 ∈ Icc (-1:ℝ) 0 := by
    rw [← vertical_projection hc hn hi]; exact mem_image_of_mem _ hp
  exact h

theorem K_top {a x : ℝ} : (x,0) ∈ K a ↔ x = cc a := by
  have ⟨hc,hn,hi⟩ := attractor_spec a
  change x ∈ fiber (attractor a) 0 ↔ _
  rw [top_fiber hc hn hi]; rfl

theorem K_bot {a x : ℝ} : (x,-1) ∈ K a ↔ 0 ≤ x ∧ x ≤ 1 := by
  have ⟨hc,hn,hi⟩ := attractor_spec a
  change x ∈ fiber (attractor a) (-1) ↔ _
  rw [bottom_fiber hc hn hi]; rfl

theorem apex_mem (a : ℝ) : (cc a, 0) ∈ K a := K_top.2 rfl

theorem K_full_height (a : ℝ) {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 0) : ∃ x, (x,y) ∈ K a := by
  have ⟨hc,hn,hi⟩ := attractor_spec a
  rw [← vertical_projection hc hn hi] at hy
  obtain ⟨⟨x,z⟩,h,rfl⟩ := hy
  exact ⟨x,h⟩

/-! ### Pieces -/

theorem word_append (a : ℝ) (u v : List Digit) (p : Point) :
    word a (u++v) p = word a u (word a v p) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, word, Equiv.trans_apply, ih]

theorem word_mem {a : ℝ} (w : List Digit) {p : Point} (hp : p ∈ K a) : word a w p ∈ K a := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact image_mem_invariant (K_invariant a) i ih

theorem word_cover {a : ℝ} (n : ℕ) {p : Point} (hp : p ∈ K a) :
    ∃ w : List Digit, w.length = n ∧ ∃ z ∈ K a, p = word a w z := by
  induction n generalizing p with
  | zero => exact ⟨[],rfl,p,hp,rfl⟩
  | succ n ih =>
    have h := hp
    rw [show K a = ⋃ i, f a i '' K a from K_invariant a] at h
    obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.1 h
    obtain ⟨w,hw,z,hz,rfl⟩ := ih hq
    exact ⟨i::w,by simp [hw],z,hz,rfl⟩

theorem level_comp {a : ℝ} {n : ℕ} {φ : Point → Point} (h : φ ∈ Level a n)
    (w : List Digit) : φ ∘ word a w ∈ Level a (n+w.length) := by
  obtain ⟨g,hg,u,rfl,rfl⟩ := h
  refine ⟨g,hg,u++w,by simp,?_⟩
  funext p; simp [word_append]

theorem word_mem_level (a : ℝ) (w : List Digit) :
    (word a w : Point → Point) ∈ Level a w.length :=
  ⟨id,id_mem_Gam a,w,rfl,rfl⟩

theorem gam_level_zero {a : ℝ} {g : Point → Point} (hg : g ∈ Gam a) : g ∈ Level a 0 :=
  ⟨g,hg,[],rfl,by funext p; rfl⟩

/-! ### Contraction in the coordinates `x + y/2` and `y` -/

def X (p : Point) : ℝ := p.1+p.2/2

theorem half_X (a : ℝ) (d : ℤ) : ∃ ξ, ∀ p, X (half a d p) = (-1/2)*X p+ξ := by
  by_cases hd : d = 0
  · exact ⟨a,fun p => by simp [half, hd, X, f, signed, positive, shift]; ring⟩
  · exact ⟨-1/4,fun p => by simp [half, hd, X, f, signed, positive, shift]; ring⟩

theorem rowMap_X (a : ℝ) (n : ℕ) (k : ℤ) :
    ∃ ξ, ∀ p, X (rowMap a n k p) = (-1/2)^n*X p+ξ := by
  induction n generalizing k with
  | zero => exact ⟨-k/2,fun p => by simp [rowMap_zero, X]; ring⟩
  | succ n ih =>
    obtain ⟨ξ,hξ⟩ := ih (k/2)
    obtain ⟨η,hη⟩ := half_X a (k%2)
    refine ⟨(-1/2)^n*η+ξ,fun p => ?_⟩
    change X (rowMap a n (k/2) (half a (k%2) p)) = _
    rw [hξ, hη, pow_succ]; ring

theorem X_R_sub (a : ℝ) (b : Bool) (j : ℤ) (p q : Point) :
    |X (R a b j p) - X (R a b j q)| = |X p - X q| ∧
    |(R a b j p).2 - (R a b j q).2| = |p.2 - q.2| := by
  cases b
  · simp only [R_false, X]
    constructor
    · rw [← abs_neg]; congr 1; ring
    · rw [← abs_neg]; congr 1; ring
  · simp only [R_true, X]
    constructor
    · congr 1; ring
    · trivial

theorem abs_half_pow (n : ℕ) : |(-1/2:ℝ)|^n = 1/2^n := by
  rw [abs_div, abs_neg, abs_one, abs_two, div_pow, one_pow]

theorem level_contract {a : ℝ} {n : ℕ} {φ : Point → Point} (h : φ ∈ Level a n) (p q : Point) :
    |X (φ p) - X (φ q)| = |X p - X q|/2^n ∧ |(φ p).2 - (φ q).2| = |p.2-q.2|/2^n := by
  rw [level_eq_rows] at h
  obtain ⟨k,b,j,rfl⟩ := h
  obtain ⟨ξ,hξ⟩ := rowMap_X a n k
  obtain ⟨h₁,h₂⟩ := X_R_sub a b j p q
  simp only [Function.comp, hξ, rowMap_snd]
  constructor
  · rw [show (-1/2:ℝ)^n*X (R a b j p)+ξ-((-1/2)^n*X (R a b j q)+ξ) =
      (-1/2)^n*(X (R a b j p)-X (R a b j q)) by ring, abs_mul, h₁, abs_pow, abs_half_pow]
    ring
  · rw [← h₂, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    congr 2; ring

theorem open_box {W : Set Point} (hW : IsOpen W) {q : Point} (hq : q ∈ W) :
    ∃ ε > 0, ∀ p : Point, |X p - X q| < ε → |p.2-q.2| < ε → p ∈ W := by
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.1 hW q hq
  refine ⟨ε/2,by linarith,fun p h₁ h₂ => h ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  simp only [X, abs_lt] at *
  constructor <;> constructor <;> linarith

theorem K_bounded (a : ℝ) : ∃ M > 0, ∀ p ∈ K a, |p.1| ≤ M ∧ |X p| ≤ M := by
  obtain ⟨M,hM⟩ := (K_compact a).isBounded.subset_closedBall (0:Point)
  refine ⟨|M|+1,by positivity,fun p hp => ?_⟩
  have h := Metric.mem_closedBall.1 (hM hp)
  rw [Prod.dist_eq, max_le_iff] at h
  simp only [Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  have hs := K_strip hp
  have hh := le_abs_self M
  have h₁ := abs_le.1 h.1
  constructor
  · linarith [h.1]
  · rw [X, abs_le]; constructor <;> linarith

theorem small_pow (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, C/2^n < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|C|/ε)
  refine ⟨N,fun n hn => ?_⟩
  have h2 : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : (N:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  nlinarith [le_abs_self C]

/-- Near every point there are, on all large levels, translates in rows whose upper line has
number `k = 2^j (2m+1)`. -/
theorem approx (a M : ℝ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : Point, ∃ m i : ℤ, ∀ v : Point, |X v| ≤ M → |v.2| ≤ 1 →
      |X (rowMap a n (2^j*(2*m+1)) (R a true i v)) - X q| < ε ∧
      |(rowMap a n (2^j*(2*m+1)) (R a true i v)).2 - q.2| < ε := by
  obtain ⟨N₁,h₁⟩ := small_pow (M+1) hε
  obtain ⟨N₂,h₂⟩ := small_pow (1+2*2^j) hε
  refine ⟨max N₁ N₂,fun n hn q => ?_⟩
  have h₁ := h₁ n (le_trans (le_max_left _ _) hn)
  have h₂ := h₂ n (le_trans (le_max_right _ _) hn)
  have hp : (0:ℝ) < 2^n := by positivity
  have hj : (0:ℝ) < 2^j := by positivity
  let m : ℤ := ⌊(-q.2*2^n/2^j-1)/2⌋
  obtain ⟨ξ,hξ⟩ := rowMap_X a n (2^j*(2*m+1))
  let i : ℤ := ⌊(X q-ξ)*(-2)^n⌋
  refine ⟨m,i,fun v hv hv' => ?_⟩
  have hs : ((-1/2:ℝ)^n)*(-2)^n = 1 := by rw [← mul_pow]; norm_num
  have hi₁ := Int.floor_le ((X q-ξ)*(-2)^n)
  have hi₂ := Int.lt_floor_add_one ((X q-ξ)*(-2)^n)
  have hm₁ : (m:ℝ) ≤ _ := Int.floor_le ((-q.2*2^n/2^j-1)/2)
  have hm₂ : _ < (m:ℝ)+1 := Int.lt_floor_add_one ((-q.2*2^n/2^j-1)/2)
  constructor
  · have hx : X (R a true i v) = X v + i := by simp [R_true, X]; ring
    rw [hξ, hx]
    have he : (-1/2:ℝ)^n*(X v+i)+ξ-X q = (-1/2:ℝ)^n*(X v+(i-(X q-ξ)*(-2)^n)) := by
      linear_combination (X q-ξ)*hs
    rw [he, abs_mul, abs_pow]
    have hb : |X v+(i-(X q-ξ)*(-2)^n)| ≤ M+1 := by
      rw [abs_le] at hv ⊢
      constructor <;> simp only [i] <;> linarith
    calc _ ≤ |(-1/2:ℝ)|^n*(M+1) := by gcongr
      _ = (M+1)/2^n := by rw [abs_half_pow]; ring
      _ < ε := h₁
  · have hq : -q.2*2^n = (-q.2*2^n/2^j)*2^j := by field_simp
    have hy : (R a true i v).2 = v.2 := by simp [R_true]
    rw [rowMap_snd, hy]
    have he : (v.2-((2^j*(2*m+1) : ℤ):ℝ))/2^n-q.2 =
        (v.2-(2^j*(2*m+1)-(-q.2*2^n/2^j)*2^j))/2^n := by
      rw [← hq]; push_cast; field_simp; ring
    rw [he, abs_div, abs_of_pos hp]
    refine lt_of_le_of_lt ?_ h₂
    gcongr
    rw [abs_le] at hv' ⊢
    constructor <;> nlinarith

/-! ### Covering -/

theorem G_continuous (a : ℝ) (b : Bool) (k m : ℤ) : Continuous (G a b k m) := by
  cases b
  · rw [funext (G_false a k m)]; fun_prop
  · rw [funext (G_true a k m)]; fun_prop

theorem finite_near (a : ℝ) (p : Point) :
    {g ∈ Gam a | (g '' K a ∩ Metric.ball p 1).Nonempty}.Finite := by
  obtain ⟨M,_,hM⟩ := K_bounded a
  let B : ℤ := ⌈|p.1|+|p.2|+M+|cc a|+3⌉
  have hB := Int.le_ceil (|p.1|+|p.2|+M+|cc a|+3)
  apply ((Set.finite_univ (α := Bool)).prod
    ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B))).image
      (fun t : Bool × ℤ × ℤ => G a t.1 t.2.1 t.2.2) |>.subset
  rintro _ ⟨⟨b,k,m,rfl⟩,_,⟨z,hz,rfl⟩,hd⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
  have hz₁ := abs_le.1 (hM z hz).1
  have hz₂ := K_strip hz
  have e₁ := abs_lt.1 hd.1
  have e₂ := abs_lt.1 hd.2
  have a₁ := neg_abs_le p.1
  have a₂ := le_abs_self p.1
  have a₃ := neg_abs_le p.2
  have a₄ := le_abs_self p.2
  have a₅ := neg_abs_le (cc a)
  have a₆ := le_abs_self (cc a)
  have key (t : ℤ) (h : |(t:ℝ)| ≤ |p.1|+|p.2|+M+|cc a|+3) : t ∈ Icc (-B) B := by
    have h' := abs_le.1 (h.trans hB)
    exact ⟨by exact_mod_cast h'.1,by exact_mod_cast h'.2⟩
  refine ⟨(b,k,m),⟨mem_univ _,key k ?_,key m ?_⟩,rfl⟩ <;> rw [abs_le] <;>
    cases b <;> simp only [G_true, G_false] at e₁ e₂ <;> constructor <;> linarith

theorem closed_union {a : ℝ} {S : Set (Point → Point)} (hS : S ⊆ Gam a) :
    IsClosed (⋃ g ∈ S, g '' K a) := by
  apply isClosed_of_closure_subset
  intro p hp
  let T := {g ∈ Gam a | (g '' K a ∩ Metric.ball p 1).Nonempty}
  have hc : IsClosed ((⋃ g ∈ S ∩ T, g '' K a) ∪ (Metric.ball p 1)ᶜ) := by
    refine IsClosed.union ?_ Metric.isOpen_ball.isClosed_compl
    refine ((finite_near a p).subset inter_subset_right).isClosed_biUnion ?_
    rintro g ⟨hg,_⟩
    obtain ⟨b,k,m,rfl⟩ := hS hg
    exact ((K_compact a).image (G_continuous a b k m)).isClosed
  have hsub : (⋃ g ∈ S, g '' K a) ⊆ (⋃ g ∈ S ∩ T, g '' K a) ∪ (Metric.ball p 1)ᶜ := by
    intro q hq
    obtain ⟨g,hg,hq⟩ := mem_iUnion₂.1 hq
    by_cases h : q ∈ Metric.ball p 1
    · exact Or.inl (mem_iUnion₂.2 ⟨g,⟨hg,hS hg,q,hq,h⟩,hq⟩)
    · exact Or.inr h
  rcases closure_minimal hsub hc hp with h | h
  · obtain ⟨g,hg,h⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨g,hg.1,h⟩
  · exact absurd (Metric.mem_ball_self one_pos) h

theorem rowMap_R_mem (a : ℝ) (n : ℕ) (k : ℤ) (b : Bool) (j : ℤ) :
    (rowMap a n k ∘ R a b j : Point → Point) ∈ Level a n := by
  rw [level_eq_rows]; exact ⟨k,b,j,rfl⟩

/-- The tiles `g(K_α)`, `g ∈ Γ_α`, cover the plane. -/
theorem tiles_cover (a : ℝ) (p : Point) : ∃ g ∈ Gam a, p ∈ g '' K a := by
  have hcl : IsClosed (⋃ g ∈ Gam a, g '' K a) := closed_union subset_rfl
  suffices h : p ∈ closure (⋃ g ∈ Gam a, g '' K a) by
    rw [hcl.closure_eq] at h
    obtain ⟨g,hg,h⟩ := mem_iUnion₂.1 h
    exact ⟨g,hg,h⟩
  rw [mem_closure_iff]
  intro W hW hp
  obtain ⟨ε,hε,hbox⟩ := open_box hW hp
  obtain ⟨N,hN⟩ := approx a |X (cc a,0)| 0 hε
  obtain ⟨m,i,h⟩ := hN N le_rfl p
  obtain ⟨h₁,h₂⟩ := h (cc a,0) le_rfl (by simp)
  obtain ⟨g,hg,w,_,he⟩ := rowMap_R_mem a N (2^0*(2*m+1)) true i
  refine ⟨_,hbox _ h₁ h₂,mem_iUnion₂.2 ⟨g,hg,word a w (cc a,0),word_mem w (apex_mem a),?_⟩⟩
  exact (congrFun he (cc a,0)).symm

/-! ### A spot which is covered by one tile only -/

theorem good_open (a : ℝ) : ∃ V : Set Point, IsOpen V ∧ V.Nonempty ∧ V ⊆ K a ∧
    (∀ v ∈ V, -1 < v.2 ∧ v.2 < 0) ∧
    ∀ v ∈ V, ∀ b k, v ∈ R a b k '' K a → b = true ∧ k = 0 := by
  let S : Set (Point → Point) := {g | ∃ b k, g = R a b k ∧ ¬(b = true ∧ k = 0)}
  have hS : S ⊆ Gam a := by
    rintro _ ⟨b,k,rfl,_⟩
    refine ⟨b,k,if b then 0 else -1,?_⟩
    cases b <;> simp [R, G]
  let U := ⋃ g ∈ S, g '' K a
  have hU : IsClosed U := closed_union hS
  have hpb : ((1/2,-1) : Point) ∈ Uᶜ := by
    intro h
    obtain ⟨_,⟨b,k,rfl,hn⟩,⟨x,y⟩,hz,he⟩ := mem_iUnion₂.1 h
    cases b
    · rw [R_false, Prod.mk.injEq] at he
      obtain ⟨h₁,h₂⟩ := he
      simp only at h₁ h₂
      have : y = 0 := by linarith
      subst this
      have hx := K_top.1 hz
      have : ((2*k : ℤ):ℝ) = (1:ℤ) := by push_cast; linarith
      have : 2*k = 1 := by exact_mod_cast this
      omega
    · rw [R_true, Prod.mk.injEq] at he
      obtain ⟨h₁,h₂⟩ := he
      simp only at h₁ h₂
      subst h₂
      have hx := K_bot.1 hz
      have h₃ : (k:ℝ) < (1:ℤ) := by push_cast; linarith
      have h₄ : ((-1:ℤ):ℝ) < k := by push_cast; linarith
      have h₃ : k < 1 := by exact_mod_cast h₃
      have h₄ : -1 < k := by exact_mod_cast h₄
      exact hn ⟨rfl,by omega⟩
  let St : Set Point := {p | -1 < p.2 ∧ p.2 < 0}
  have hSt : IsOpen St :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have huniq : ∀ v ∈ Uᶜ ∩ St, ∀ b k, v ∈ R a b k '' K a → b = true ∧ k = 0 := by
    rintro v ⟨hv,_⟩ b k hk
    by_contra hn
    exact hv (mem_iUnion₂.2 ⟨_,⟨b,k,rfl,hn⟩,hk⟩)
  refine ⟨Uᶜ ∩ St,hU.isOpen_compl.inter hSt,?_,?_,fun v hv => hv.2,huniq⟩
  · obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.1 hU.isOpen_compl _ hpb
    have h₁ := min_le_left (ε/2) (1/2)
    have h₂ := min_le_right (ε/2) (1/2)
    have h₃ : 0 < min (ε/2) (1/2) := lt_min (by linarith) (by norm_num)
    refine ⟨(1/2,-1+min (ε/2) (1/2)),h ?_,by constructor <;> simp only <;> linarith⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp only <;> linarith
  · rintro v hv
    obtain ⟨g,⟨b,k,m,rfl⟩,z,hz,he⟩ := tiles_cover a v
    have hs := K_strip hz
    have hv₂ := hv.2
    have h₀ := congrArg Prod.snd he
    have hr : v ∈ R a b k '' K a := by
      refine ⟨z,hz,?_⟩
      rw [← he]
      cases b
      · rw [G_false] at h₀
        simp only at h₀
        have h₃ : (m:ℝ) < (0:ℤ) := by push_cast; linarith [hv₂.2]
        have h₄ : ((-2:ℤ):ℝ) < m := by push_cast; linarith [hv₂.1]
        have h₃ : m < 0 := by exact_mod_cast h₃
        have h₄ : -2 < m := by exact_mod_cast h₄
        have : m = -1 := by omega
        subst this
        rw [G_false, R_false]; push_cast; rfl
      · rw [G_true] at h₀
        simp only at h₀
        have h₃ : (m:ℝ) < (1:ℤ) := by push_cast; linarith [hv₂.2]
        have h₄ : ((-1:ℤ):ℝ) < m := by push_cast; linarith [hv₂.1]
        have h₃ : m < 1 := by exact_mod_cast h₃
        have h₄ : -1 < m := by exact_mod_cast h₄
        have : m = 0 := by omega
        subst this
        rw [G_true, R_true]; simp
    obtain ⟨rfl,rfl⟩ := huniq v hv b k hr
    obtain ⟨z,hz,rfl⟩ := hr
    simpa [R_true] using hz

/-- `K_α` has interior points. -/
theorem K_interior_nonempty (a : ℝ) : (interior (K a)).Nonempty := by
  obtain ⟨V,hV,hn,hs,_⟩ := good_open a
  exact hn.mono (interior_maximal hs hV)

/-! ### Pieces do not overlap -/

/-- Two pieces of level `n` of the tiling with a common open set are equal. -/
theorem level_overlap {a : ℝ} {n : ℕ} {φ ψ : Point → Point} (hφ : φ ∈ Level a n)
    (hψ : ψ ∈ Level a n) {W : Set Point} (hW : IsOpen W) (hne : W.Nonempty)
    (h₁ : W ⊆ φ '' K a) (h₂ : W ⊆ ψ '' K a) : φ = ψ := by
  obtain ⟨V,_,⟨v,hv⟩,hVK,hVs,hVu⟩ := good_open a
  obtain ⟨q,hq⟩ := hne
  obtain ⟨ε,hε,hbox⟩ := open_box hW hq
  obtain ⟨N,hN⟩ := approx a |X v| 0 hε
  obtain ⟨m,i,h⟩ := hN (n+N) (by omega) q
  have hvs := hVs v hv
  obtain ⟨e₁,e₂⟩ := h v le_rfl (by rw [abs_le]; constructor <;> linarith)
  set k : ℤ := 2^0*(2*m+1)
  have hz := hbox _ e₁ e₂
  -- a piece of level `n + N` below `χ` through the chosen point is determined
  have key : ∀ χ ∈ Level a n, rowMap a (n+N) k (R a true i v) ∈ χ '' K a →
      ∃ w : List Digit, w.length = N ∧
        χ ∘ word a w = (rowMap a (n+N) k ∘ R a true i : Point → Point) := by
    rintro χ hχ ⟨z₀,hz₀,he⟩
    obtain ⟨w,hw,z,hz,rfl⟩ := word_cover N hz₀
    refine ⟨w,hw,?_⟩
    have hl := level_comp hχ w
    rw [hw, level_eq_rows] at hl
    obtain ⟨k',b,j,hj⟩ := hl
    have hz' : rowMap a (n+N) k' (R a b j z) = rowMap a (n+N) k (R a true i v) := by
      rw [← he]; exact (congrFun hj z).symm
    have hs := K_strip hz
    have hy : -1 ≤ (R a b j z).2 ∧ (R a b j z).2 ≤ 0 := by
      cases b <;> simp only [R_true, R_false] <;> constructor <;> linarith
    have hk : k' = k := by
      have h₀ := congrArg Prod.snd hz'
      rw [rowMap_snd, rowMap_snd, div_left_inj' (by positivity)] at h₀
      have hv₂ : (R a true i v).2 = v.2 := by simp [R_true]
      rw [hv₂] at h₀
      have h₃ : ((k'-k : ℤ):ℝ) < (1:ℤ) := by push_cast; linarith
      have h₄ : ((-1:ℤ):ℝ) < ((k'-k : ℤ):ℝ) := by push_cast; linarith
      have h₃ : k'-k < 1 := by exact_mod_cast h₃
      have h₄ : -1 < k'-k := by exact_mod_cast h₄
      omega
    rw [hk] at hz' hj
    have hr := (rowMap a (n+N) k).injective hz'
    have hv' : v = R a b (j-i) z := by
      have h₁ := congrArg Prod.fst hr
      have h₂ := congrArg Prod.snd hr
      cases b <;> simp only [R_true, R_false] at h₁ h₂ ⊢ <;> apply Prod.ext <;>
        push_cast <;> linarith
    obtain ⟨rfl,h0⟩ := hVu v hv b (j-i) ⟨z,hz,hv'.symm⟩
    have : j = i := by omega
    subst this
    exact hj
  obtain ⟨w₁,hw₁,k₁⟩ := key φ hφ (h₁ hz)
  obtain ⟨w₂,hw₂,k₂⟩ := key ψ hψ (h₂ hz)
  obtain ⟨g,hg,u,hu,rfl⟩ := hφ
  obtain ⟨g',hg',u',hu',rfl⟩ := hψ
  have he : g ∘ word a (u++w₁) = g' ∘ word a (u'++w₂) := by
    funext p
    have := congrFun (k₁.trans k₂.symm) p
    simpa [word_append] using this
  obtain ⟨rfl,hl⟩ := level_word_injective hg hg' (by simp [hu,hu',hw₁,hw₂]) he
  obtain ⟨rfl,_⟩ := List.append_inj hl (by rw [hu,hu'])
  rfl

/-- **Fact (ii).** For every `α ∈ ℝ`, the sets `g(K_α)` with `g ∈ Γ_α` tile the plane: they
cover it, and different tiles have disjoint interiors. -/
theorem tiling (a : ℝ) :
    (⋃ g ∈ Gam a, g '' K a) = univ ∧
    ∀ g ∈ Gam a, ∀ g' ∈ Gam a, g ≠ g' →
      Disjoint (interior (g '' K a)) (interior (g' '' K a)) := by
  constructor
  · rw [eq_univ_iff_forall]
    intro p
    obtain ⟨g,hg,h⟩ := tiles_cover a p
    exact mem_iUnion₂.2 ⟨g,hg,h⟩
  · intro g hg g' hg' hne
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h
    exact hne (level_overlap (gam_level_zero hg) (gam_level_zero hg')
      (isOpen_interior.inter isOpen_interior) (nonempty_iff_ne_empty.2 h)
      (inter_subset_left.trans interior_subset) (inter_subset_right.trans interior_subset))

/-! ### Pieces as homeomorphic images -/

def fH (a : ℝ) (i : Digit) : Point ≃ₜ Point where
  toEquiv := f a i
  continuous_toFun := by
    cases i <;> simp [f, signed, positive] <;> constructor <;> fun_prop
  continuous_invFun := by
    cases i <;> simp [f, signed, positive] <;> constructor <;> fun_prop

theorem word_homeo (a : ℝ) (w : List Digit) :
    ∃ e : Point ≃ₜ Point, (e : Point → Point) = word a w := by
  induction w with
  | nil => exact ⟨Homeomorph.refl _,rfl⟩
  | cons i w ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (fH a i),?_⟩
    funext p
    change f a i (e p) = f a i (word a w p)
    rw [he]

theorem gam_homeo {a : ℝ} {g : Point → Point} (hg : g ∈ Gam a) :
    ∃ e : Point ≃ₜ Point, (e : Point → Point) = g := by
  obtain ⟨b,k,m,rfl⟩ := hg
  cases b
  · refine ⟨⟨reflE (cc a+k) m,?_,?_⟩,?_⟩
    · change Continuous (fun p : Point => (cc a+k-p.1,(m:ℝ)-p.2)); fun_prop
    · change Continuous (fun p : Point => (cc a+k-p.1,(m:ℝ)-p.2)); fun_prop
    · funext p; rw [G_false]; rfl
  · refine ⟨⟨transE k m,?_,?_⟩,?_⟩
    · change Continuous (fun p : Point => (p.1+k,p.2+(m:ℝ))); fun_prop
    · change Continuous (fun p : Point => (p.1-k,p.2-(m:ℝ))); fun_prop
    · funext p; rw [G_true]; rfl

theorem level_homeo {a : ℝ} {n : ℕ} {φ : Point → Point} (h : φ ∈ Level a n) :
    ∃ e : Point ≃ₜ Point, (e : Point → Point) = φ := by
  obtain ⟨g,hg,w,_,rfl⟩ := h
  obtain ⟨e₁,h₁⟩ := gam_homeo hg
  obtain ⟨e₂,h₂⟩ := word_homeo a w
  exact ⟨e₂.trans e₁,by rw [← h₁, ← h₂]; rfl⟩

/-- `K_α` is the closure of its interior. -/
theorem K_regular (a : ℝ) : closure (interior (K a)) = K a := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset (K_compact a).isClosed
  intro z₀ hz₀
  rw [mem_closure_iff]
  intro W hW hzW
  obtain ⟨ε,hε,hbox⟩ := open_box hW hzW
  obtain ⟨q,hq⟩ := K_interior_nonempty a
  obtain ⟨M,hM0,hM⟩ := K_bounded a
  obtain ⟨n,hn⟩ := small_pow (2*M+1) hε
  obtain ⟨w,hw,z,hz,rfl⟩ := word_cover n hz₀
  have hqK := interior_subset hq
  obtain ⟨h₁,h₂⟩ := level_contract (word_mem_level a w) q z
  have hlt := hn n le_rfl
  have hp : (0:ℝ) < 2^n := by positivity
  rw [hw] at h₁ h₂
  refine ⟨word a w q,hbox _ ?_ ?_,?_⟩
  · rw [h₁]
    refine lt_of_le_of_lt ?_ hlt
    gcongr
    have b₁ := abs_le.1 (hM q hqK).2
    have b₂ := abs_le.1 (hM z hz).2
    rw [abs_le]; constructor <;> linarith
  · rw [h₂]
    refine lt_of_le_of_lt ?_ hlt
    gcongr
    have b₁ := K_strip hqK
    have b₂ := K_strip hz
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨e,he⟩ := word_homeo a w
    refine interior_maximal ?_ (e.isOpenMap _ isOpen_interior) ⟨q,hq,congrFun he q⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [he]
    exact word_mem w (interior_subset hp)

/-- A piece does not meet the interior of another piece of the same level. -/
theorem level_interior_disjoint {a : ℝ} {n : ℕ} {φ ψ : Point → Point} (hφ : φ ∈ Level a n)
    (hψ : ψ ∈ Level a n) (h : (φ '' interior (K a) ∩ ψ '' K a).Nonempty) : φ = ψ := by
  obtain ⟨e₁,rfl⟩ := level_homeo hφ
  obtain ⟨e₂,rfl⟩ := level_homeo hψ
  obtain ⟨_,hx,z,hz,rfl⟩ := h
  have hW : IsOpen (e₁ '' interior (K a)) := e₁.isOpenMap _ isOpen_interior
  have hz' : z ∈ closure (interior (K a)) := by rw [K_regular]; exact hz
  obtain ⟨q,hq,hqi⟩ := mem_closure_iff.1 hz' _ (hW.preimage e₂.continuous) hx
  exact level_overlap hφ hψ (hW.inter (e₂.isOpenMap _ isOpen_interior))
    ⟨e₂ q,hq,q,hqi,rfl⟩
    (inter_subset_left.trans (image_subset _ interior_subset))
    (inter_subset_right.trans (image_subset _ interior_subset))

/-- An element of `Γ_α` which moves `K_α` onto a set meeting `int K_α` is the identity. -/
theorem gam_eq_id {a : ℝ} {g : Point → Point} (hg : g ∈ Gam a)
    (h : (interior (K a) ∩ g '' K a).Nonempty) : g = id :=
  (level_interior_disjoint (gam_level_zero (id_mem_Gam a)) (gam_level_zero hg)
    (by simpa using h)).symm

end SlidingIFS

#print axioms SlidingIFS.tiling
#print axioms SlidingIFS.K_regular
#print axioms SlidingIFS.level_interior_disjoint
