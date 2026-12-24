import SlidingTiles.RC0000011

/-!
# RC-0000012. Bandt's convention

The remark after Corollary 9: if neighbors with only one common point are neglected, there are
exactly `L(q)` interior neighborhoods, and again one neighborhood if and only if `q ∣ 8`.
-/

open Set
noncomputable section
namespace SlidingIFS

/-- `K_α ∩ h(K_α)` has more than one point. -/
def MeetsMore (a : ℝ) (h : Point → Point) : Prop := (K a ∩ h '' K a).Nontrivial

/-- The neighborhood without the neighbors which have only one point in common with the piece. -/
def Nbhd' (a : ℝ) (w : List Digit) : Set (Point → Point) := {h ∈ Nbhd a w | MeetsMore a h}

def Nset' (a : ℝ) (B : Circ) : Set (Point → Point) :=
  {h | ∃ b k, h = R a b k ∧ h ≠ id ∧ MeetsMore a h} ∪
  {h | ∃ s : ℝ, (s : Circ) = B ∧ (0 < s ∧ s < 2) ∧ h = affine false s (-2)}

/-- Two pieces separated by a line, related by a translation, have only one common point. -/
theorem down_single (a t : ℝ) : ¬ MeetsMore a (affine true t (-1)) := by
  have key : ∀ q ∈ K a ∩ affine true t (-1) '' K a, q = (cc a+t,-1) := by
    rintro _ ⟨hx,⟨x,y⟩,hy,rfl⟩
    rw [aff_true] at hx ⊢
    have h₁ := K_strip hx
    have h₂ := K_strip hy
    simp only at h₁ h₂
    obtain rfl : y = 0 := by linarith
    rw [K_top.1 hy]; simp
  rintro ⟨x,hx,y,hy,hne⟩
  exact hne ((key x hx).trans (key y hy).symm)

theorem up_single (a t : ℝ) : ¬ MeetsMore a (affine true (-t) 1) := by
  have key : ∀ q ∈ K a ∩ affine true (-t) 1 '' K a, q = (cc a,0) := by
    rintro _ ⟨hx,⟨x,y⟩,hy,rfl⟩
    rw [aff_true] at hx ⊢
    have h₁ := K_strip hx
    have h₂ := K_strip hy
    simp only at h₁ h₂
    obtain rfl : y = -1 := by linarith
    have := K_top.1 (show (x+-t,0) ∈ K a by simpa using hx)
    simp [this]
  rintro ⟨x,hx,y,hy,hne⟩
  exact hne ((key x hx).trans (key y hy).symm)

theorem apex_single (a s : ℝ) : ¬ MeetsMore a (affine false s 0) := by
  have key : ∀ q ∈ K a ∩ affine false s 0 '' K a, q = (cc a,0) := by
    rintro _ ⟨hx,⟨x,y⟩,hy,rfl⟩
    rw [aff_false] at hx ⊢
    have h₁ := K_strip hx
    have h₂ := K_strip hy
    simp only at h₁ h₂
    obtain rfl : y = 0 := by linarith
    have := K_top.1 (show (-x+s,0) ∈ K a by simpa using hx)
    simp [this]
  rintro ⟨x,hx,y,hy,hne⟩
  exact hne ((key x hx).trans (key y hy).symm)

/-- The common points of `K_α` and `h_s(K_α)` form the segment `[max(0,s-1), min(1,s)] × {-1}`. -/
theorem base_inter (a s : ℝ) : K a ∩ affine false s (-2) '' K a = segment s := by
  ext q
  constructor
  · rintro ⟨hx,⟨x,y⟩,hy,rfl⟩
    rw [aff_false] at hx ⊢
    have h₁ := K_strip hx
    have h₂ := K_strip hy
    simp only at h₁ h₂
    obtain rfl : y = -1 := by linarith
    have h₃ := K_bot.1 hy
    have h₄ := K_bot.1 (show (-x+s,-1) ∈ K a by convert hx using 2; norm_num)
    refine ⟨-x+s,⟨max_le (by linarith) (by linarith),le_min (by linarith) (by linarith)⟩,?_⟩
    apply Prod.ext <;> norm_num
  · rintro ⟨x,hx,rfl⟩
    have h₁ := max_le_iff.1 hx.1
    have h₂ := le_min_iff.1 hx.2
    refine ⟨K_bot.2 ⟨h₁.1,h₂.1⟩,(s-x,-1),K_bot.2 ⟨by linarith,by linarith⟩,?_⟩
    rw [aff_false]; apply Prod.ext <;> norm_num

theorem base_more (a s : ℝ) : MeetsMore a (affine false s (-2)) ↔ 0 < s ∧ s < 2 := by
  rw [MeetsMore, base_inter]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hne⟩
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have h₁ := max_le_iff.1 hx.1
    have h₂ := le_min_iff.1 hx.2
    have h₃ := max_le_iff.1 hy.1
    have h₄ := le_min_iff.1 hy.2
    rcases lt_or_gt_of_ne hxy with h | h <;> constructor <;> linarith
  · intro hs
    obtain ⟨h₁,h₂⟩ := segment_length hs
    refine ⟨_,⟨_,⟨le_rfl,by linarith⟩,rfl⟩,_,⟨_,⟨by linarith,le_rfl⟩,rfl⟩,fun h => ?_⟩
    have := (Prod.mk.inj h).1
    linarith

/-- In Bandt's convention the neighborhood is determined by the offset `B` at the base alone. -/
theorem nbhd'_eq {a : ℝ} {w : List Digit} (hw : InteriorWord a w) {A B : Circ}
    (hT : HasType a w A B) : Nbhd' a w = Nset' a B := by
  ext h
  rw [Nbhd', mem_sep_iff, lemma_5 hw hT]
  constructor
  · rintro ⟨((⟨b,k,h₁,h₂,_⟩ | (⟨s,hs,_,rfl⟩ | ⟨t,_,_,rfl⟩)) | (⟨t,_,_,rfl⟩ | ⟨_,rfl⟩)),hm⟩
    · exact Or.inl ⟨b,k,h₁,h₂,hm⟩
    · exact Or.inr ⟨s,hs,(base_more a s).1 hm,rfl⟩
    · exact absurd hm (down_single a t)
    · exact absurd hm (up_single a t)
    · exact absurd hm (apex_single a _)
  · rintro (⟨b,k,h₁,h₂,hm⟩ | ⟨s,hs,hr,rfl⟩)
    · exact ⟨Or.inl (Or.inl ⟨b,k,h₁,h₂,hm.nonempty⟩),hm⟩
    · exact ⟨Or.inl (Or.inr (Or.inl ⟨s,hs,⟨hr.1.le,hr.2.le⟩,rfl⟩)),(base_more a s).2 hr⟩

theorem Nset'_injective (a : ℝ) : Function.Injective (Nset' a) := by
  intro B B' h
  have hrep : ∃ s : ℝ, (s : Circ) = B ∧ 0 < s ∧ s < 2 := by
    obtain ⟨s,h₀,h₁,hs⟩ := circ_rep B
    refine ⟨s+1,?_,by linarith,by linarith⟩
    have := circ_int s 1
    push_cast at this
    rw [this, hs]
  obtain ⟨s,hs,hr⟩ := hrep
  have hm : affine false s (-2) ∈ Nset' a B := Or.inr ⟨s,hs,hr,rfl⟩
  rw [h] at hm
  rcases hm with ⟨b,k,h',_⟩ | ⟨s',hs',_,h'⟩
  · obtain ⟨rfl,_,h'⟩ := affine_inj h'
    norm_num at h'
  · obtain ⟨_,rfl,_⟩ := affine_inj h'
    rw [← hs, hs']

def Nbhds' (a : ℝ) : Set (Set (Point → Point)) := {N | ∃ w, InteriorWord a w ∧ N = Nbhd' a w}

theorem nbhds'_eq (a : ℝ) : Nbhds' a = Nset' a '' range (e a) := by
  ext N
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨A,B,hT⟩ := hasType_exists a w
    refine ⟨B,?_,(nbhd'_eq hw hT).symm⟩
    obtain ⟨j,_,h | h⟩ := interior_type hw hT
    · exact ⟨j,(Prod.mk.inj h).2.symm⟩
    · exact ⟨0,(Prod.mk.inj h).2.symm⟩
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    have : ∃ A, (A,e a j) ∈ Types a := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨e a 1,1,le_rfl,Or.inr rfl⟩
      · exact ⟨e a 0,j,hj,Or.inl rfl⟩
    obtain ⟨A,hA⟩ := this
    obtain ⟨w,hw,hT⟩ := types_occur a hA
    exact ⟨w,hw,(nbhd'_eq hw hT).symm⟩

/-- **Bandt's convention.** There are exactly `L(q)` interior neighborhoods, and there is only one
if and only if `q` divides `8`. -/
theorem bandt_convention {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    (Nbhds' (par p k m)).ncard = L k m ∧
      ((Nbhds' (par p k m)).ncard = 1 ↔ 2^k*m ∣ 8) := by
  have h : (Nbhds' (par p k m)).ncard = L k m := by
    rw [nbhds'_eq, Set.ncard_image_of_injective _ (Nset'_injective _), (lemma_7 hm hc).1]
  refine ⟨h,?_⟩
  rw [h, dvd_eight_iff hm]
  have hP := P_pos hm
  constructor
  · intro h
    rw [L] at h
    exact ⟨by omega,P_eq_one (by omega)⟩
  · rintro ⟨hk,rfl⟩
    rw [L, P_one]; omega

end SlidingIFS

#print axioms SlidingIFS.bandt_convention
