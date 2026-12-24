import SlidingTiles.RC0000007
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# RC-0000008. The orbit of `e₀` and the multiplicative order of `-2`

Lemma 7. Throughout, `α = p/q` in lowest terms and `q = 2^k m` with `m` odd.
-/

open Set
noncomputable section
namespace SlidingIFS

/-- `P = ord_{3m}(-2)`. -/
def P (m : ℕ) : ℕ := orderOf (-2 : ZMod (3*m))

/-- `L(q) = P + s` with `s = max(k-3, 0)` (truncated subtraction). -/
def L (k m : ℕ) : ℕ := P m + (k-3)

/-- The parameter `α = p/(2^k m)`. -/
def par (p : ℤ) (k m : ℕ) : ℝ := (p:ℝ)/((2:ℝ)^k*m)

theorem P_dvd_iff (m d : ℕ) : P m ∣ d ↔ (3*m : ℤ) ∣ (-2)^d-1 := by
  rw [P, orderOf_dvd_iff_pow_eq_one, ← sub_eq_zero]
  have h : ((-2 : ZMod (3*m))^d-1) = (((-2)^d-1 : ℤ) : ZMod (3*m)) := by push_cast; rfl
  rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rfl

theorem P_pos {m : ℕ} (hm : Odd m) : 0 < P m := by
  have hm0 : 0 < m := hm.pos
  haveI : NeZero (3*m) := ⟨by omega⟩
  have hc : IsCoprime (-2:ℤ) ((3*m : ℕ):ℤ) := by
    rw [IsCoprime.neg_left_iff, Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 (3*m) :=
      (Nat.coprime_two_left).2 ((by decide : Odd 3).mul hm)
    exact_mod_cast this
  have hu : IsUnit (-2 : ZMod (3*m)) := by
    obtain ⟨x,y,hxy⟩ := hc
    have h := congrArg (Int.cast : ℤ → ZMod (3*m)) hxy
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, Int.cast_one] at h
    refine isUnit_of_mul_eq_one _ (x : ZMod (3*m)) ?_
    push_cast at h
    linear_combination h
  obtain ⟨u,hu⟩ := hu
  have : (-2 : ZMod (3*m)) = u := hu.symm
  rw [P, this, orderOf_units]
  exact orderOf_pos u

theorem par_eq_dvd {p : ℤ} {k m : ℕ} (hm : Odd m) (x y : ℤ) :
    (((x:ℝ)*(8*par p k m/3) : ℝ) : Circ) = (((y:ℝ)*(8*par p k m/3) : ℝ) : Circ) ↔
      (3*2^k*m : ℤ) ∣ (x-y)*(8*p) := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  have h2 : (2:ℝ)^k ≠ 0 := by positivity
  have hq : par p k m*((2:ℝ)^k*m) = p := by rw [par]; field_simp
  rw [circ_eq]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    have : ((x:ℝ)-y)*(8*p) = 3*2^k*m*z := by
      rw [← hq]; linear_combination (3*2^k*(m:ℝ))*hz
    exact_mod_cast this
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    have hz : ((x:ℝ)-y)*(8*p) = 3*2^k*m*z := by exact_mod_cast hz
    rw [← hq] at hz
    have h0 : (3*2^k*(m:ℝ)) ≠ 0 := by positivity
    apply mul_left_cancel₀ h0
    linear_combination hz

theorem e_eq_dvd {p : ℤ} {k m : ℕ} (hm : Odd m) (i j : ℕ) :
    e (par p k m) i = e (par p k m) j ↔ (3*2^k*m : ℤ) ∣ ((-2)^i-(-2)^j)*(8*p) := by
  rw [← par_eq_dvd hm, e, e]; push_cast; rfl

theorem three_dvd (d : ℕ) : (3:ℤ) ∣ (-2)^d-1 := by
  have h := Dvd.dvd.trans (show (3:ℤ) ∣ -2-1 by norm_num) (sub_dvd_pow_sub_pow (-2:ℤ) 1 d)
  rwa [one_pow] at h

/-- The full description of coincidences in the orbit: `e_{i+d} = e_i` with `d ≥ 1` holds if and
only if `i ≥ s` and `P ∣ d`. So the preperiod is `s` and the period is `P`. -/
theorem orbit_coincidence {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ))
    (i : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    e (par p k m) (i+d) = e (par p k m) i ↔ k-3 ≤ i ∧ P m ∣ d := by
  rw [e_eq_dvd hm, P_dvd_iff]
  have hfac : ((-2:ℤ)^(i+d)-(-2)^i)*(8*p) = ((-2)^i*8)*p*((-2)^d-1) := by ring
  rw [hfac]
  have hpow : ((-2:ℤ))^i*8 = (-1)^i*2^(i+3) := by
    rw [pow_add, show (-2:ℤ) = (-1)*2 by norm_num, mul_pow]; ring
  have hodd : Odd ((-2:ℤ)^d-1) := by
    apply Even.sub_odd _ odd_one
    exact (by decide : Even (-2:ℤ)).pow_of_ne_zero (by omega)
  have hm2 : IsCoprime (m:ℤ) 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast (Nat.coprime_two_right).2 hm
  have hcp : IsCoprime (m:ℤ) p := (IsCoprime.of_mul_right_right hc).symm
  have h8 : IsCoprime (m:ℤ) ((-2)^i*8) := by
    rw [hpow]
    exact IsCoprime.mul_right (isCoprime_one_right.neg_right.pow_right) hm2.pow_right
  constructor
  · intro h
    constructor
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · omega
      have hp2 : IsCoprime (2:ℤ) p :=
        ((IsCoprime.pow_right_iff hk).1 (IsCoprime.of_mul_right_left hc)).symm
      have ho2 : IsCoprime (2:ℤ) ((-2)^d-1) := by
        obtain ⟨t,ht⟩ := hodd
        exact ⟨-t,1,by rw [ht]; ring⟩
      have h₁ : (2:ℤ)^k ∣ ((-2)^i*8)*p*((-2)^d-1) := by
        refine Dvd.dvd.trans ⟨3*m,by ring⟩ h
      have h₂ := (IsCoprime.pow_left ho2).dvd_of_dvd_mul_right h₁
      have h₃ := (IsCoprime.pow_left hp2).dvd_of_dvd_mul_right h₂
      rw [hpow] at h₃
      have h₄ : (2:ℤ)^k ∣ 2^(i+3) := by
        have := h₃.mul_left ((-1)^i)
        rwa [← mul_assoc, ← mul_pow, show (-1:ℤ)*(-1) = 1 by norm_num, one_pow, one_mul] at this
      have h₅ : (2:ℕ)^k ∣ 2^(i+3) := by exact_mod_cast h₄
      have := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h₅
      omega
    · by_cases h3 : (3:ℤ) ∣ p
      · have h3m : IsCoprime (3:ℤ) m := by
          obtain ⟨t,rfl⟩ := h3
          exact (IsCoprime.of_mul_right_left hcp).symm
        refine h3m.mul_dvd (three_dvd d) ?_
        have h₁ : (m:ℤ) ∣ ((-2)^i*8)*p*((-2)^d-1) := Dvd.dvd.trans ⟨3*2^k,by ring⟩ h
        exact (h8.mul_right hcp).dvd_of_dvd_mul_left h₁
      · have h3p : IsCoprime (3:ℤ) p :=
          (Int.prime_three.coprime_iff_not_dvd).2 h3
        have h38 : IsCoprime (3:ℤ) ((-2)^i*8) := by
          have h32 : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
          rw [hpow]
          exact IsCoprime.mul_right (isCoprime_one_right.neg_right.pow_right) h32.pow_right
        have h₁ : (3*m:ℤ) ∣ ((-2)^i*8)*p*((-2)^d-1) := Dvd.dvd.trans ⟨2^k,by ring⟩ h
        exact ((h38.mul_right h3p).mul_left (h8.mul_right hcp)).dvd_of_dvd_mul_left h₁
  · rintro ⟨h₁,h₂⟩
    have h₃ : (2:ℤ)^k ∣ (-2)^i*8 := by
      rw [hpow]
      exact (pow_dvd_pow 2 (by omega)).mul_left _
    have := mul_dvd_mul (h₃.mul_right p) h₂
    refine Dvd.dvd.trans ⟨1,by ring⟩ this

theorem orbit_injOn {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    Set.InjOn (e (par p k m)) (Iio (L k m)) := by
  have key : ∀ i j, i < j → j < L k m → e (par p k m) i ≠ e (par p k m) j := by
    intro i j hij hj h
    obtain ⟨d,rfl⟩ : ∃ d, j = i+d := ⟨j-i,by omega⟩
    obtain ⟨h₁,h₂⟩ := (orbit_coincidence hm hc i (by omega)).1 h.symm
    have := Nat.le_of_dvd (by omega) h₂
    rw [L] at hj
    omega
  intro i hi j hj h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd h (key i j h' hj)
  · exact h'
  · exact absurd h.symm (key j i h' hi)

theorem orbit_eq_image {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    range (e (par p k m)) = e (par p k m) '' Iio (L k m) := by
  apply Subset.antisymm _ (image_subset_range _ _)
  rintro _ ⟨j,rfl⟩
  have hP := P_pos hm
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < L k m
    · exact ⟨j,h,rfl⟩
    · rw [L] at h
      obtain ⟨i,rfl⟩ : ∃ i, j = i+P m := ⟨j-P m,by omega⟩
      rw [(orbit_coincidence hm hc i hP).2 ⟨by omega,dvd_rfl⟩]
      exact ih i (by omega)

/-- **Lemma 7.** The orbit `e₀, e₁, …` has `L(q) = P + s` different points, preperiod `s` and
period `P`. -/
theorem lemma_7 {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    (range (e (par p k m))).ncard = L k m ∧
    (∀ i, k-3 ≤ i → e (par p k m) (i+P m) = e (par p k m) i) ∧
    (∀ i d, 1 ≤ d → e (par p k m) (i+d) = e (par p k m) i → k-3 ≤ i ∧ P m ∣ d) := by
  refine ⟨?_,fun i hi => (orbit_coincidence hm hc i (P_pos hm)).2 ⟨hi,dvd_rfl⟩,
    fun i d hd h => (orbit_coincidence hm hc i hd).1 h⟩
  rw [orbit_eq_image hm hc, Set.ncard_image_of_injOn (orbit_injOn hm hc), ← Finset.coe_range,
    Set.ncard_coe_Finset, Finset.card_range]

theorem orbit_finite {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    (range (e (par p k m))).Finite := by
  rw [orbit_eq_image hm hc]; exact (Set.finite_Iio _).image _

/-- For irrational `α` all points `e_j` are different. -/
theorem orbit_irrational {a : ℝ} (ha : Irrational a) : Function.Injective (e a) := by
  intro i j h
  by_contra hij
  obtain ⟨z,hz⟩ := circ_eq.1 h
  have hp : (-2:ℝ)^i-(-2:ℝ)^j ≠ 0 := by
    intro h0
    have h1 := congrArg abs (sub_eq_zero.1 h0)
    simp only [abs_pow, abs_neg, abs_two] at h1
    exact hij ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective h1)
  apply ha
  refine ⟨3*z/(8*((-2)^i-(-2)^j)),?_⟩
  push_cast
  rw [div_eq_iff (by simpa using hp)]
  linarith

end SlidingIFS

#print axioms SlidingIFS.lemma_7
#print axioms SlidingIFS.orbit_irrational
