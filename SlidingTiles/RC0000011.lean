import SlidingTiles.RC0000010
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# RC-0000011. Frequencies of the interior neighborhoods

Theorem 11: the Markov chain "choose one of the four subpieces, each with probability 1/4" on
the types of interior pieces, its unique stationary distribution, and the explicit frequencies.
-/

open Set
open scoped Classical
noncomputable section
namespace SlidingIFS

/-- The type of the subpiece `K_{wi}` of a piece of type `(A, B)`. -/
def childType (a : ℝ) (t : Circ × Circ) : Digit → Circ × Circ
  | .one => ((-2:ℤ)•t.1,e a 0)
  | .two => (e a 0,(-2:ℤ)•t.2)
  | .three => (e a 0,(-2:ℤ)•t.2)
  | .four => ((-2:ℤ)•t.2,e a 0)

/-- The four subpieces of a piece of type `(A, B)` have the types
`(-2A, e₀), (e₀, -2B), (e₀, -2B), (-2B, e₀)`. -/
theorem child_type {a : ℝ} {w : List Digit} {A B : Circ} (h : HasType a w A B) (i : Digit) :
    HasType a (w++[i]) (childType a (A,B) i).1 (childType a (A,B) i).2 := by
  obtain ⟨k,b,j,he,rfl,rfl⟩ := h
  refine ⟨2*k+childRow b i,childSign b i,childIdx j b i,?_,?_⟩
  · funext p
    have h₁ := congrFun he (f a i p)
    simp only [Function.comp] at h₁ ⊢
    rw [word_snoc, Equiv.trans_apply, h₁, rowMap_child]
    simp
  · have h₀ : off a (w.length+1) (2*k) = (-2:ℤ)•off a w.length k := by
      rw [off, if_neg (by omega)]; congr 2; omega
    have h₁ : off a (w.length+1) (2*k+1) = e a 0 := by
      rw [off, if_pos (by omega)]
    have h₂ : off a (w.length+1) (2*k+1+1) = (-2:ℤ)•off a w.length (k+1) := by
      rw [off, if_neg (by omega)]; congr 2; omega
    cases b <;> cases i <;>
      simp [childRow, childSign, childType, h₀, h₁, h₂]

theorem childType_mem {a : ℝ} {t : Circ × Circ} (ht : t ∈ Types a) (i : Digit) :
    childType a t i ∈ Types a := by
  obtain ⟨j,hj,rfl | rfl⟩ := ht <;> cases i <;> simp only [childType, ← e_succ]
  · exact ⟨1,le_rfl,Or.inr rfl⟩
  · exact ⟨j+1,by omega,Or.inl rfl⟩
  · exact ⟨j+1,by omega,Or.inl rfl⟩
  · exact ⟨j+1,by omega,Or.inr rfl⟩
  · exact ⟨j+1,by omega,Or.inr rfl⟩
  · exact ⟨1,le_rfl,Or.inl rfl⟩
  · exact ⟨1,le_rfl,Or.inl rfl⟩
  · exact ⟨1,le_rfl,Or.inr rfl⟩

/-- One step of the chain. -/
def Step (a : ℝ) (s t : Circ × Circ) : Prop := ∃ i, t = childType a s i

/-- The chain is irreducible on the types of interior pieces. -/
theorem irreducible (a : ℝ) {s t : Circ × Circ} (ht : t ∈ Types a) :
    Relation.ReflTransGen (Step a) s t := by
  have h₁ : ∃ x, Relation.ReflTransGen (Step a) s (x,e a 0) :=
    ⟨_,Relation.ReflTransGen.single ⟨.one,rfl⟩⟩
  obtain ⟨x,hx⟩ := h₁
  have up : ∀ j, Relation.ReflTransGen (Step a) s (e a 0,e a (j+1)) := by
    intro j
    induction j with
    | zero => exact hx.tail ⟨.two,by simp only [childType, ← e_succ]⟩
    | succ j ih => exact ih.tail ⟨.two,by simp only [childType, ← e_succ]⟩
  obtain ⟨j,hj,rfl | rfl⟩ := ht
  · obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    exact up i
  · obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    cases i with
    | zero => exact hx.tail ⟨.four,by simp only [childType, ← e_succ]⟩
    | succ i => exact (up i).tail ⟨.four,by simp only [childType, ← e_succ]⟩

/-- Transition probabilities. -/
def trans (a : ℝ) (s t : Circ × Circ) : ℝ := ∑ i : Digit, if childType a s i = t then 1/4 else 0

/-- `μ` is a stationary probability distribution on the finite set `T` of types. -/
structure Stationary (a : ℝ) (T : Finset (Circ × Circ)) (μ : Circ × Circ → ℝ) : Prop where
  supp : ∀ t ∉ T, μ t = 0
  nonneg : ∀ t, 0 ≤ μ t
  total : ∑ t ∈ T, μ t = 1
  stat : ∀ t, μ t = ∑ s ∈ T, μ s * trans a s t

theorem sum_digit (g : Digit → ℝ) : ∑ i : Digit, g i = g .one+g .two+g .three+g .four := by
  have : (Finset.univ : Finset Digit) = {.one,.two,.three,.four} := by decide
  rw [this]; simp; ring

/-- Weak form of stationarity. -/
theorem weak_form {a : ℝ} {T : Finset (Circ × Circ)} (hT : (T : Set _) = Types a)
    {ν : Circ × Circ → ℝ} (h : ∀ t, ν t = ∑ s ∈ T, ν s * trans a s t) (F : Circ × Circ → ℝ) :
    ∑ t ∈ T, ν t * F t = ∑ s ∈ T, ν s * ((F (childType a s .one)+F (childType a s .two)+
      F (childType a s .three)+F (childType a s .four))/4) := by
  have h₁ (s) (hs : s ∈ T) (i : Digit) :
      ∑ t ∈ T, (if childType a s i = t then (1/4:ℝ) else 0)*F t = F (childType a s i)/4 := by
    have hm : childType a s i ∈ T := by
      have : childType a s i ∈ (T : Set _) := by
        rw [hT]; exact childType_mem (hT ▸ hs) i
      exact this
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos hm]; ring
  calc ∑ t ∈ T, ν t * F t = ∑ t ∈ T, ∑ s ∈ T, ν s * (trans a s t * F t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        conv_lhs => rw [h t]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s ∈ T, ν s * ∑ t ∈ T, trans a s t * F t := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun s hs => ?_
        congr 1
        simp only [trans, Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun i _ => h₁ s hs i, sum_digit]
        ring

theorem zero_of_halving {C S x : ℝ} (h : ∀ n : ℕ, |x| ≤ C*S/2^n) : x = 0 := by
  by_contra hx
  obtain ⟨n,hn⟩ := small_pow (C*S) (abs_pos.2 hx)
  exact absurd (h n) (not_le.2 (hn n le_rfl))

/-- The stationary distribution is unique. -/
theorem stationary_unique {a : ℝ} {T : Finset (Circ × Circ)} (hT : (T : Set _) = Types a)
    {μ μ' : Circ × Circ → ℝ} (h : Stationary a T μ) (h' : Stationary a T μ') : μ = μ' := by
  let ν : Circ × Circ → ℝ := fun t => μ t-μ' t
  have hν : ∀ t, ν t = ∑ s ∈ T, ν s * trans a s t := by
    intro t
    simp only [ν, sub_mul, Finset.sum_sub_distrib]
    rw [← h.stat, ← h'.stat]
  have h0 : ∑ t ∈ T, ν t = 0 := by
    simp only [ν, Finset.sum_sub_distrib, h.total, h'.total, sub_self]
  have hw := weak_form hT hν
  let S := ∑ t ∈ T, |ν t|
  have bound (G : Circ × Circ → ℝ) (hG : ∀ x, |G x| ≤ 1) : |∑ t ∈ T, ν t*G t| ≤ 1*S := by
    rw [one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hG t)
  have hb : ∀ (n : ℕ) (g : Circ → ℝ), (∀ x, |g x| ≤ 1) → |∑ t ∈ T, ν t*g t.2| ≤ 1*S/2^n := by
    intro n
    induction n with
    | zero => intro g hg; simpa using bound (fun t => g t.2) (fun t => hg _)
    | succ n ih =>
      intro g hg
      have h₁ : ∑ t ∈ T, ν t*g t.2 = (∑ t ∈ T, ν t*g ((-2:ℤ)•t.2))/2 := by
        rw [hw (fun t => g t.2), Finset.sum_div]
        have : ∀ s ∈ T, ν s*((g (childType a s .one).2+g (childType a s .two).2+
            g (childType a s .three).2+g (childType a s .four).2)/4) =
            ν s*(g (e a 0)/2)+ν s*g ((-2:ℤ)•s.2)/2 := by
          intro s _; simp only [childType]; ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul,
          zero_add]
      rw [h₁, abs_div, abs_two, pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right (ih (fun x => g ((-2:ℤ)•x)) (fun x => hg _)) (by norm_num)
  have hb0 (g : Circ → ℝ) (hg : ∀ x, |g x| ≤ 1) : ∑ t ∈ T, ν t*g t.2 = 0 :=
    zero_of_halving fun n => hb n g hg
  have hA : ∀ (n : ℕ) (g : Circ → ℝ), (∀ x, |g x| ≤ 1) → |∑ t ∈ T, ν t*g t.1| ≤ 1*S/2^n := by
    intro n
    induction n with
    | zero => intro g hg; simpa using bound (fun t => g t.1) (fun t => hg _)
    | succ n ih =>
      intro g hg
      have h₁ : ∑ t ∈ T, ν t*g t.1 = (∑ t ∈ T, ν t*g ((-2:ℤ)•t.1))/4 := by
        rw [hw (fun t => g t.1), Finset.sum_div]
        have : ∀ s ∈ T, ν s*((g (childType a s .one).1+g (childType a s .two).1+
            g (childType a s .three).1+g (childType a s .four).1)/4) =
            ν s*(g (e a 0)/2)+(ν s*g ((-2:ℤ)•s.1)/4+(1/4)*(ν s*g ((-2:ℤ)•s.2))) := by
          intro s _; simp only [childType]; ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul,
          zero_add, Finset.sum_add_distrib, ← Finset.mul_sum,
          hb0 (fun x => g ((-2:ℤ)•x)) (fun x => hg _), mul_zero, add_zero]
      have h₂ := ih (fun x => g ((-2:ℤ)•x)) (fun x => hg _)
      rw [h₁, abs_div, pow_succ, ← div_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have h₃ := abs_nonneg (∑ t ∈ T, ν t*g ((-2:ℤ)•t.1))
      simp only at h₂
      linarith
  have hA0 (g : Circ → ℝ) (hg : ∀ x, |g x| ≤ 1) : ∑ t ∈ T, ν t*g t.1 = 0 :=
    zero_of_halving fun n => hA n g hg
  funext t
  by_cases ht : t ∈ T
  · let F : Circ × Circ → ℝ := fun s => if s = t then 1 else 0
    have hF (s) : |F s| ≤ 1 := by simp only [F]; split_ifs <;> simp
    have h₁ := hw F
    have h₂ : ∑ s ∈ T, ν s*F s = ν t := by
      simp only [F, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', if_pos ht]
    have h₃ : ∀ s ∈ T, ν s*((F (childType a s .one)+F (childType a s .two)+
        F (childType a s .three)+F (childType a s .four))/4) =
        (1/4)*(ν s*F ((-2:ℤ)•s.1,e a 0))+((1/2)*(ν s*F (e a 0,(-2:ℤ)•s.2))+
          (1/4)*(ν s*F ((-2:ℤ)•s.2,e a 0))) := by
      intro s _; simp only [childType]; ring
    rw [h₂, Finset.sum_congr rfl h₃, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hA0 (fun x => F ((-2:ℤ)•x,e a 0)) (fun x => hF _),
      hb0 (fun x => F (e a 0,(-2:ℤ)•x)) (fun x => hF _),
      hb0 (fun x => F ((-2:ℤ)•x,e a 0)) (fun x => hF _)] at h₁
    simp only [ν] at h₁
    linarith
  · rw [h.supp t ht, h'.supp t ht]

/-! ### The weights `2^{-j-1}` -/

/-- Indicator of the two states `(e₀, e_{j+1})` and `(e_{j+1}, e₀)`. -/
def ind (a : ℝ) (j : ℕ) (t : Circ × Circ) : ℝ :=
  (if (e a 0,e a (j+1)) = t then 1 else 0)+(if (e a (j+1),e a 0) = t then 1 else 0)

/-- The frequency of a type: the sum of the weights `2^{-j-1}` over all `j ≥ 1` with
`(e₀, e_j) = t`, and over all `j ≥ 1` with `(e_j, e₀) = t`. Here `j` is shifted by one. -/
def freq (a : ℝ) (t : Circ × Circ) : ℝ := ∑' j : ℕ, (1/2:ℝ)^(j+2)*ind a j t

theorem ind_bounds (a : ℝ) (j : ℕ) (t : Circ × Circ) : 0 ≤ ind a j t ∧ ind a j t ≤ 2 := by
  unfold ind; split_ifs <;> norm_num

theorem half_summable (r : ℕ) : Summable (fun j : ℕ => (1/2:ℝ)^(j+r)) := by
  simp only [pow_add]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

theorem half_tsum (r : ℕ) : ∑' j : ℕ, (1/2:ℝ)^(j+r) = 2*(1/2)^r := by
  simp only [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem weight_summable {g : ℕ → ℝ} {C : ℝ} (hg : ∀ j, 0 ≤ g j ∧ g j ≤ C) :
    Summable (fun j : ℕ => (1/2:ℝ)^(j+2)*g j) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hg j).1)
    (fun j => mul_le_mul_of_nonneg_left (hg j).2 (by positivity)) ((half_summable 2).mul_right C)

theorem freq_summable (a : ℝ) (t : Circ × Circ) :
    Summable (fun j : ℕ => (1/2:ℝ)^(j+2)*ind a j t) :=
  weight_summable (fun j => ind_bounds a j t)

theorem ind_sum {a : ℝ} {T : Finset (Circ × Circ)} (hT : (T : Set _) = Types a) (j : ℕ)
    (g : Circ × Circ → ℝ) :
    ∑ t ∈ T, ind a j t*g t = g (e a 0,e a (j+1))+g (e a (j+1),e a 0) := by
  have h₁ : (e a 0,e a (j+1)) ∈ T := by
    have : (e a 0,e a (j+1)) ∈ (T : Set _) := by rw [hT]; exact ⟨j+1,by omega,Or.inl rfl⟩
    exact this
  have h₂ : (e a (j+1),e a 0) ∈ T := by
    have : (e a (j+1),e a 0) ∈ (T : Set _) := by rw [hT]; exact ⟨j+1,by omega,Or.inr rfl⟩
    exact this
  simp only [ind, add_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos h₁, if_pos h₂]

theorem freq_sum {a : ℝ} {T : Finset (Circ × Circ)} (hT : (T : Set _) = Types a)
    (g : Circ × Circ → ℝ) : ∑ t ∈ T, freq a t*g t =
      ∑' j : ℕ, (1/2:ℝ)^(j+2)*(g (e a 0,e a (j+1))+g (e a (j+1),e a 0)) := by
  simp only [freq, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun t _ => (freq_summable a t).mul_right (g t))]
  refine tsum_congr fun j => ?_
  rw [← ind_sum hT j g, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The sums of the weights `2^{-j-1}` form a stationary distribution. -/
theorem freq_stationary {a : ℝ} {T : Finset (Circ × Circ)} (hT : (T : Set _) = Types a) :
    Stationary a T (freq a) := by
  refine ⟨fun t ht => ?_,fun t => tsum_nonneg fun j => mul_nonneg (by positivity)
    (ind_bounds a j t).1,?_,fun t => ?_⟩
  · have h (j : ℕ) : (1/2:ℝ)^(j+2)*ind a j t = 0 := by
      have h₁ : (e a 0,e a (j+1)) ≠ t := by
        rintro rfl
        apply ht
        have : (e a 0,e a (j+1)) ∈ (T : Set _) := by rw [hT]; exact ⟨j+1,by omega,Or.inl rfl⟩
        exact this
      have h₂ : (e a (j+1),e a 0) ≠ t := by
        rintro rfl
        apply ht
        have : (e a (j+1),e a 0) ∈ (T : Set _) := by rw [hT]; exact ⟨j+1,by omega,Or.inr rfl⟩
        exact this
      simp [ind, h₁, h₂]
    simp only [freq, h, tsum_zero]
  · have := freq_sum hT (fun _ => 1)
    simp only [mul_one] at this
    rw [this, tsum_mul_right, half_tsum]; norm_num
  · rw [freq_sum hT (fun s => trans a s t)]
    have hstep (j : ℕ) : trans a (e a 0,e a (j+1)) t+trans a (e a (j+1),e a 0) t =
        (ind a 0 t+ind a (j+1) t)/2 := by
      have hq (c : Prop) [Decidable c] : (if c then (1/4:ℝ) else 0) = (if c then 1 else 0)/4 := by
        split_ifs <;> norm_num
      simp only [trans, sum_digit, childType, ind, ← e_succ, zero_add, hq]
      ring
    simp only [hstep]
    have h₁ : Summable (fun j : ℕ => (1/2:ℝ)^(j+3)*ind a (j+1) t) := by
      have := (summable_nat_add_iff 1).2 (freq_summable a t)
      simpa only [add_right_comm] using this
    have h₂ : (fun j : ℕ => (1/2:ℝ)^(j+2)*((ind a 0 t+ind a (j+1) t)/2)) =
        fun j => (1/2:ℝ)^(j+3)*ind a 0 t+(1/2:ℝ)^(j+3)*ind a (j+1) t := by
      funext j; rw [pow_succ (1/2:ℝ) (j+2)]; ring
    rw [h₂, ((half_summable 3).mul_right _).tsum_add h₁, tsum_mul_right, half_tsum, freq,
      (freq_summable a t).tsum_eq_zero_add]
    congr 1
    norm_num

/-! ### Explicit frequencies -/

/-- The sum of the weights of the indices `j ≡ j₀` modulo the period. -/
theorem periodic_weight {Q : ℕ} (hQ : 0 < Q) {i : ℕ} (hi : i < Q) (g : ℕ → ℝ)
    (hg : ∀ j, g (j+Q) = g j) (hg' : ∀ j < Q, g j = if j = i then 1 else 0) :
    ∑' j : ℕ, (1/2:ℝ)^(j+2)*g j = (2:ℝ)^Q*(1/2)^(i+2)/(2^Q-1) := by
  have hb : ∀ j, 0 ≤ g j ∧ g j ≤ 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases h : j < Q
      · rw [hg' j h]; split_ifs <;> norm_num
      · have := ih (j-Q) (by omega)
        rwa [← hg, Nat.sub_add_cancel (by omega)] at this
  have hs := weight_summable hb
  have h₁ := hs.sum_add_tsum_nat_add Q
  have h₂ : ∑ j ∈ Finset.range Q, (1/2:ℝ)^(j+2)*g j = (1/2)^(i+2) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hg' j (Finset.mem_range.1 hj)])]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hi)]
  have h₃ : ∑' j : ℕ, (1/2:ℝ)^(j+Q+2)*g (j+Q) = (1/2)^Q*∑' j : ℕ, (1/2:ℝ)^(j+2)*g j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [hg, show j+Q+2 = Q+(j+2) by ring, pow_add _ Q]; ring
  rw [h₂, h₃] at h₁
  have hq : (1:ℝ) < 2^Q := one_lt_pow₀ (by norm_num) hQ.ne'
  rw [eq_div_iff (by linarith)]
  have h₄ : (2:ℝ)^Q*(1/2)^Q = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(2:ℝ)^Q)*h₁+(∑' j : ℕ, (1/2:ℝ)^(j+2)*g j)*h₄

theorem period_ind {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) (hk : k ≤ 3)
    {i : ℕ} (hi : i < P m) :
    ∑' j : ℕ, (1/2:ℝ)^(j+2)*(if e (par p k m) (j+1) = e (par p k m) (i+1) then 1 else 0) =
      (2:ℝ)^(P m)*(1/2)^(i+2)/(2^(P m)-1) := by
  have hP := P_pos hm
  have hper (j : ℕ) : e (par p k m) (j+P m) = e (par p k m) j :=
    (lemma_7 hm hc).2.1 j (by omega)
  apply periodic_weight hP hi (fun j => if e (par p k m) (j+1) = e (par p k m) (i+1) then 1 else 0)
  · intro j
    rw [show j+P m+1 = (j+1)+P m by ring, hper]
  · intro j hj
    have hinj : e (par p k m) (j+1) = e (par p k m) (i+1) ↔ j = i := by
      constructor
      · intro h
        rcases lt_trichotomy j i with h' | h' | h'
        · exfalso
          have := ((lemma_7 hm hc).2.2 (j+1) (i-j) (by omega)
            (by rw [show j+1+(i-j) = i+1 by omega]; exact h.symm)).2
          have := Nat.le_of_dvd (by omega) this
          omega
        · exact h'
        · exfalso
          have := ((lemma_7 hm hc).2.2 (i+1) (j-i) (by omega)
            (by rw [show i+1+(j-i) = j+1 by omega]; exact h)).2
          have := Nat.le_of_dvd (by omega) this
          omega
      · rintro rfl; rfl
    simp only [hinj]

/-- Explicit frequencies when `16 ∤ q`: `1/(2^P-1)` for `(e₀,e₀)`, and `2^{P-1-j}/(2^P-1)` for
`(e₀,e_j)` and `(e_j,e₀)` with `1 ≤ j < P`. -/
theorem explicit_frequencies {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ))
    (hk : k ≤ 3) :
    freq (par p k m) (e (par p k m) 0,e (par p k m) 0) = 1/(2^(P m)-1) ∧
    ∀ j, 1 ≤ j → j < P m →
      freq (par p k m) (e (par p k m) 0,e (par p k m) j) = 2^(P m-1-j)/(2^(P m)-1) ∧
      freq (par p k m) (e (par p k m) j,e (par p k m) 0) = 2^(P m-1-j)/(2^(P m)-1) := by
  have hP := P_pos hm
  have hp1 : (1:ℝ) < 2^(P m) := one_lt_pow₀ (by norm_num) hP.ne'
  have hper0 : e (par p k m) (P m-1+1) = e (par p k m) 0 := by
    rw [Nat.sub_add_cancel hP]
    have := (lemma_7 hm hc).2.1 0 (by omega)
    rwa [zero_add] at this
  constructor
  · have h := period_ind hm hc hk (i := P m-1) (by omega)
    rw [hper0] at h
    have h₁ : freq (par p k m) (e (par p k m) 0,e (par p k m) 0) =
        2*∑' j : ℕ, (1/2:ℝ)^(j+2)*
          (if e (par p k m) (j+1) = e (par p k m) 0 then 1 else 0) := by
      rw [freq, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp only [ind, Prod.mk.injEq, true_and, and_true]; ring
    rw [h₁, h]
    obtain ⟨r,hr⟩ : ∃ r, P m = r+1 := ⟨P m-1,by omega⟩
    rw [hr] at hp1 ⊢
    have h₄ : (2:ℝ)^r*(1/2)^r = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_div_assoc]
    congr 1
    rw [show r+1-1+2 = r+2 by omega, pow_succ, pow_add]
    linear_combination h₄
  · intro j hj hjP
    obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
    have hne : e (par p k m) (i+1) ≠ e (par p k m) 0 := by
      intro h
      have := ((lemma_7 hm hc).2.2 0 (i+1) (by omega) (by rw [zero_add]; exact h)).2
      have := Nat.le_of_dvd (by omega) this
      omega
    have hval : (2:ℝ)^(P m)*(1/2)^(i+2)/(2^(P m)-1) = 2^(P m-1-(i+1))/(2^(P m)-1) := by
      congr 1
      obtain ⟨r,hr⟩ : ∃ r, P m = r+(i+2) := ⟨P m-(i+2),by omega⟩
      rw [hr, show r+(i+2)-1-(i+1) = r by omega, pow_add, mul_assoc, ← mul_pow]
      norm_num
    have h := period_ind hm hc hk (i := i) (by omega)
    rw [hval] at h
    constructor
    · rw [← h, freq]
      refine tsum_congr fun j => ?_
      have : ¬ (e (par p k m) (j+1) = e (par p k m) 0 ∧
          e (par p k m) 0 = e (par p k m) (i+1)) := fun h => hne h.2.symm
      simp only [ind, Prod.mk.injEq, true_and, this, if_false, add_zero]
    · rw [← h, freq]
      refine tsum_congr fun j => ?_
      have : ¬ (e (par p k m) 0 = e (par p k m) (i+1) ∧
          e (par p k m) (j+1) = e (par p k m) 0) := fun h => hne h.1.symm
      simp only [ind, Prod.mk.injEq, and_true, this, if_false, zero_add]

/-- For `P ≥ 2` the types `(e₀,e₁)` and `(e₁,e₀)` together have frequency larger than `1/2`. -/
theorem two_types_majority {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ))
    (hk : k ≤ 3) (hP : 2 ≤ P m) :
    1/2 < freq (par p k m) (e (par p k m) 0,e (par p k m) 1)+
      freq (par p k m) (e (par p k m) 1,e (par p k m) 0) := by
  obtain ⟨h₁,h₂⟩ := (explicit_frequencies hm hc hk).2 1 le_rfl (by omega)
  rw [h₁, h₂]
  obtain ⟨r,hr⟩ : ∃ r, P m = r+2 := ⟨P m-2,by omega⟩
  rw [hr, show r+2-1-1 = r by omega]
  have h : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  rw [← add_div, lt_div_iff₀ (by rw [pow_add]; linarith), pow_add]
  linarith

/-- **Theorem 11.** For rational `α` the chain on the types of interior pieces is finite and
irreducible, it has exactly one stationary distribution, and this is `freq`. -/
theorem theorem_11 {p : ℤ} {k m : ℕ} (hm : Odd m) (hc : IsCoprime p (2^k*m : ℤ)) :
    ∃ T : Finset (Circ × Circ), (T : Set _) = Types (par p k m) ∧
      (∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (Step (par p k m)) s t) ∧
      ∀ μ, Stationary (par p k m) T μ ↔ μ = freq (par p k m) := by
  have hf : (Types (par p k m)).Finite := by
    have h := (orbit_finite hm hc).subset (tail_subset _)
    rw [types_eq]
    exact (h.image _).union (h.image _)
  have hT : (hf.toFinset : Set _) = Types (par p k m) := hf.coe_toFinset
  refine ⟨hf.toFinset,hT,fun s _ t ht => ?_,fun μ => ⟨fun h => ?_,?_⟩⟩
  · exact irreducible _ (hf.mem_toFinset.1 ht)
  · exact stationary_unique hT h (freq_stationary hT)
  · rintro rfl
    exact freq_stationary hT

end SlidingIFS

#print axioms SlidingIFS.child_type
#print axioms SlidingIFS.theorem_11
#print axioms SlidingIFS.explicit_frequencies
#print axioms SlidingIFS.two_types_majority
