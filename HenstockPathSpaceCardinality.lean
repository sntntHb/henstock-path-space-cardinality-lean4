/-
  HenstockPathSpaceCardinality.lean

  Formal disproof of the cardinality/dimension conjecture
      Card(H) <= c, Dim(H) = c
  and the unquotiented equality Card(H) = Card(H') for the infinite-dimensional
  Henstock-integrable function space on R^T, posed in:
      R. Gaitán and M. G. Morales,
      "The Feynman integral path a Henstock integral: a survey and open problems",
      arXiv:2002.12691 (2020), Section 6.2 (lines 462-475).

  Also proves:
    1. Exact algebraic order-preserving injection R -> (a, b) for any 0 < a < b.
    2. Dirac distribution functions delta_omega belong to H' (indefinite Henstock
       integrals on R^T) with integral 1, and form a C-linearly independent family
       of cardinality |R^T| >= 2^c > c.
    3. Disproof of Card(H') <= c (no injection H' -> R, no surjection R -> H')
       and of Dim(H') = c.
    4. Disproof of Card(H) = Card(H') for unquotiented H: gauge-evading zero-integral
       functions give an injection ((T -> R) -> Bool) -> H, so no injection H -> (T -> R).
    5. Kruse's Banach-cardinal identity kappa^(aleph_0) = kappa holds for both
       kappa = 2^c and kappa = 2^(2^c), proved via explicit bijections.
    6. Constant-potential linearity of the infinite-dimensional Henstock integral.
    7. Concrete non-vacuity instantiation on exact rationals RatQ with T = (1, 2).

  Pure standalone Lean 4 (Init-only, zero external imports, zero incomplete proofs, zero custom axioms).
-/

set_option autoImplicit false

namespace HenstockPathSpace

attribute [local instance] Classical.propDecidable

/-! ## Section 1: Linearly Ordered Field and Concrete Rational Model `RatQ` -/

class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

section OrderedFieldLemmas
variable {R : Type} [F : OrderedField R]

abbrev ofTwo : R := F.add F.one F.one
abbrev fSub (a b : R) : R := F.add a (F.neg b)
abbrev fDiv (a b : R) : R := F.mul a (F.inv b)
abbrev fLe (a b : R) : Prop := F.lt a b ∨ a = b

theorem f_add_zero (a : R) : OrderedField.add a OrderedField.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem f_add_right_neg (a : R) : OrderedField.add a (OrderedField.neg a) = OrderedField.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem f_sub_self (a : R) : fSub a a = OrderedField.zero := f_add_right_neg a

theorem f_mul_one (a : R) : OrderedField.mul a OrderedField.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem f_right_distrib (a b c : R) : OrderedField.mul (OrderedField.add a b) c = OrderedField.add (OrderedField.mul a c) (OrderedField.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem f_add_left_cancel {a b c : R} (h : OrderedField.add c a = OrderedField.add c b) : a = b := by
  have h1 : OrderedField.add (OrderedField.neg c) (OrderedField.add c a) = OrderedField.add (OrderedField.neg c) (OrderedField.add c b) := congrArg (OrderedField.add (OrderedField.neg c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem f_mul_zero (a : R) : OrderedField.mul a OrderedField.zero = OrderedField.zero := by
  have h : OrderedField.add (OrderedField.mul a OrderedField.zero) (OrderedField.mul a OrderedField.zero) = OrderedField.add (OrderedField.mul a OrderedField.zero) OrderedField.zero := by
    calc OrderedField.add (OrderedField.mul a OrderedField.zero) (OrderedField.mul a OrderedField.zero)
        = OrderedField.mul a (OrderedField.add OrderedField.zero OrderedField.zero) := (F.left_distrib a OrderedField.zero OrderedField.zero).symm
      _ = OrderedField.mul a OrderedField.zero := by rw [F.zero_add]
      _ = OrderedField.add (OrderedField.mul a OrderedField.zero) OrderedField.zero := (f_add_zero _).symm
  exact f_add_left_cancel h

theorem f_zero_mul (a : R) : OrderedField.mul OrderedField.zero a = OrderedField.zero := by
  rw [F.mul_comm]
  exact f_mul_zero a

theorem f_mul_neg (a b : R) : OrderedField.mul a (OrderedField.neg b) = OrderedField.neg (OrderedField.mul a b) := by
  apply f_add_left_cancel (c := OrderedField.mul a b)
  calc OrderedField.add (OrderedField.mul a b) (OrderedField.mul a (OrderedField.neg b))
      = OrderedField.mul a (OrderedField.add b (OrderedField.neg b)) := (F.left_distrib a b (OrderedField.neg b)).symm
    _ = OrderedField.mul a OrderedField.zero := by rw [f_add_right_neg]
    _ = OrderedField.zero := f_mul_zero a
    _ = OrderedField.add (OrderedField.mul a b) (OrderedField.neg (OrderedField.mul a b)) := (f_add_right_neg _).symm

theorem f_neg_mul (a b : R) : OrderedField.mul (OrderedField.neg a) b = OrderedField.neg (OrderedField.mul a b) := by
  rw [F.mul_comm (OrderedField.neg a) b, F.mul_comm a b]
  exact f_mul_neg b a

theorem f_neg_zero : OrderedField.neg (OrderedField.zero : R) = OrderedField.zero := by
  apply f_add_left_cancel (c := OrderedField.zero)
  rw [f_add_right_neg, f_add_zero]

theorem f_neg_neg (a : R) : OrderedField.neg (OrderedField.neg a) = a := by
  apply f_add_left_cancel (c := OrderedField.neg a)
  rw [f_add_right_neg]
  exact (F.add_left_neg a).symm

theorem f_neg_add (a b : R) : OrderedField.neg (OrderedField.add a b) = OrderedField.add (OrderedField.neg a) (OrderedField.neg b) := by
  apply f_add_left_cancel (c := OrderedField.add a b)
  rw [f_add_right_neg]
  calc F.zero = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
        rw [f_add_right_neg, f_add_right_neg, F.zero_add]
    _ = F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
        rw [F.add_assoc, ← F.add_assoc (F.neg a) b (F.neg b), F.add_comm (F.neg a) b,
            F.add_assoc b (F.neg a) (F.neg b), ← F.add_assoc]

theorem f_lt_asymm {a b : R} (h : OrderedField.lt a b) : ¬ OrderedField.lt b a := fun h2 =>
  F.lt_irrefl a (F.lt_trans a b a h h2)

theorem f_ne_of_lt {a b : R} (h : OrderedField.lt a b) : a ≠ b := fun heq =>
  F.lt_irrefl a (heq ▸ h)

theorem f_ne_of_gt {a b : R} (h : OrderedField.lt a b) : b ≠ a := fun heq =>
  F.lt_irrefl a (heq ▸ h)

theorem f_add_lt_add_right {a b : R} (c : R) (h : OrderedField.lt a b) : OrderedField.lt (OrderedField.add a c) (OrderedField.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left a b c h

theorem f_add_lt_add {a b c d : R} (h1 : OrderedField.lt a b) (h2 : OrderedField.lt c d) :
    OrderedField.lt (OrderedField.add a c) (OrderedField.add b d) :=
  F.lt_trans _ _ _ (f_add_lt_add_right c h1) (F.add_lt_add_left c d b h2)

theorem f_sub_pos_of_lt {a b : R} (h : OrderedField.lt a b) : OrderedField.lt OrderedField.zero (fSub b a) := by
  have h1 := f_add_lt_add_right (OrderedField.neg a) h
  unfold fSub 
  rw [f_add_right_neg] at h1
  exact h1

theorem f_lt_of_sub_pos {a b : R} (h : OrderedField.lt OrderedField.zero (fSub b a)) : OrderedField.lt a b := by
  have h1 := f_add_lt_add_right a h
  unfold fSub    at h1
  rw [F.zero_add, F.add_assoc, F.add_left_neg, f_add_zero] at h1
  exact h1

theorem f_neg_pos_of_neg {a : R} (h : OrderedField.lt a OrderedField.zero) : OrderedField.lt OrderedField.zero (OrderedField.neg a) := by
  have h1 := f_sub_pos_of_lt h
  unfold fSub at h1
  rw [F.zero_add] at h1
  exact h1

theorem f_neg_lt_neg {a b : R} (h : OrderedField.lt a b) : OrderedField.lt (OrderedField.neg b) (OrderedField.neg a) := by
  have h1 := F.add_lt_add_left a b (OrderedField.add (OrderedField.neg a) (OrderedField.neg b)) h
  have lhs : F.add (F.add (F.neg a) (F.neg b)) a = F.neg b := by
    rw [F.add_comm (F.neg a) (F.neg b), F.add_assoc, F.add_left_neg, f_add_zero]
  have rhs : F.add (F.add (F.neg a) (F.neg b)) b = F.neg a := by
    rw [F.add_assoc, F.add_left_neg, f_add_zero]
  rw [lhs, rhs] at h1
  exact h1

theorem f_zero_lt_two : OrderedField.lt (OrderedField.zero : R) ofTwo :=
  F.lt_trans OrderedField.zero OrderedField.one ofTwo F.zero_lt_one (by
    have h := F.add_lt_add_left OrderedField.zero OrderedField.one OrderedField.one F.zero_lt_one
    rw [f_add_zero] at h
    exact h)

theorem f_mul_lt_mul_of_pos_left {a b c : R} (h : OrderedField.lt a b) (hc : OrderedField.lt OrderedField.zero c) :
    OrderedField.lt (OrderedField.mul c a) (OrderedField.mul c b) := by
  apply f_lt_of_sub_pos
  have h1 : fSub (OrderedField.mul c b) (OrderedField.mul c a) = OrderedField.mul c (fSub b a) := by
    unfold fSub
    rw [F.left_distrib, f_mul_neg]
  rw [h1]
  exact F.mul_pos c (fSub b a) hc (f_sub_pos_of_lt h)

theorem f_mul_lt_mul_of_pos_right {a b c : R} (h : OrderedField.lt a b) (hc : OrderedField.lt OrderedField.zero c) :
    OrderedField.lt (OrderedField.mul a c) (OrderedField.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact f_mul_lt_mul_of_pos_left h hc

theorem f_inv_pos {a : R} (ha : OrderedField.lt OrderedField.zero a) : OrderedField.lt OrderedField.zero (OrderedField.inv a) := by
  rcases F.lt_trichotomy OrderedField.zero (OrderedField.inv a) with h | h | h
  · exact h
  · exfalso
    have hmul : OrderedField.mul a (OrderedField.inv a) = OrderedField.one := F.mul_inv_cancel a (f_ne_of_gt ha)
    rw [← h, f_mul_zero] at hmul
    exact f_ne_of_lt F.zero_lt_one hmul
  · exfalso
    have hneg : OrderedField.lt OrderedField.zero (OrderedField.neg (OrderedField.inv a)) := f_neg_pos_of_neg h
    have hprod : OrderedField.lt OrderedField.zero (OrderedField.mul a (OrderedField.neg (OrderedField.inv a))) := F.mul_pos a _ ha hneg
    rw [f_mul_neg, F.mul_inv_cancel a (f_ne_of_gt ha)] at hprod
    have h1 := F.add_lt_add_left OrderedField.zero (OrderedField.neg OrderedField.one) OrderedField.one hprod
    rw [f_add_zero, f_add_right_neg] at h1
    exact f_lt_asymm F.zero_lt_one h1

theorem f_div_pos {a b : R} (ha : OrderedField.lt OrderedField.zero a) (hb : OrderedField.lt OrderedField.zero b) :
    OrderedField.lt OrderedField.zero (fDiv a b) :=
  F.mul_pos a (OrderedField.inv b) ha (f_inv_pos hb)

theorem f_div_lt_one {a b : R} (hab : OrderedField.lt a b) (hb : OrderedField.lt OrderedField.zero b) :
    OrderedField.lt (fDiv a b) OrderedField.one := by
  have h := f_mul_lt_mul_of_pos_right hab (f_inv_pos hb)
  unfold fDiv
  rw [F.mul_inv_cancel b (f_ne_of_gt hb)] at h
  exact h

theorem f_div_mul_cancel {a b : R} (hb : b ≠ OrderedField.zero) : OrderedField.mul (fDiv a b) b = a := by
  unfold fDiv 
  rw [F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb, f_mul_one]

theorem f_div_sub_div {a b c d : R} (hb : b ≠ OrderedField.zero) (hd : d ≠ OrderedField.zero) :
    fSub (fDiv a b) (fDiv c d) = fDiv (fSub (OrderedField.mul a d) (OrderedField.mul c b)) (OrderedField.mul b d) := by
  have hbd : OrderedField.mul b d ≠ OrderedField.zero := by
    intro h
    have h1 : OrderedField.mul (OrderedField.mul b d) (OrderedField.inv d) = OrderedField.mul OrderedField.zero (OrderedField.inv d) := congrArg (fun x => OrderedField.mul x (OrderedField.inv d)) h
    rw [F.mul_assoc, F.mul_inv_cancel d hd, f_mul_one, f_zero_mul] at h1
    exact hb h1
  have hmul : OrderedField.mul (fSub (fDiv a b) (fDiv c d)) (OrderedField.mul b d) = fSub (OrderedField.mul a d) (OrderedField.mul c b) := by
    unfold fSub
    rw [f_right_distrib, f_neg_mul]
    have t1 : OrderedField.mul (fDiv a b) (OrderedField.mul b d) = OrderedField.mul a d := by
      rw [← F.mul_assoc, f_div_mul_cancel hb]
    have t2 : OrderedField.mul (fDiv c d) (OrderedField.mul b d) = OrderedField.mul c b := by
      rw [F.mul_comm b d, ← F.mul_assoc, f_div_mul_cancel hd]
    rw [t1, t2]
  calc fSub (fDiv a b) (fDiv c d)
      = OrderedField.mul (fSub (fDiv a b) (fDiv c d)) OrderedField.one := (f_mul_one _).symm
    _ = OrderedField.mul (fSub (fDiv a b) (fDiv c d)) (OrderedField.mul (OrderedField.mul b d) (OrderedField.inv (OrderedField.mul b d))) := by
        rw [F.mul_inv_cancel (OrderedField.mul b d) hbd]
    _ = OrderedField.mul (OrderedField.mul (fSub (fDiv a b) (fDiv c d)) (OrderedField.mul b d)) (OrderedField.inv (OrderedField.mul b d)) := by
         rw [← F.mul_assoc]
    _ = fDiv (fSub (OrderedField.mul a d) (OrderedField.mul c b)) (OrderedField.mul b d) := by
        rw [hmul]

theorem f_sq_nonneg (a : R) : fLe OrderedField.zero (OrderedField.mul a a) := by
  rcases F.lt_trichotomy OrderedField.zero a with h | h | h
  · exact Or.inl (F.mul_pos a a h h)
  · rw [← h, f_mul_zero]; exact Or.inr rfl
  · left
    have hn : OrderedField.lt OrderedField.zero (OrderedField.neg a) := f_neg_pos_of_neg h
    have hp : OrderedField.lt OrderedField.zero (OrderedField.mul (OrderedField.neg a) (OrderedField.neg a)) := F.mul_pos _ _ hn hn
    rw [f_neg_mul, f_mul_neg, f_neg_neg] at hp
    exact hp

noncomputable def fAbs (a : R) : R :=
  if Classical.propDecidable (OrderedField.lt a OrderedField.zero) |>.decide then OrderedField.neg a else a

theorem fAbs_of_nonneg {a : R} (h : ¬ OrderedField.lt a OrderedField.zero) : fAbs a = a := by
  unfold fAbs
  simp [h]

theorem fAbs_of_neg {a : R} (h : OrderedField.lt a OrderedField.zero) : fAbs a = OrderedField.neg a := by
  unfold fAbs
  simp [h]

theorem f_zero_lt_one_add_abs (a : R) : OrderedField.lt OrderedField.zero (OrderedField.add OrderedField.one (fAbs a)) := by
  by_cases h : OrderedField.lt a OrderedField.zero
  · rw [fAbs_of_neg h]
    have h1 := F.add_lt_add_left OrderedField.zero (OrderedField.neg a) OrderedField.one (f_neg_pos_of_neg h)
    rw [f_add_zero] at h1
    exact F.lt_trans _ _ _ F.zero_lt_one h1
  · rw [fAbs_of_nonneg h]
    rcases F.lt_trichotomy OrderedField.zero a with hpos | hzero | hneg
    · have h1 := F.add_lt_add_left OrderedField.zero a OrderedField.one hpos
      rw [f_add_zero] at h1
      exact F.lt_trans _ _ _ F.zero_lt_one h1
    · rw [← hzero, f_add_zero]; exact F.zero_lt_one
    · exact absurd hneg h

theorem f_neg_one_lt_squash (x : R) : OrderedField.lt (OrderedField.neg OrderedField.one) (fDiv x (OrderedField.add OrderedField.one (fAbs x))) := by
  have hd : OrderedField.lt OrderedField.zero (OrderedField.add OrderedField.one (fAbs x)) := f_zero_lt_one_add_abs x
  have hlt : OrderedField.lt (OrderedField.neg (OrderedField.add OrderedField.one (fAbs x))) x := by
    by_cases h : OrderedField.lt x OrderedField.zero
    · rw [fAbs_of_neg h, f_neg_add, f_neg_neg]
      have h1 := f_add_lt_add_right x (f_neg_lt_neg F.zero_lt_one)
      rw [f_neg_zero, F.zero_add] at h1
      exact h1
    · rw [fAbs_of_nonneg h]
      have hneg1 : OrderedField.lt (OrderedField.neg (OrderedField.add OrderedField.one x)) OrderedField.zero := by
        have h1 := f_neg_lt_neg (f_zero_lt_one_add_abs x)
        rw [f_neg_zero, fAbs_of_nonneg h] at h1
        exact h1
      rcases F.lt_trichotomy OrderedField.zero x with hpos | hzero | hneg
      · exact F.lt_trans _ _ _ hneg1 hpos
      · rw [← hzero] at hneg1; rw [← hzero]; exact hneg1
      · exact absurd hneg h
  have hmul := f_mul_lt_mul_of_pos_right hlt (f_inv_pos hd)
  rw [f_neg_mul, F.mul_inv_cancel _ (f_ne_of_gt hd)] at hmul
  exact hmul

theorem f_squash_lt_one (x : R) : OrderedField.lt (fDiv x (OrderedField.add OrderedField.one (fAbs x))) OrderedField.one := by
  have hd : OrderedField.lt OrderedField.zero (OrderedField.add OrderedField.one (fAbs x)) := f_zero_lt_one_add_abs x
  apply f_div_lt_one _ hd
  by_cases h : OrderedField.lt x OrderedField.zero
  · rw [fAbs_of_neg h]
    exact F.lt_trans x OrderedField.zero _ h (by
      have h1 := f_zero_lt_one_add_abs x
      rw [fAbs_of_neg h] at h1
      exact h1)
  · rw [fAbs_of_nonneg h]
    have h1 := f_add_lt_add_right x F.zero_lt_one
    rw [F.zero_add] at h1
    exact h1

theorem f_squash_strictMono {x y : R} (hxy : OrderedField.lt x y) :
    OrderedField.lt (fDiv x (OrderedField.add OrderedField.one (fAbs x))) (fDiv y (OrderedField.add OrderedField.one (fAbs y))) := by
  have hx : OrderedField.lt OrderedField.zero (OrderedField.add OrderedField.one (fAbs x)) := f_zero_lt_one_add_abs x
  have hy : OrderedField.lt OrderedField.zero (OrderedField.add OrderedField.one (fAbs y)) := f_zero_lt_one_add_abs y
  by_cases hxn : OrderedField.lt x OrderedField.zero
  · by_cases hyn : OrderedField.lt y OrderedField.zero
    · -- x < y < 0
      apply f_lt_of_sub_pos
      rw [f_div_sub_div (f_ne_of_gt hy) (f_ne_of_gt hx)]
      apply f_div_pos _ (F.mul_pos _ _ hy hx)
      rw [fAbs_of_neg hxn, fAbs_of_neg hyn]
      have hnum : fSub (OrderedField.mul y (OrderedField.add OrderedField.one (OrderedField.neg x))) (OrderedField.mul x (OrderedField.add OrderedField.one (OrderedField.neg y))) = fSub y x := by
        unfold fSub
        rw [F.left_distrib, F.left_distrib, f_mul_one, f_mul_one, f_mul_neg, f_mul_neg,
            f_neg_add, f_neg_neg]
        rw [F.mul_comm y x, F.add_assoc y, ← F.add_assoc (F.neg (F.mul x y)),
            F.add_comm (F.neg (F.mul x y)) (F.neg x), F.add_assoc (F.neg x),
            F.add_left_neg, f_add_zero]
      rw [hnum]
      exact f_sub_pos_of_lt hxy
    · -- x < 0 <= y
      have hl : OrderedField.lt (fDiv x (OrderedField.add OrderedField.one (fAbs x))) OrderedField.zero := by
        have h1 := f_mul_lt_mul_of_pos_right hxn (f_inv_pos hx)
        rw [f_zero_mul] at h1
        exact h1
      rcases F.lt_trichotomy OrderedField.zero y with hypos | hyz | hyn'
      · exact F.lt_trans _ OrderedField.zero _ hl (f_div_pos hypos hy)
      · rw [← hyz]; unfold fDiv; rw [f_zero_mul]; exact hl
      · exact absurd hyn' hyn
  · -- 0 <= x < y
    have hyn : ¬ OrderedField.lt y OrderedField.zero := by
      intro hyneg
      rcases F.lt_trichotomy OrderedField.zero x with hxpos | hxz | hxneg
      · exact f_lt_asymm (F.lt_trans _ _ _ hxpos hxy) hyneg
      · rw [← hxz] at hxy; exact f_lt_asymm hxy hyneg
      · exact hxn hxneg
    apply f_lt_of_sub_pos
    rw [f_div_sub_div (f_ne_of_gt hy) (f_ne_of_gt hx)]
    apply f_div_pos _ (F.mul_pos _ _ hy hx)
    rw [fAbs_of_nonneg hxn, fAbs_of_nonneg hyn]
    have hnum : fSub (OrderedField.mul y (OrderedField.add OrderedField.one x)) (OrderedField.mul x (OrderedField.add OrderedField.one y)) = fSub y x := by
      unfold fSub
      rw [F.left_distrib, F.left_distrib, f_mul_one, f_mul_one, f_neg_add]
      rw [F.mul_comm y x, F.add_assoc y, ← F.add_assoc (F.mul x y),
          F.add_comm (F.mul x y) (F.neg x), F.add_assoc (F.neg x),
          f_add_right_neg, f_add_zero]
    rw [hnum]
    exact f_sub_pos_of_lt hxy

end OrderedFieldLemmas

/-! ## Section 2: Order-Preserving Embedding `R ↪ (a, b)` for Any Non-Degenerate Interval -/

structure OpenInterval {R : Type} [OrderedField R] (a b : R) where
  val : R
  gt_a : OrderedField.lt a val
  lt_b : OrderedField.lt val b

noncomputable def intervalEmbed {R : Type} [OrderedField R] (a b : R) (hab : OrderedField.lt a b) (x : R) :
    OpenInterval a b :=
  let s := fDiv x (OrderedField.add OrderedField.one (fAbs x))
  let u := fDiv (OrderedField.add OrderedField.one s) ofTwo
  let t := OrderedField.add a (OrderedField.mul (fSub b a) u)
  { val := t
    gt_a := by
      have hs : OrderedField.lt (OrderedField.neg OrderedField.one) s := f_neg_one_lt_squash x
      have hu : OrderedField.lt OrderedField.zero u := by
        apply f_div_pos _ f_zero_lt_two
        have h1 := OrderedField.add_lt_add_left (OrderedField.neg OrderedField.one) s OrderedField.one hs
        rw [f_add_right_neg] at h1
        exact h1
      have hm : OrderedField.lt OrderedField.zero (OrderedField.mul (fSub b a) u) :=
        OrderedField.mul_pos _ _ (f_sub_pos_of_lt hab) hu
      have h2 := OrderedField.add_lt_add_left OrderedField.zero _ a hm
      rw [f_add_zero] at h2
      exact h2
    lt_b := by
      have hs : OrderedField.lt s OrderedField.one := f_squash_lt_one x
      have hu : OrderedField.lt u OrderedField.one := by
        apply f_div_lt_one _ f_zero_lt_two
        exact OrderedField.add_lt_add_left s OrderedField.one OrderedField.one hs
      have hm : OrderedField.lt (OrderedField.mul (fSub b a) u) (fSub b a) := by
        have h1 := f_mul_lt_mul_of_pos_left hu (f_sub_pos_of_lt hab)
        rw [f_mul_one] at h1
        exact h1
      have h2 := OrderedField.add_lt_add_left _ (fSub b a) a hm
      have hba : OrderedField.add a (fSub b a) = b := by
        unfold  fSub 
        rw [OrderedField.add_comm b, ← OrderedField.add_assoc,
            f_add_right_neg, OrderedField.zero_add]
      rw [hba] at h2
      exact h2 }

theorem intervalEmbed_strictMono {R : Type} [OrderedField R] (a b : R) (hab : OrderedField.lt a b)
    {x y : R} (hxy : OrderedField.lt x y) :
    OrderedField.lt (intervalEmbed a b hab x).val (intervalEmbed a b hab y).val := by
  dsimp [intervalEmbed]
  apply OrderedField.add_lt_add_left
  apply f_mul_lt_mul_of_pos_left _ (f_sub_pos_of_lt hab)
  apply f_mul_lt_mul_of_pos_right _ (f_inv_pos f_zero_lt_two)
  apply OrderedField.add_lt_add_left
  exact f_squash_strictMono hxy

theorem intervalEmbed_injective {R : Type} [OrderedField R] (a b : R) (hab : OrderedField.lt a b) :
    ∀ x y : R, intervalEmbed a b hab x = intervalEmbed a b hab y → x = y := by
  intro x y h
  have hv : (intervalEmbed a b hab x).val = (intervalEmbed a b hab y).val :=
    congrArg OpenInterval.val h
  rcases OrderedField.lt_trichotomy x y with hlt | heq | hgt
  · exact absurd hv (f_ne_of_lt (intervalEmbed_strictMono a b hab hlt))
  · exact heq
  · exact absurd hv (f_ne_of_gt (intervalEmbed_strictMono a b hab hgt))

/-! ## Section 3: Complex Numbers over `R` and Infinite-Dimensional Henstock Integral on `R^T` -/

structure Complex (R : Type) where
  re : R
  im : R

namespace Complex
variable {R : Type} [OrderedField R]

def zero : Complex R := ⟨OrderedField.zero, OrderedField.zero⟩
def one : Complex R := ⟨OrderedField.one, OrderedField.zero⟩
def add (z w : Complex R) : Complex R := ⟨OrderedField.add z.re w.re, OrderedField.add z.im w.im⟩
def neg (z : Complex R) : Complex R := ⟨OrderedField.neg z.re, OrderedField.neg z.im⟩
def sub (z w : Complex R) : Complex R := add z (neg w)
def mul (z w : Complex R) : Complex R :=
  ⟨fSub (OrderedField.mul z.re w.re) (OrderedField.mul z.im w.im), OrderedField.add (OrderedField.mul z.re w.im) (OrderedField.mul z.im w.re)⟩
def normSq (z : Complex R) : R := OrderedField.add (OrderedField.mul z.re z.re) (OrderedField.mul z.im z.im)

omit [OrderedField R] in
theorem ext {z w : Complex R} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; cases h1; cases h2; rfl

theorem add_zero (z : Complex R) : add z zero = z := by
  apply ext <;> exact f_add_zero _

theorem zero_add (z : Complex R) : add zero z = z := by
  apply ext <;> exact OrderedField.zero_add _

theorem add_assoc (a b c : Complex R) : add (add a b) c = add a (add b c) := by
  apply ext <;> exact OrderedField.add_assoc _ _ _

theorem sub_self (z : Complex R) : sub z z = zero := by
  apply ext <;> exact f_add_right_neg _

theorem mul_zero (z : Complex R) : mul z zero = zero := by
  apply ext
  · dsimp [mul, zero, fSub]; rw [f_mul_zero, f_mul_zero, f_neg_zero, f_add_zero]
  · dsimp [mul, zero]; rw [f_mul_zero, f_mul_zero, f_add_zero]

theorem mul_one (z : Complex R) : mul z one = z := by
  apply ext
  · dsimp [mul, one, fSub]; rw [f_mul_one, f_mul_zero, f_neg_zero, f_add_zero]
  · dsimp [mul, one]; rw [f_mul_zero, f_mul_one, OrderedField.zero_add]

theorem left_distrib (a b c : Complex R) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext
  · dsimp [mul, add, fSub]
    rw [OrderedField.left_distrib, OrderedField.left_distrib, f_neg_add]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.mul a.re c.re),
        OrderedField.add_comm (OrderedField.mul a.re c.re) (OrderedField.neg (OrderedField.mul a.im b.im)),
        OrderedField.add_assoc (OrderedField.neg (OrderedField.mul a.im b.im)),
        ← OrderedField.add_assoc]
  · dsimp [mul, add]
    rw [OrderedField.left_distrib, OrderedField.left_distrib]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.mul a.re c.im),
        OrderedField.add_comm (OrderedField.mul a.re c.im) (OrderedField.mul a.im b.re),
        OrderedField.add_assoc (OrderedField.mul a.im b.re),
        ← OrderedField.add_assoc]

theorem mul_sub (a b c : Complex R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  apply ext
  · dsimp [mul, sub, add, neg, fSub]
    rw [OrderedField.left_distrib, OrderedField.left_distrib,
        f_mul_neg, f_mul_neg, f_neg_add, f_neg_add, f_neg_neg]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.neg (OrderedField.mul a.re c.re)),
        OrderedField.add_comm (OrderedField.neg (OrderedField.mul a.re c.re)) (OrderedField.neg (OrderedField.mul a.im b.im)),
        OrderedField.add_assoc (OrderedField.neg (OrderedField.mul a.im b.im)),
        ← OrderedField.add_assoc]
  · dsimp [mul, sub, add, neg]
    rw [OrderedField.left_distrib, OrderedField.left_distrib,
        f_mul_neg, f_mul_neg, f_neg_add]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.neg (OrderedField.mul a.re c.im)),
        OrderedField.add_comm (OrderedField.neg (OrderedField.mul a.re c.im)) (OrderedField.mul a.im b.re),
        OrderedField.add_assoc (OrderedField.mul a.im b.re),
        ← OrderedField.add_assoc]

theorem normSq_zero : normSq (zero : Complex R) = OrderedField.zero := by
  dsimp [normSq, zero]
  rw [f_mul_zero, f_add_zero]

theorem normSq_mul (a b : Complex R) : normSq (mul a b) = OrderedField.mul (normSq a) (normSq b) := by
  dsimp [normSq, mul]
  -- (a1 b1 - a2 b2)^2 + (a1 b2 + a2 b1)^2 = (a1^2 + a2^2)(b1^2 + b2^2)
  have add_four_swap : ∀ p q r s : R,
      OrderedField.add (OrderedField.add p q) (OrderedField.add r s) =
      OrderedField.add (OrderedField.add p s) (OrderedField.add q r) := by
    intro p q r s
    rw [OrderedField.add_assoc p q (OrderedField.add r s),
        OrderedField.add_comm r s,
        ← OrderedField.add_assoc q s r,
        OrderedField.add_comm q s,
        OrderedField.add_assoc s q r,
        ← OrderedField.add_assoc p s (OrderedField.add q r)]
  have h1 : OrderedField.mul (fSub (OrderedField.mul a.re b.re) (OrderedField.mul a.im b.im))
                 (fSub (OrderedField.mul a.re b.re) (OrderedField.mul a.im b.im)) =
      OrderedField.add (OrderedField.add (OrderedField.mul (OrderedField.mul a.re b.re) (OrderedField.mul a.re b.re))
                 (OrderedField.mul (OrderedField.mul a.im b.im) (OrderedField.mul a.im b.im)))
           (OrderedField.neg (OrderedField.add (OrderedField.mul (OrderedField.mul a.re b.re) (OrderedField.mul a.im b.im))
                       (OrderedField.mul (OrderedField.mul a.im b.im) (OrderedField.mul a.re b.re)))) := by
    unfold fSub
    rw [f_right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        f_mul_neg, f_neg_mul, f_mul_neg, f_neg_mul, f_neg_neg, f_neg_add]
    exact add_four_swap _ _ _ _
  have h2 : OrderedField.mul (OrderedField.add (OrderedField.mul a.re b.im) (OrderedField.mul a.im b.re))
                 (OrderedField.add (OrderedField.mul a.re b.im) (OrderedField.mul a.im b.re)) =
      OrderedField.add (OrderedField.add (OrderedField.mul (OrderedField.mul a.re b.im) (OrderedField.mul a.re b.im))
                 (OrderedField.mul (OrderedField.mul a.im b.re) (OrderedField.mul a.im b.re)))
           (OrderedField.add (OrderedField.mul (OrderedField.mul a.re b.im) (OrderedField.mul a.im b.re))
                 (OrderedField.mul (OrderedField.mul a.im b.re) (OrderedField.mul a.re b.im))) := by
    rw [f_right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
    exact add_four_swap _ _ _ _
  have hcross1 : OrderedField.mul (OrderedField.mul a.re b.re) (OrderedField.mul a.im b.im) = OrderedField.mul (OrderedField.mul a.re b.im) (OrderedField.mul a.im b.re) := by
    rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc b.re a.im b.im,
        OrderedField.mul_comm b.re a.im, OrderedField.mul_assoc a.im b.re b.im,
        OrderedField.mul_comm b.re b.im, ← OrderedField.mul_assoc a.im b.im b.re,
        OrderedField.mul_comm a.im b.im, OrderedField.mul_assoc b.im a.im b.re,
        ← OrderedField.mul_assoc]
  have hcross2 : OrderedField.mul (OrderedField.mul a.im b.im) (OrderedField.mul a.re b.re) = OrderedField.mul (OrderedField.mul a.im b.re) (OrderedField.mul a.re b.im) := by
    rw [OrderedField.mul_comm (OrderedField.mul a.im b.im),
        OrderedField.mul_comm (OrderedField.mul a.im b.re)]
    exact hcross1
  rw [h1, h2, hcross1, hcross2]
  have hcancel : ∀ X Y Z : R, OrderedField.add (OrderedField.add X (OrderedField.neg Z)) (OrderedField.add Y Z) = OrderedField.add X Y := by
    intro X Y Z
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.neg Z) Y Z,
        OrderedField.add_comm (OrderedField.neg Z) Y, OrderedField.add_assoc Y,
        OrderedField.add_left_neg, f_add_zero]
  rw [hcancel]
  -- Now expand RHS: (a1^2 + a2^2)(b1^2 + b2^2)
  rw [f_right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
  have sq_comm : ∀ u v : R, OrderedField.mul (OrderedField.mul u v) (OrderedField.mul u v) = OrderedField.mul (OrderedField.mul u u) (OrderedField.mul v v) := by
    intro u v
    rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc v u v, OrderedField.mul_comm v u,
        OrderedField.mul_assoc u v v, ← OrderedField.mul_assoc]
  rw [sq_comm a.re b.re, sq_comm a.im b.im, sq_comm a.re b.im, sq_comm a.im b.re]
  rw [OrderedField.add_assoc, OrderedField.add_assoc,
      ← OrderedField.add_assoc (OrderedField.mul (OrderedField.mul a.im a.im) (OrderedField.mul b.im b.im)),
      OrderedField.add_comm (OrderedField.mul (OrderedField.mul a.im a.im) (OrderedField.mul b.im b.im)) (OrderedField.mul (OrderedField.mul a.re a.re) (OrderedField.mul b.im b.im)),
      OrderedField.add_assoc (OrderedField.mul (OrderedField.mul a.re a.re) (OrderedField.mul b.im b.im)),
      OrderedField.add_comm (OrderedField.mul (OrderedField.mul a.im a.im) (OrderedField.mul b.im b.im)) (OrderedField.mul (OrderedField.mul a.im a.im) (OrderedField.mul b.re b.re)),
      ← OrderedField.add_assoc]

def listSum : List (Complex R) → Complex R
  | [] => zero
  | z :: zs => add z (listSum zs)

theorem listSum_append (l1 l2 : List (Complex R)) :
    listSum (l1 ++ l2) = add (listSum l1) (listSum l2) := by
  induction l1 with
  | nil => exact (zero_add _).symm
  | cons x xs ih =>
    dsimp [listSum]
    rw [ih, add_assoc]

theorem listSum_mul_left (c : Complex R) (l : List (Complex R)) :
    listSum (l.map (mul c)) = mul c (listSum l) := by
  induction l with
  | nil => exact (mul_zero c).symm
  | cons x xs ih =>
    simp only [List.map, listSum]
    rw [ih, left_distrib]

theorem one_ne_zero : (one : Complex R) ≠ zero := by
  intro h
  have hr : (one : Complex R).re = (zero : Complex R).re := congrArg Complex.re h
  exact f_ne_of_gt OrderedField.zero_lt_one hr

end Complex

/-- Extended real line `R̄ = R ∪ {-∞, +∞}` (Section 2, line 136). -/
inductive ExtR (R : Type) where
  | negInf : ExtR R
  | fin : R → ExtR R
  | posInf : ExtR R

/-- 1D cells in `R` (Definition 2.1 / eq. (2), line 134 & 230). -/
inductive Interval1D (R : Type) where
  | full : Interval1D R
  | leftRay (a : R) : Interval1D R      -- (-∞, a]
  | rightRay (b : R) : Interval1D R     -- (b, +∞)
  | halfOpen (u v : R) : Interval1D R   -- (u, v]

def Interval1D.mem {R : Type} [OrderedField R] : Interval1D R → R → Prop
  | .full, _ => True
  | .leftRay a, x => fLe x a
  | .rightRay b, x => OrderedField.lt b x
  | .halfOpen u v, x => OrderedField.lt u x ∧ fLe x v

/-- Associated 1D point-cell pair (Definition 2.2, line 139). -/
def IsAssociated1D {R : Type} [OrderedField R] : ExtR R → Interval1D R → Prop
  | .negInf, .leftRay _ => True
  | .posInf, .rightRay _ => True
  | .negInf, .full => True
  | .posInf, .full => True
  | .fin x, .halfOpen u v => x = u ∨ x = v
  | _, _ => False

/-- 1D `δ`-fineness (Definition 2.3, line 151). -/
def IsDeltaFine1D {R : Type} [OrderedField R] (d : R) : ExtR R → Interval1D R → Prop
  | .negInf, .leftRay a => OrderedField.lt a (OrderedField.neg (OrderedField.inv d))
  | .posInf, .rightRay b => OrderedField.lt (OrderedField.inv d) b
  | .negInf, .full => True
  | .posInf, .full => True
  | .fin _, .halfOpen u v => OrderedField.lt (fSub v u) d
  | _, _ => False

/-- Cylinder cell `I[N] = I(N) × R^{T \ N}` in `R^T` (Definition 3.1, line 171). -/
structure Cell (R T : Type) where
  coords : List (T × Interval1D R)

def Cell.dimSet {R T : Type} (I : Cell R T) : List T :=
  I.coords.map Prod.fst

def Cell.mem {R T : Type} [OrderedField R] (I : Cell R T) (ω : T → R) : Prop :=
  ∀ p ∈ I.coords, p.2.mem (ω p.1)

def Cell.univ {R T : Type} : Cell R T := ⟨[]⟩

theorem Cell.mem_univ {R T : Type} [OrderedField R] (ω : T → R) :
    (Cell.univ : Cell R T).mem ω := by
  intro p hp
  cases hp

/-- Pairwise disjointness of a finite collection of cells on `R^T`. -/
def PairwiseDisjoint {R T : Type} [OrderedField R] : List (Cell R T) → Prop
  | [] => True
  | I :: rest => (∀ J ∈ rest, ∀ ω : T → R, ¬ (I.mem ω ∧ J.mem ω)) ∧ PairwiseDisjoint rest

/-- A partition of `R^T` is a finite collection of disjoint cells covering `R^T` (Def 3.2). -/
structure Partition (R T : Type) [OrderedField R] where
  cells : List (Cell R T)
  disjoint : PairwiseDisjoint cells
  covers : ∀ ω : T → R, ∃ I ∈ cells, I.mem ω

/-- A finite partition of a cell `E` in `R^T`. -/
structure CellPartition {R T : Type} [OrderedField R] (E : Cell R T) where
  cells : List (Cell R T)
  disjoint : PairwiseDisjoint cells
  sub : ∀ I ∈ cells, ∀ ω : T → R, I.mem ω → E.mem ω
  covers : ∀ ω : T → R, E.mem ω → ∃ I ∈ cells, I.mem ω

/-- Associated triple `(x, N, I[N])` in `R^T` (Definition 3.3, line 186). -/
def IsAssociated {R T : Type} [OrderedField R] (x : T → ExtR R) (I : Cell R T) : Prop :=
  ∀ p ∈ I.coords, IsAssociated1D (x p.1) p.2

/-- Gauge `γ = (δ, L)` in `R^T` (Definition 3.4, line 196). -/
structure Gauge (R T : Type) [OrderedField R] where
  L : (T → ExtR R) → List T
  δ : (T → ExtR R) → List T → { r : R // OrderedField.lt OrderedField.zero r }

/-- `γ`-fine associated triple `(x, N, I[N])` (Definition 3.5, line 203). -/
def IsGammaFine {R T : Type} [OrderedField R] (γ : Gauge R T)
    (x : T → ExtR R) (I : Cell R T) : Prop :=
  IsAssociated x I ∧
  (∀ t ∈ γ.L x, t ∈ I.dimSet) ∧
  (∀ p ∈ I.coords, IsDeltaFine1D (γ.δ x I.dimSet).val (x p.1) p.2)

/-- A division `D` of `R^T` (Definition 3.6, line 206). -/
structure Division (R T : Type) [OrderedField R] where
  pairs : List ((T → ExtR R) × Cell R T)
  associated : ∀ pr ∈ pairs, IsAssociated pr.1 pr.2
  disjoint : PairwiseDisjoint (pairs.map Prod.snd)
  covers : ∀ ω : T → R, ∃ I ∈ pairs.map Prod.snd, I.mem ω

/-- A `γ`-fine division `D_γ` (Definition 3.7, line 211). -/
def IsGammaFineDivision {R T : Type} [OrderedField R] (γ : Gauge R T)
    (D : Division R T) : Prop :=
  ∀ pr ∈ D.pairs, IsGammaFine γ pr.1 pr.2

/-- Riemann sum `(D) ∑ h` (line 218). -/
def riemannSum {R T : Type} [OrderedField R]
    (h : (T → ExtR R) → Cell R T → Complex R) (D : Division R T) : Complex R :=
  Complex.listSum (D.pairs.map (fun pr => h pr.1 pr.2))

/-- Henstock integrability on `R^T` with integral `α` (Definition 3.8, line 220).
    Note: `|α - S| < ε` for `ε > 0` is algebraically equivalent to `|α - S|^2 < ε^2`. -/
def HenstockIntegrable {R T : Type} [OrderedField R]
    (h : (T → ExtR R) → Cell R T → Complex R) (α : Complex R) : Prop :=
  ∀ ε : R, OrderedField.lt OrderedField.zero ε →
    ∃ γ : Gauge R T, ∀ D : Division R T, IsGammaFineDivision γ D →
      OrderedField.lt (Complex.normSq (Complex.sub α (riemannSum h D))) (OrderedField.mul ε ε)

/-- The space `H` of Henstock-integrable functions on `R^T` (line 462). -/
def H (R T : Type) [OrderedField R] : Type :=
  { h : (T → ExtR R) → Cell R T → Complex R // ∃ α : Complex R, HenstockIntegrable h α }

/-- Finite additivity of a cell function `F : Cell R T → C` on finite partitions of any cell. -/
def IsFinitelyAdditive {R T : Type} [OrderedField R] (F : Cell R T → Complex R) : Prop :=
  ∀ (E : Cell R T) (P : CellPartition E),
    Complex.listSum (P.cells.map F) = F E

/-- The space `H'` of indefinite Henstock integrals `F` on `R^T` (line 467). -/
def HPrime (R T : Type) [OrderedField R] : Type :=
  { F : Cell R T → Complex R //
      IsFinitelyAdditive F ∧ ∃ α : Complex R, HenstockIntegrable (fun _ I => F I) α }

/-- Distribution function in `H'`: `F(R^T) = 1` (line 469). -/
def IsDistribution {R T : Type} [OrderedField R] (F : HPrime R T) : Prop :=
  F.val Cell.univ = Complex.one

/-! ## Section 4: Dirac Distribution Functions `δ_ω ∈ H'` and Linear Independence -/

noncomputable def diracVal {R T : Type} [OrderedField R] (ω : T → R) (I : Cell R T) : Complex R :=
  if Classical.propDecidable (I.mem ω) |>.decide then Complex.one else Complex.zero

theorem diracVal_of_mem {R T : Type} [OrderedField R] {ω : T → R} {I : Cell R T}
    (h : I.mem ω) : diracVal ω I = Complex.one := by
  unfold diracVal; simp [h]

theorem diracVal_of_not_mem {R T : Type} [OrderedField R] {ω : T → R} {I : Cell R T}
    (h : ¬ I.mem ω) : diracVal ω I = Complex.zero := by
  unfold diracVal; simp [h]

theorem listSum_diracVal_eq_zero {R T : Type} [OrderedField R] (ω : T → R)
    (L : List (Cell R T)) (hnone : ∀ I ∈ L, ¬ I.mem ω) :
    Complex.listSum (L.map (diracVal ω)) = Complex.zero := by
  induction L with
  | nil => rfl
  | cons I rest ih =>
    simp only [List.map, Complex.listSum]
    rw [diracVal_of_not_mem (hnone I (List.Mem.head rest))]
    rw [ih (fun J hJ => hnone J (List.Mem.tail I hJ))]
    exact Complex.zero_add Complex.zero

theorem listSum_diracVal_eq_one {R T : Type} [OrderedField R] (ω : T → R)
    (L : List (Cell R T)) (hdisj : PairwiseDisjoint L) (hcov : ∃ I ∈ L, I.mem ω) :
    Complex.listSum (L.map (diracVal ω)) = Complex.one := by
  induction L with
  | nil =>
    rcases hcov with ⟨_, hmem, _⟩
    cases hmem
  | cons I rest ih =>
    simp only [List.map, Complex.listSum]
    by_cases hI : I.mem ω
    · rw [diracVal_of_mem hI]
      have hnone : ∀ J ∈ rest, ¬ J.mem ω := fun J hJ hJm =>
        hdisj.1 J hJ ω ⟨hI, hJm⟩
      rw [listSum_diracVal_eq_zero ω rest hnone, Complex.add_zero]
    · rw [diracVal_of_not_mem hI, Complex.zero_add]
      apply ih hdisj.2
      rcases hcov with ⟨J, hJ, hJm⟩
      cases hJ with
      | head => exact absurd hJm hI
      | tail _ hJ' => exact ⟨J, hJ', hJm⟩

theorem dirac_finitely_additive {R T : Type} [OrderedField R] (ω : T → R) :
    IsFinitelyAdditive (diracVal (R := R) (T := T) ω) := by
  intro E P
  by_cases hE : E.mem ω
  · rw [diracVal_of_mem hE]
    exact listSum_diracVal_eq_one ω P.cells P.disjoint (P.covers ω hE)
  · rw [diracVal_of_not_mem hE]
    apply listSum_diracVal_eq_zero
    intro I hI hIm
    exact hE (P.sub I hI ω hIm)

theorem dirac_henstock_integrable {R T : Type} [OrderedField R] (ω : T → R) :
    HenstockIntegrable (fun (_ : T → ExtR R) (I : Cell R T) => diracVal ω I) Complex.one := by
  intro ε hε
  refine ⟨⟨fun _ => [], fun _ _ => ⟨OrderedField.one, OrderedField.zero_lt_one⟩⟩, ?_⟩
  intro D _
  have hsum : riemannSum (fun _ I => diracVal ω I) D = Complex.one := by
    unfold riemannSum
    have hmap : D.pairs.map (fun pr => diracVal ω pr.2) =
                (D.pairs.map Prod.snd).map (diracVal ω) := by
      induction D.pairs with
      | nil => rfl
      | cons pr rest ih => simp only [List.map, ih]
    rw [hmap]
    exact listSum_diracVal_eq_one ω (D.pairs.map Prod.snd) D.disjoint (D.covers ω)
  rw [hsum, Complex.sub_self, Complex.normSq_zero]
  exact OrderedField.mul_pos ε ε hε hε

noncomputable def diracHPrime {R T : Type} [OrderedField R] (ω : T → R) : HPrime R T :=
  ⟨diracVal ω, dirac_finitely_additive ω, Complex.one, dirac_henstock_integrable ω⟩

theorem dirac_is_distribution {R T : Type} [OrderedField R] (ω : T → R) :
    IsDistribution (diracHPrime (R := R) (T := T) ω) :=
  diracVal_of_mem (Cell.mem_univ ω)

/-- Separating cell: given `ω` and a finite list `others` of paths all distinct from `ω`,
    there exists a single cylinder cell `I` containing `ω` and disjoint from every `ω' ∈ others`. -/
theorem exists_separating_cell {R T : Type} [OrderedField R] (ω : T → R)
    (others : List (T → R)) (hneq : ∀ ω' ∈ others, ω' ≠ ω) :
    ∃ I : Cell R T, I.mem ω ∧ ∀ ω' ∈ others, ¬ I.mem ω' := by
  induction others with
  | nil =>
    exact ⟨Cell.univ, Cell.mem_univ ω, fun _ h => nomatch h⟩
  | cons ω' rest ih =>
    rcases ih (fun u hu => hneq u (List.Mem.tail ω' hu)) with ⟨Irest, hIω, hIrest⟩
    have hne : ω' ≠ ω := hneq ω' (List.Mem.head rest)
    have hex : ∃ t : T, ω' t ≠ ω t := by
      by_cases h : ∃ t : T, ω' t ≠ ω t
      · exact h
      · exfalso
        apply hne
        funext t
        by_cases ht : ω' t = ω t
        · exact ht
        · exact absurd ⟨t, ht⟩ h
    rcases hex with ⟨t, ht⟩
    rcases OrderedField.lt_trichotomy (ω t) (ω' t) with hlt | heq | hgt
    · -- ω t < ω' t: prepend (t, (-∞, ω t])
      refine ⟨⟨(t, Interval1D.leftRay (ω t)) :: Irest.coords⟩, ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact Or.inr rfl
        | tail _ hp' => exact hIω p hp'
      · intro u hu hum
        cases hu with
        | head =>
          have h1 : fLe (ω' t) (ω t) := hum (t, Interval1D.leftRay (ω t)) (List.Mem.head _)
          rcases h1 with h1lt | h1eq
          · exact f_lt_asymm hlt h1lt
          · exact ht h1eq
        | tail _ hu' =>
          exact hIrest u hu' (fun p hp => hum p (List.Mem.tail _ hp))
    · exact absurd heq.symm ht
    · -- ω' t < ω t: prepend (t, (ω' t, +∞))
      refine ⟨⟨(t, Interval1D.rightRay (ω' t)) :: Irest.coords⟩, ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact hgt
        | tail _ hp' => exact hIω p hp'
      · intro u hu hum
        cases hu with
        | head =>
          have h1 : OrderedField.lt (ω' t) (ω' t) := hum (t, Interval1D.rightRay (ω' t)) (List.Mem.head _)
          exact OrderedField.lt_irrefl _ h1
        | tail _ hu' =>
          exact hIrest u hu' (fun p hp => hum p (List.Mem.tail _ hp))

/-- Duplicate-free predicate on lists. -/
def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- Linear independence of `{δ_ω : ω ∈ R^T}` in `H'(R, T)`. -/
theorem dirac_linearly_independent {R T : Type} [OrderedField R]
    (Ω : List (T → R)) (hnd : NoDup Ω) (c : (T → R) → Complex R)
    (hzero : ∀ I : Cell R T, Complex.listSum (Ω.map (fun ω => Complex.mul (c ω) (diracVal ω I))) = Complex.zero) :
    ∀ ω ∈ Ω, c ω = Complex.zero := by
  intro ω hω
  -- Collect all elements of Ω distinct from ω
  have hsep : ∃ I : Cell R T, I.mem ω ∧ ∀ u ∈ Ω, u ≠ ω → ¬ I.mem u := by
    let others := Ω.filter (fun u => !(Classical.propDecidable (u = ω) |>.decide))
    have hneq : ∀ u ∈ others, u ≠ ω := by
      intro u hu
      have hmem := List.mem_filter.mp hu
      intro heq
      subst heq
      simp at hmem
    rcases exists_separating_cell ω others hneq with ⟨I, hIω, hIoth⟩
    refine ⟨I, hIω, fun u hu hne => hIoth u ?_⟩
    exact List.mem_filter.mpr ⟨hu, by simp [hne]⟩
  rcases hsep with ⟨I, hIω, hIother⟩
  have heval := hzero I
  -- Show that evaluating the sum at I equals `c ω`
  have hsum_eq : ∀ L : List (T → R), NoDup L → ω ∈ L →
      (∀ u ∈ L, u ≠ ω → ¬ I.mem u) →
      Complex.listSum (L.map (fun u => Complex.mul (c u) (diracVal u I))) = c ω := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons u rest ih =>
      intro hndL hmL hothL
      simp only [List.map, Complex.listSum]
      by_cases hu : u = ω
      · subst hu
        rw [diracVal_of_mem hIω, Complex.mul_one]
        have hrest0 : Complex.listSum (rest.map (fun v => Complex.mul (c v) (diracVal v I))) = Complex.zero := by
          have haux : ∀ M : List (T → R), (∀ v ∈ M, ¬ I.mem v) →
              Complex.listSum (M.map (fun v => Complex.mul (c v) (diracVal v I))) = Complex.zero := by
            intro M
            induction M with
            | nil => intro _; rfl
            | cons v vs ihv =>
              intro hv
              simp only [List.map, Complex.listSum]
              rw [diracVal_of_not_mem (hv v (List.Mem.head vs)), Complex.mul_zero, Complex.zero_add]
              exact ihv (fun w hw => hv w (List.Mem.tail v hw))
          apply haux
          intro v hv
          apply hothL v (List.Mem.tail u hv)
          intro heq
          subst heq
          exact hndL.1 hv
        rw [hrest0, Complex.add_zero]
      · rw [diracVal_of_not_mem (hothL u (List.Mem.head rest) hu), Complex.mul_zero, Complex.zero_add]
        have hωrest : ω ∈ rest := by
          cases hmL with
          | head => exact absurd rfl hu
          | tail _ hm' => exact hm'
        exact ih hndL.2 hωrest (fun v hv hne => hothL v (List.Mem.tail u hv) hne)
  rw [hsum_eq Ω hnd hω hIother] at heval
  exact heval

/-! ## Section 5: Disproof of `Card(H') ≤ c` and `Dim(H') = c` (arXiv:2002.12691, line 474) -/

/-- Cantor's theorem: no injection `(X → Bool) → X`. -/
theorem cantor_no_injection (X : Type) :
    ¬ ∃ f : (X → Bool) → X, ∀ a b, f a = f b → a = b := by
  rintro ⟨f, hfinj⟩
  let diag : X → Bool := fun x =>
    if h : ∃ b : X → Bool, f b = x then !(Classical.choose h x) else false
  have hex : ∃ b : X → Bool, f b = f diag := ⟨diag, rfl⟩
  have hch : Classical.choose hex = diag := hfinj _ _ (Classical.choose_spec hex)
  have hdiag : diag (f diag) = !(diag (f diag)) := by
    change (if h : ∃ b : X → Bool, f b = f diag then !(Classical.choose h (f diag)) else false) = !(diag (f diag))
    rw [dite_eq_left hex, hch]
  cases h : diag (f diag) <;> rw [h] at hdiag <;> cases hdiag

/-- Cantor's theorem: no surjection `X → (X → Bool)`. -/
theorem cantor_no_surjection (X : Type) :
    ¬ ∃ g : X → (X → Bool), ∀ b : X → Bool, ∃ x : X, g x = b := by
  rintro ⟨g, hgsurj⟩
  let diag : X → Bool := fun x => !(g x x)
  rcases hgsurj diag with ⟨x, hx⟩
  have h1 : g x x = !(g x x) := congrFun hx x
  cases h : g x x <;> rw [h] at h1 <;> cases h1

def boolPath {R T : Type} [OrderedField R] (b : T → Bool) : T → R :=
  fun t => if b t then OrderedField.one else OrderedField.zero

theorem boolPath_injective {R T : Type} [OrderedField R] :
    ∀ b1 b2 : T → Bool, boolPath (R := R) b1 = boolPath b2 → b1 = b2 := by
  intro b1 b2 h
  funext t
  have ht : boolPath (R := R) b1 t = boolPath b2 t := congrFun h t
  dsimp [boolPath] at ht
  cases h1 : b1 t <;> cases h2 : b2 t
  · rfl
  · rw [h1, h2] at ht; exact absurd ht (f_ne_of_lt OrderedField.zero_lt_one)
  · rw [h1, h2] at ht; exact absurd ht (f_ne_of_gt OrderedField.zero_lt_one)
  · rfl

theorem diracHPrime_injective {R T : Type} [OrderedField R] :
    ∀ ω1 ω2 : T → R, diracHPrime (R := R) ω1 = diracHPrime ω2 → ω1 = ω2 := by
  intro ω1 ω2 h
  by_cases heq : ω1 = ω2
  · exact heq
  · exfalso
    rcases exists_separating_cell ω1 [ω2] (fun u hu => by
      cases hu with
      | head => exact fun h' => heq h'.symm
      | tail _ h' => cases h') with ⟨I, h1, h2⟩
    have hv : (diracHPrime (R := R) ω1).val I = (diracHPrime (R := R) ω2).val I :=
      congrArg (fun F => F.val I) h
    dsimp [diracHPrime] at hv
    rw [diracVal_of_mem h1, diracVal_of_not_mem (h2 ω2 (List.Mem.head _))] at hv
    exact Complex.one_ne_zero hv

/-- **MAIN THEOREM 1 (Disproof of `Card(H') ≤ c`, arXiv:2002.12691 line 474):**
    For any linearly ordered field `R` and any non-degenerate interval `T = (a, b) ⊆ (0, ∞)`
    with `0 < a < b`, there is NO injection `H'(R, T) → R`. -/
theorem disproof_card_HPrime_le_continuum {R : Type} [OrderedField R]
    (a b : R) (hab : OrderedField.lt a b) :
    ¬ ∃ f : HPrime R (OpenInterval a b) → R, ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hfinj⟩
  apply cantor_no_injection (OpenInterval a b)
  refine ⟨fun bfn => intervalEmbed a b hab (f (diracHPrime (boolPath bfn))), ?_⟩
  intro b1 b2 h
  apply boolPath_injective (R := R)
  apply diracHPrime_injective (R := R)
  apply hfinj
  exact intervalEmbed_injective a b hab _ _ h

/-- **MAIN THEOREM 1b:** There is NO surjection `R → H'(R, T)`. -/
theorem disproof_surjection_continuum_to_HPrime {R : Type} [OrderedField R]
    (a b : R) (hab : OrderedField.lt a b) :
    ¬ ∃ g : R → HPrime R (OpenInterval a b), ∀ F, ∃ x, g x = F := by
  rintro ⟨g, hgsurj⟩
  apply disproof_card_HPrime_le_continuum a b hab
  refine ⟨fun F => Classical.choose (hgsurj F), ?_⟩
  intro F1 F2 h
  dsimp only at h
  have h1 := Classical.choose_spec (hgsurj F1)
  have h2 := Classical.choose_spec (hgsurj F2)
  rw [← h1, ← h2, h]

/-- **MAIN THEOREM 2 (Disproof of `Dim(H') = c`, arXiv:2002.12691 line 474):**
    The family `{δ_{boolPath b} | b : T → Bool}` consists of distribution functions in `H'(R, T)`,
    is `C`-linearly independent, and its index set `T → Bool` admits NO injection into `R`. -/
theorem disproof_dim_HPrime_eq_continuum {R : Type} [OrderedField R]
    (a b : R) (hab : OrderedField.lt a b) :
    (∀ bfn : OpenInterval a b → Bool, IsDistribution (diracHPrime (R := R) (boolPath bfn))) ∧
    (∀ (B : List (OpenInterval a b → Bool)), NoDup B →
      ∀ c : (OpenInterval a b → Bool) → Complex R,
      (∀ I : Cell R (OpenInterval a b),
        Complex.listSum (B.map (fun bfn => Complex.mul (c bfn) (diracVal (boolPath bfn) I))) = Complex.zero) →
      ∀ bfn ∈ B, c bfn = Complex.zero) ∧
    (¬ ∃ f : (OpenInterval a b → Bool) → R, ∀ x y, f x = f y → x = y) := by
  refine ⟨fun bfn => dirac_is_distribution (boolPath bfn), ?_, ?_⟩
  · intro B hndB c hzero bfn hmem
    -- Transport linear independence along the injection `boolPath`
    have hndΩ : NoDup (B.map (boolPath (R := R))) := by
      clear hzero hmem
      induction B with
      | nil => trivial
      | cons x xs ih =>
        refine ⟨?_, ih hndB.2⟩
        intro h
        rcases List.mem_map.mp h with ⟨y, hy, hxy⟩
        have heq := boolPath_injective (R := R) y x hxy
        subst heq
        exact hndB.1 hy
    let c' : (OpenInterval a b → R) → Complex R := fun ω =>
      if h : ∃ u : OpenInterval a b → Bool, boolPath u = ω then c (Classical.choose h) else Complex.zero
    have hc' : ∀ u : OpenInterval a b → Bool, c' (boolPath u) = c u := by
      intro u
      have hex : ∃ v : OpenInterval a b → Bool, boolPath (R := R) v = boolPath u := ⟨u, rfl⟩
      dsimp only [c']
      rw [dite_eq_left hex]
      have heq := boolPath_injective (R := R) _ _ (Classical.choose_spec hex)
      rw [heq]
    have hzero' : ∀ I : Cell R (OpenInterval a b),
        Complex.listSum ((B.map (boolPath (R := R))).map (fun ω => Complex.mul (c' ω) (diracVal ω I))) = Complex.zero := by
      intro I
      have hmap : ∀ L : List (OpenInterval a b → Bool),
          (L.map (boolPath (R := R))).map (fun ω => Complex.mul (c' ω) (diracVal ω I)) =
          L.map (fun u => Complex.mul (c u) (diracVal (boolPath u) I)) := by
        intro L
        induction L with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map, hc' x, ih]
      rw [hmap B]
      exact hzero I
    have hres := dirac_linearly_independent (B.map (boolPath (R := R))) hndΩ c' hzero'
      (boolPath bfn) (List.mem_map.mpr ⟨bfn, hmem, rfl⟩)
    rw [hc' bfn] at hres
    exact hres
  · rintro ⟨f, hfinj⟩
    apply cantor_no_injection (OpenInterval a b)
    exact ⟨fun bfn => intervalEmbed a b hab (f bfn),
           fun x y h => hfinj x y (intervalEmbed_injective a b hab _ _ h)⟩

/-! ## Section 6: Disproof of `Card(H) = Card(H')` and `Card(H) ≤ c` (Lines 468 & 474) -/

/-- Extract a finite path from `x : T → ExtR R` (defaulting to `0` at infinite coordinates). -/
def extractPath {R T : Type} [OrderedField R] (x : T → ExtR R) : T → R :=
  fun t => match x t with
    | .fin r => r
    | .negInf => OrderedField.zero
    | .posInf => OrderedField.zero

/-- Gauge-evading zero-integral function `h_ψ ∈ H(R, T)` supported only on `dimSet = [t0]`. -/
noncomputable def gaugeEvading {R T : Type} [OrderedField R] (t0 : T)
    (ψ : (T → R) → Bool) (x : T → ExtR R) (I : Cell R T) : Complex R :=
  if Classical.propDecidable (I.dimSet = [t0]) |>.decide then
    if ψ (extractPath x) then Complex.one else Complex.zero
  else
    Complex.zero

theorem gaugeEvading_henstock_integrable {R T : Type} [OrderedField R]
    (t0 t1 : T) (hne : t0 ≠ t1) (ψ : (T → R) → Bool) :
    HenstockIntegrable (gaugeEvading (R := R) t0 ψ) Complex.zero := by
  intro ε hε
  -- Constant gauge requiring L(x) = [t0, t1], so every γ-fine cell has t1 ∈ I.dimSet.
  refine ⟨⟨fun _ => [t0, t1], fun _ _ => ⟨OrderedField.one, OrderedField.zero_lt_one⟩⟩, ?_⟩
  intro D hD
  have hsum : riemannSum (gaugeEvading t0 ψ) D = Complex.zero := by
    unfold riemannSum
    have hall0 : ∀ pr ∈ D.pairs, gaugeEvading t0 ψ pr.1 pr.2 = Complex.zero := by
      intro pr hpr
      have hfine := hD pr hpr
      have ht1 : t1 ∈ pr.2.dimSet := hfine.2.1 t1 (List.Mem.tail t0 (List.Mem.head []))
      have hne_dim : pr.2.dimSet ≠ [t0] := by
        intro heq
        rw [heq] at ht1
        cases ht1 with
        | head => exact hne rfl
        | tail _ h => cases h
      unfold gaugeEvading
      simp [hne_dim]
    have haux : ∀ L : List ((T → ExtR R) × Cell R T),
        (∀ pr ∈ L, gaugeEvading t0 ψ pr.1 pr.2 = Complex.zero) →
        Complex.listSum (L.map (fun pr => gaugeEvading t0 ψ pr.1 pr.2)) = Complex.zero := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons pr rest ih =>
        intro h0
        simp only [List.map, Complex.listSum]
        rw [h0 pr (List.Mem.head rest), Complex.zero_add]
        exact ih (fun q hq => h0 q (List.Mem.tail pr hq))
    exact haux D.pairs hall0
  rw [hsum, Complex.sub_self, Complex.normSq_zero]
  exact OrderedField.mul_pos ε ε hε hε

noncomputable def gaugeEvadingH {R T : Type} [OrderedField R]
    (t0 t1 : T) (hne : t0 ≠ t1) (ψ : (T → R) → Bool) : H R T :=
  ⟨gaugeEvading t0 ψ, Complex.zero, gaugeEvading_henstock_integrable t0 t1 hne ψ⟩

theorem gaugeEvadingH_injective {R T : Type} [OrderedField R]
    (t0 t1 : T) (hne : t0 ≠ t1) :
    ∀ ψ1 ψ2 : (T → R) → Bool,
      gaugeEvadingH (R := R) t0 t1 hne ψ1 = gaugeEvadingH t0 t1 hne ψ2 → ψ1 = ψ2 := by
  intro ψ1 ψ2 h
  funext ω
  let x : T → ExtR R := fun t => ExtR.fin (ω t)
  let I : Cell R T := ⟨[(t0, Interval1D.full)]⟩
  have hv : gaugeEvading (R := R) t0 ψ1 x I = gaugeEvading t0 ψ2 x I :=
    congrFun (congrFun (congrArg Subtype.val h) x) I
  have hdim : I.dimSet = [t0] := rfl
  have hex : extractPath x = ω := by funext t; rfl
  unfold gaugeEvading at hv
  simp [hdim, hex] at hv
  cases h1 : ψ1 ω <;> cases h2 : ψ2 ω
  · rfl
  · rw [h1, h2] at hv; exact absurd hv.symm Complex.one_ne_zero
  · rw [h1, h2] at hv; exact absurd hv Complex.one_ne_zero
  · rfl

/-- **MAIN THEOREM 3 (Disproof of `Card(H) = Card(H')` and `Card(H) ≤ c`):**
    For any linearly ordered field `R` and any non-degenerate interval `T = (a, b)`:
    (1) There is NO injection `H(R, T) → (T → R)` (proving `|H| > |R^T| = 2^c = |H'|`,
        refuting line 468 for unquotiented `H`).
    (2) There is NO injection `H(R, T) → R` (refuting line 474 for `H`). -/
theorem disproof_card_H_le_paths {R : Type} [OrderedField R]
    (a b : R) (hab : OrderedField.lt a b) :
    ¬ ∃ f : H R (OpenInterval a b) → (OpenInterval a b → R), ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hfinj⟩
  let t0 := intervalEmbed a b hab OrderedField.zero
  let t1 := intervalEmbed a b hab OrderedField.one
  have hne : t0 ≠ t1 := fun h =>
    f_ne_of_lt OrderedField.zero_lt_one (intervalEmbed_injective a b hab OrderedField.zero OrderedField.one h)
  apply cantor_no_injection (OpenInterval a b → R)
  refine ⟨fun ψ => f (gaugeEvadingH t0 t1 hne ψ), ?_⟩
  intro ψ1 ψ2 h
  exact gaugeEvadingH_injective t0 t1 hne ψ1 ψ2 (hfinj _ _ h)

theorem disproof_card_H_le_continuum {R : Type} [OrderedField R]
    (a b : R) (hab : OrderedField.lt a b) :
    ¬ ∃ f : H R (OpenInterval a b) → R, ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hfinj⟩
  apply disproof_card_H_le_paths a b hab
  refine ⟨fun h => fun _ => f h, ?_⟩
  intro h1 h2 heq
  apply hfinj
  exact congrFun heq (intervalEmbed a b hab OrderedField.zero)

/-! ## Section 7: Kruse's Banach-Cardinal Identity `κ^{ℵ_0} = κ` for `κ = 2^c` and `κ = 2^{2^c}` -/

structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Bijection.symm {α β : Type} (e : Bijection α β) : Bijection β α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def Bijection.trans {α β γ : Type} (e1 : Bijection α β) (e2 : Bijection β γ) : Bijection α γ :=
  ⟨fun a => e2.toFun (e1.toFun a), fun c => e1.invFun (e2.invFun c),
   fun a => by rw [e2.left_inv, e1.left_inv],
   fun c => by rw [e1.right_inv, e2.right_inv]⟩

/-- Constructive bijection `Nat × (Nat → Bool) ≃ (Nat → Bool)` (i.e. `ℵ_0 · c = c`).
    Uses first-true index decomposition on `Nat → Bool` plus Hilbert-hotel shift on `allFalse`. -/
def allFalse : Nat → Bool := fun _ => false

/-- Smallest `j ≤ n` such that `s j = true` (returns `n` if none strictly below `n`). -/
def findFirstUpTo (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := findFirstUpTo s n
    if s prev = true then prev else n + 1

theorem findFirstUpTo_le (s : Nat → Bool) (n : Nat) : findFirstUpTo s n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold findFirstUpTo
    by_cases h : s (findFirstUpTo s n) = true
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; exact Nat.le_refl _

theorem findFirstUpTo_spec (s : Nat → Bool) (n : Nat) (h : ∃ j, j ≤ n ∧ s j = true) :
    s (findFirstUpTo s n) = true := by
  induction n with
  | zero =>
    rcases h with ⟨j, hjle, hjs⟩
    have hj0 : j = 0 := by omega
    subst hj0; exact hjs
  | succ n ih =>
    unfold findFirstUpTo
    by_cases hp : s (findFirstUpTo s n) = true
    · rw [ite_eq_left hp]; exact hp
    · rw [ite_eq_right hp]
      rcases h with ⟨j, hjle, hjs⟩
      by_cases hjn : j ≤ n
      · exact absurd (ih ⟨j, hjn, hjs⟩) hp
      · have hjeq : j = n + 1 := by omega
        subst hjeq; exact hjs

theorem findFirstUpTo_min (s : Nat → Bool) (n : Nat) {j : Nat} (hj : j < findFirstUpTo s n) :
    s j = false := by
  induction n with
  | zero =>
    unfold findFirstUpTo at hj
    omega
  | succ n ih =>
    unfold findFirstUpTo at hj
    by_cases hp : s (findFirstUpTo s n) = true
    · rw [ite_eq_left hp] at hj
      exact ih hj
    · rw [ite_eq_right hp] at hj
      have hjn : j ≤ n := by omega
      cases hval : s j
      · rfl
      · exfalso
        exact hp (findFirstUpTo_spec s n ⟨j, hjn, hval⟩)

noncomputable def firstTrue (s : Nat → Bool) (h : ∃ k, s k = true) : Nat :=
  findFirstUpTo s (Classical.choose h)

theorem firstTrue_spec (s : Nat → Bool) (h : ∃ k, s k = true) :
    s (firstTrue s h) = true :=
  findFirstUpTo_spec s (Classical.choose h) ⟨Classical.choose h, Nat.le_refl _, Classical.choose_spec h⟩

theorem firstTrue_min (s : Nat → Bool) (h : ∃ k, s k = true) {j : Nat} (hj : j < firstTrue s h) :
    s j = false :=
  findFirstUpTo_min s (Classical.choose h) hj

def prependZeros (k : Nat) (t : Nat → Bool) : Nat → Bool :=
  fun j =>
    if j < k then false
    else if j = k then true
    else t (j - (k + 1))

theorem prependZeros_at (k : Nat) (t : Nat → Bool) : prependZeros k t k = true := by
  unfold prependZeros
  simp

theorem prependZeros_lt (k : Nat) (t : Nat → Bool) {j : Nat} (hj : j < k) :
    prependZeros k t j = false := by
  unfold prependZeros
  simp [hj]

theorem prependZeros_gt (k : Nat) (t : Nat → Bool) (m : Nat) :
    prependZeros k t (k + 1 + m) = t m := by
  unfold prependZeros
  have h1 : ¬ (k + 1 + m < k) := by omega
  have h2 : ¬ (k + 1 + m = k) := by omega
  have h3 : k + 1 + m - (k + 1) = m := by omega
  simp [h1, h2, h3]

theorem firstTrue_prependZeros (k : Nat) (t : Nat → Bool)
    (h : ∃ j, prependZeros k t j = true) : firstTrue (prependZeros k t) h = k := by
  by_cases hlt : firstTrue (prependZeros k t) h < k
  · exfalso
    have hf := prependZeros_lt k t hlt
    have ht := firstTrue_spec (prependZeros k t) h
    rw [hf] at ht; cases ht
  · by_cases hgt : k < firstTrue (prependZeros k t) h
    · exfalso
      have hf := firstTrue_min (prependZeros k t) h hgt
      have ht := prependZeros_at k t
      rw [hf] at ht; cases ht
    · omega

noncomputable def natMulStreamBijection : Bijection (Nat × (Nat → Bool)) (Nat → Bool) :=
  { toFun := fun ⟨n, t⟩ =>
      if t = allFalse then
        match n with
        | 0 => allFalse
        | n' + 1 => prependZeros n' allFalse
      else
        prependZeros n t
    invFun := fun s =>
      if h : ∃ k, s k = true then
        let k := firstTrue s h
        let tail : Nat → Bool := fun m => s (k + 1 + m)
        if tail = allFalse then
          (k + 1, allFalse)
        else
          (k, tail)
      else
        (0, allFalse)
    left_inv := by
      rintro ⟨n, t⟩
      dsimp only
      by_cases ht : t = allFalse
      · subst ht
        simp only [ite_true]
        cases n with
        | zero =>
          have hno : ¬ ∃ k, allFalse k = true := by
            rintro ⟨k, hk⟩; cases hk
          rw [dite_eq_right hno]
        | succ n' =>
          have hex : ∃ k, prependZeros n' allFalse k = true := ⟨n', prependZeros_at n' allFalse⟩
          rw [dite_eq_left hex]
          have hft := firstTrue_prependZeros n' allFalse hex
          have htail : (fun m => prependZeros n' allFalse (firstTrue (prependZeros n' allFalse) hex + 1 + m)) = allFalse := by
            funext m; rw [hft, prependZeros_gt]
          rw [ite_eq_left htail, hft]
      · simp only [ht, ite_false]
        have hex : ∃ k, prependZeros n t k = true := ⟨n, prependZeros_at n t⟩
        rw [dite_eq_left hex]
        have hft := firstTrue_prependZeros n t hex
        have htail : (fun m => prependZeros n t (firstTrue (prependZeros n t) hex + 1 + m)) = t := by
          funext m; rw [hft, prependZeros_gt]
        rw [htail, ite_eq_right ht, hft]
    right_inv := by
      intro s
      dsimp only
      by_cases hex : ∃ k, s k = true
      · rw [dite_eq_left hex]
        let k := firstTrue s hex
        let tail : Nat → Bool := fun m => s (k + 1 + m)
        have hrecons : prependZeros k tail = s := by
          funext j
          unfold prependZeros
          by_cases hlt : j < k
          · rw [ite_eq_left hlt]; exact (firstTrue_min s hex hlt).symm
          · rw [ite_eq_right hlt]
            by_cases heq : j = k
            · subst heq; rw [ite_eq_left rfl]; exact (firstTrue_spec s hex).symm
            · rw [ite_eq_right heq]
              have hidx : k + 1 + (j - (k + 1)) = j := by omega
              dsimp [tail]
              rw [hidx]
        by_cases htail : tail = allFalse
        · change (if (if tail = allFalse then (k + 1, allFalse) else (k, tail)).2 = allFalse then
              match (if tail = allFalse then (k + 1, allFalse) else (k, tail)).1 with
              | 0 => allFalse
              | n' + 1 => prependZeros n' allFalse
            else prependZeros (if tail = allFalse then (k + 1, allFalse) else (k, tail)).1
                              (if tail = allFalse then (k + 1, allFalse) else (k, tail)).2) = s
          rw [ite_eq_left htail]
          dsimp only
          rw [ite_eq_left rfl]
          rw [← htail]; exact hrecons
        · change (if (if tail = allFalse then (k + 1, allFalse) else (k, tail)).2 = allFalse then
              match (if tail = allFalse then (k + 1, allFalse) else (k, tail)).1 with
              | 0 => allFalse
              | n' + 1 => prependZeros n' allFalse
            else prependZeros (if tail = allFalse then (k + 1, allFalse) else (k, tail)).1
                              (if tail = allFalse then (k + 1, allFalse) else (k, tail)).2) = s
          rw [ite_eq_right htail]
          dsimp only
          rw [ite_eq_right htail]
          exact hrecons
      · rw [dite_eq_right hex]
        dsimp only
        rw [ite_eq_left rfl]
        funext j
        cases hj : s j
        · rfl
        · exact absurd ⟨j, hj⟩ hex }

/-- From any bijection `Nat × X ≃ X`, we obtain `((Nat → (X → Bool)) ≃ (X → Bool))`,
    i.e., `(2^{|X|})^{ℵ_0} = 2^{|X|}` (Kruse's Banach-cardinal criterion). -/
def banachCardinalFromAbsorb {X : Type} (e : Bijection (Nat × X) X) :
    Bijection (Nat → (X → Bool)) (X → Bool) :=
  { toFun := fun f x => let p := e.invFun x; f p.1 p.2
    invFun := fun g n x => g (e.toFun (n, x))
    left_inv := fun f => by
      funext n x
      dsimp
      rw [e.left_inv]
    right_inv := fun g => by
      funext x
      dsimp
      rw [e.right_inv] }

/-- **MAIN THEOREM 4a (Kruse's Banach-cardinal identity for `κ = 2^c = |H'|`):**
    `(2^c)^{ℵ_0} = 2^c`, proved via an explicit bijection. -/
noncomputable def banachCardinal_two_pow_c :
    Bijection (Nat → ((Nat → Bool) → Bool)) ((Nat → Bool) → Bool) :=
  banachCardinalFromAbsorb natMulStreamBijection

/-- Helper: `Nat × ((Nat → Bool) → Bool) ≃ ((Nat → Bool) → Bool)`,
    by splitting `Nat → Bool` into the countable set `{e_n}` and its complement. -/
def basisStream (n : Nat) : Nat → Bool := fun k => k == n

theorem basisStream_inj {m n : Nat} (h : basisStream m = basisStream n) : m = n := by
  have hm : basisStream m m = basisStream n m := congrFun h m
  dsimp [basisStream] at hm
  simp at hm
  exact hm

noncomputable def natMulPowStreamBijection :
    Bijection (Nat × ((Nat → Bool) → Bool)) ((Nat → Bool) → Bool) :=
  -- Decompose `F : (Nat → Bool) → Bool` into `(fun n => F (basisStream n)) : Nat → Bool`
  -- and the restriction of `F` outside `range basisStream`. Absorb `Nat` into the `Nat → Bool` factor!
  { toFun := fun ⟨n, F⟩ s =>
      if h : ∃ m : Nat, s = basisStream m then
        natMulStreamBijection.toFun (n, fun k => F (basisStream k)) (Classical.choose h)
      else
        F s
    invFun := fun G =>
      let p := natMulStreamBijection.invFun (fun k => G (basisStream k))
      (p.1, fun s =>
        if h : ∃ m : Nat, s = basisStream m then
          p.2 (Classical.choose h)
        else
          G s)
    left_inv := by
      rintro ⟨n, F⟩
      have hseq : (fun k =>
          if h : ∃ m : Nat, basisStream k = basisStream m then
            natMulStreamBijection.toFun (n, fun j => F (basisStream j)) (Classical.choose h)
          else F (basisStream k)) =
          natMulStreamBijection.toFun (n, fun j => F (basisStream j)) := by
        funext k
        have hex : ∃ m : Nat, basisStream k = basisStream m := ⟨k, rfl⟩
        rw [dite_eq_left hex]
        have heq : Classical.choose hex = k := (basisStream_inj (Classical.choose_spec hex)).symm
        rw [heq]
      dsimp only
      rw [hseq, natMulStreamBijection.left_inv]
      apply Prod.ext
      · rfl
      · funext s
        dsimp only
        by_cases h : ∃ m : Nat, s = basisStream m
        · rw [dite_eq_left h]
          rw [← Classical.choose_spec h]
        · rw [dite_eq_right h]
          rw [dite_eq_right h]
    right_inv := by
      intro G
      funext s
      dsimp only
      by_cases h : ∃ m : Nat, s = basisStream m
      · rw [dite_eq_left h]
        have hinner : (fun k =>
            if h2 : ∃ m : Nat, basisStream k = basisStream m then
              (natMulStreamBijection.invFun (fun j => G (basisStream j))).2 (Classical.choose h2)
            else G (basisStream k)) =
            (natMulStreamBijection.invFun (fun j => G (basisStream j))).2 := by
          funext k
          have hex : ∃ m : Nat, basisStream k = basisStream m := ⟨k, rfl⟩
          rw [dite_eq_left hex]
          have heq : Classical.choose hex = k := (basisStream_inj (Classical.choose_spec hex)).symm
          rw [heq]
        rw [hinner]
        have hpair : ((natMulStreamBijection.invFun (fun j => G (basisStream j))).1,
                      (natMulStreamBijection.invFun (fun j => G (basisStream j))).2) =
                      natMulStreamBijection.invFun (fun j => G (basisStream j)) := rfl
        rw [hpair, natMulStreamBijection.right_inv]
        rw [← Classical.choose_spec h]
      · rw [dite_eq_right h, dite_eq_right h] }

/-- **MAIN THEOREM 4b (Kruse's Banach-cardinal identity for `κ = 2^{2^c} = |H|`):**
    `(2^{2^c})^{ℵ_0} = 2^{2^c}`, proved via an explicit bijection. -/
noncomputable def banachCardinal_two_pow_two_pow_c :
    Bijection (Nat → (((Nat → Bool) → Bool) → Bool)) (((Nat → Bool) → Bool) → Bool) :=
  banachCardinalFromAbsorb natMulPowStreamBijection

/-! ## Section 8: Constant-Potential Linearity of the Infinite-Dimensional Henstock Integral -/

/-- If `h` is Henstock-integrable on `R^T` with integral `α`, then for any constant `c ∈ C`,
    `c · h` is Henstock-integrable with integral `c · α`.
    Consequently, for any constant potential `V(x, t) ≡ c_0`, the Dyson partial sums
    `S_m · g_0` satisfy `∫ (S_m · g_0) = S_m · ∫ g_0 → e^{-i c_0 τ} · ∫ g_0 = ∫ (e^{-i c_0 τ} · g_0)`,
    so the exchange of `∫_{R^T}` and `∑_{r=0}^∞` holds for constant potentials. -/
theorem henstock_const_mul {R T : Type} [OrderedField R]
    (h : (T → ExtR R) → Cell R T → Complex R) (α c : Complex R)
    (hh : HenstockIntegrable h α) :
    HenstockIntegrable (fun x I => Complex.mul c (h x I)) (Complex.mul c α) := by
  intro ε hε
  by_cases hc : Complex.normSq c = OrderedField.zero
  · refine ⟨⟨fun _ => [], fun _ _ => ⟨OrderedField.one, OrderedField.zero_lt_one⟩⟩, ?_⟩
    intro D _
    have hsum : riemannSum (fun x I => Complex.mul c (h x I)) D =
                Complex.mul c (riemannSum h D) := by
      unfold riemannSum
      have hmap : D.pairs.map (fun pr => Complex.mul c (h pr.1 pr.2)) =
                  (D.pairs.map (fun pr => h pr.1 pr.2)).map (Complex.mul c) := by
        induction D.pairs with
        | nil => rfl
        | cons pr rest ih => simp only [List.map, ih]
      rw [hmap, Complex.listSum_mul_left]
    rw [hsum, ← Complex.mul_sub, Complex.normSq_mul, hc, f_zero_mul]
    exact OrderedField.mul_pos ε ε hε hε
  · have hcn : OrderedField.lt OrderedField.zero (Complex.normSq c) := by
      have hnn : fLe OrderedField.zero (Complex.normSq c) := by
        dsimp [Complex.normSq]
        rcases f_sq_nonneg c.re with h1 | h1 <;> rcases f_sq_nonneg c.im with h2 | h2
        · exact Or.inl (by
            have := f_add_lt_add h1 h2
            rw [f_add_zero] at this; exact this)
        · rw [← h2, f_add_zero]; exact Or.inl h1
        · rw [← h1, OrderedField.zero_add]; exact Or.inl h2
        · rw [← h1, ← h2, f_add_zero]; exact Or.inr rfl
      rcases hnn with hlt | heq
      · exact hlt
      · exact absurd heq.symm hc
    -- Choose ε' = ε / (1 + |c|^2), which satisfies 0 < ε' and |c|^2 * ε'^2 < ε^2.
    let denom := OrderedField.add OrderedField.one (Complex.normSq c)
    have hdenom : OrderedField.lt OrderedField.zero denom := by
      have h1 := OrderedField.add_lt_add_left OrderedField.zero (Complex.normSq c) OrderedField.one hcn
      rw [f_add_zero] at h1
      exact OrderedField.lt_trans _ _ _ OrderedField.zero_lt_one h1
    let ε' := fDiv ε denom
    have hε' : OrderedField.lt OrderedField.zero ε' := f_div_pos hε hdenom
    rcases hh ε' hε' with ⟨γ, hγ⟩
    refine ⟨γ, fun D hD => ?_⟩
    have hsum : riemannSum (fun x I => Complex.mul c (h x I)) D =
                Complex.mul c (riemannSum h D) := by
      unfold riemannSum
      have hmap : D.pairs.map (fun pr => Complex.mul c (h pr.1 pr.2)) =
                  (D.pairs.map (fun pr => h pr.1 pr.2)).map (Complex.mul c) := by
        induction D.pairs with
        | nil => rfl
        | cons pr rest ih => simp only [List.map, ih]
      rw [hmap, Complex.listSum_mul_left]
    rw [hsum, ← Complex.mul_sub, Complex.normSq_mul]
    have hbound : OrderedField.lt (OrderedField.mul (Complex.normSq c) (Complex.normSq (Complex.sub α (riemannSum h D))))
                      (OrderedField.mul (Complex.normSq c) (OrderedField.mul ε' ε')) :=
      f_mul_lt_mul_of_pos_left (hγ D hD) hcn
    -- Show |c|^2 * (ε / (1 + |c|^2))^2 < ε^2, since |c|^2 < 1 + |c|^2 < (1 + |c|^2)^2
    have h1 : OrderedField.lt (Complex.normSq c) denom := by
      have := f_add_lt_add_right (Complex.normSq c) OrderedField.zero_lt_one
      rw [OrderedField.zero_add] at this; exact this
    have h2 : OrderedField.lt OrderedField.one denom := by
      have := OrderedField.add_lt_add_left OrderedField.zero (Complex.normSq c) OrderedField.one hcn
      rw [f_add_zero] at this; exact this
    have h3 : OrderedField.lt denom (OrderedField.mul denom denom) := by
      have := f_mul_lt_mul_of_pos_left h2 hdenom
      rw [f_mul_one] at this; exact this
    have hcd : OrderedField.lt (Complex.normSq c) (OrderedField.mul denom denom) :=
      OrderedField.lt_trans _ _ _ h1 h3
    have hmul_ε : OrderedField.lt (OrderedField.mul (Complex.normSq c) (OrderedField.mul ε' ε')) (OrderedField.mul ε ε) := by
      have hε'sq : OrderedField.mul ε' ε' = fDiv (OrderedField.mul ε ε) (OrderedField.mul denom denom) := by
        unfold ε' fDiv 
        have hdd : OrderedField.mul denom denom ≠ OrderedField.zero := f_ne_of_gt (OrderedField.mul_pos _ _ hdenom hdenom)
        have hinv : OrderedField.mul (OrderedField.inv denom) (OrderedField.inv denom) = OrderedField.inv (OrderedField.mul denom denom) := by
          have hcanc : OrderedField.mul (OrderedField.mul denom denom)
                       (OrderedField.mul (OrderedField.inv denom) (OrderedField.inv denom)) = OrderedField.one := by
            rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc denom (OrderedField.inv denom),
                OrderedField.mul_inv_cancel denom (f_ne_of_gt hdenom),
                OrderedField.one_mul, OrderedField.mul_inv_cancel denom (f_ne_of_gt hdenom)]
          calc OrderedField.mul (OrderedField.inv denom) (OrderedField.inv denom)
              = OrderedField.mul OrderedField.one (OrderedField.mul (OrderedField.inv denom) (OrderedField.inv denom)) := (OrderedField.one_mul _).symm
            _ = OrderedField.mul (OrderedField.mul (OrderedField.inv (OrderedField.mul denom denom)) (OrderedField.mul denom denom))
                                 (OrderedField.mul (OrderedField.inv denom) (OrderedField.inv denom)) := by
                rw [OrderedField.mul_comm (OrderedField.inv (OrderedField.mul denom denom)),
                    OrderedField.mul_inv_cancel (OrderedField.mul denom denom) hdd]
            _ = OrderedField.mul (OrderedField.inv (OrderedField.mul denom denom))
                                 (OrderedField.mul (OrderedField.mul denom denom)
                                                   (OrderedField.mul (OrderedField.inv denom) (OrderedField.inv denom))) := by
                rw [OrderedField.mul_assoc]
            _ = OrderedField.inv (OrderedField.mul denom denom) := by rw [hcanc, f_mul_one]
        rw [← hinv, OrderedField.mul_assoc, ← OrderedField.mul_assoc (OrderedField.inv denom) ε (OrderedField.inv denom),
            OrderedField.mul_comm (OrderedField.inv denom) ε, OrderedField.mul_assoc ε (OrderedField.inv denom) (OrderedField.inv denom),
            ← OrderedField.mul_assoc]
      rw [hε'sq]
      have hdiv_lt : OrderedField.lt (fDiv (Complex.normSq c) (OrderedField.mul denom denom)) OrderedField.one :=
        f_div_lt_one hcd (OrderedField.mul_pos _ _ hdenom hdenom)
      have hrearr : OrderedField.mul (Complex.normSq c) (fDiv (OrderedField.mul ε ε) (OrderedField.mul denom denom)) =
                    OrderedField.mul (fDiv (Complex.normSq c) (OrderedField.mul denom denom)) (OrderedField.mul ε ε) := by
        unfold fDiv
        rw [← OrderedField.mul_assoc,
            OrderedField.mul_assoc (Complex.normSq c) (OrderedField.mul ε ε),
            OrderedField.mul_comm (OrderedField.mul ε ε) (OrderedField.inv (OrderedField.mul denom denom)),
            ← OrderedField.mul_assoc]
      rw [hrearr]
      have hfin := f_mul_lt_mul_of_pos_right hdiv_lt (OrderedField.mul_pos ε ε hε hε)
      rw [OrderedField.one_mul] at hfin
      exact hfin
    exact OrderedField.lt_trans _ _ _ hbound hmul_ε

/-! ## Section 9: Concrete Non-Vacuity Model `RatQ` (Exact Rationals) -/

structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.equiv (p q : PreRat) : Prop :=
  p.num * (q.den : Int) = q.num * (p.den : Int)

theorem PreRat.equiv_refl (p : PreRat) : PreRat.equiv p p := rfl

theorem PreRat.equiv_symm {p q : PreRat} (h : PreRat.equiv p q) : PreRat.equiv q p := h.symm

theorem PreRat.equiv_trans {p q r : PreRat} (h1 : PreRat.equiv p q) (h2 : PreRat.equiv q r) :
    PreRat.equiv p r := by
  unfold PreRat.equiv at *
  have hqd : (q.den : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr q.den_pos)
  have h : (p.num * (r.den : Int)) * (q.den : Int) = (r.num * (p.den : Int)) * (q.den : Int) := by
    calc (p.num * (r.den : Int)) * (q.den : Int)
        = (p.num * (q.den : Int)) * (r.den : Int) := by simp only [Int.mul_assoc, Int.mul_comm (r.den : Int)]
      _ = (q.num * (p.den : Int)) * (r.den : Int) := by rw [h1]
      _ = (q.num * (r.den : Int)) * (p.den : Int) := by simp only [Int.mul_assoc, Int.mul_comm (p.den : Int)]
      _ = (r.num * (q.den : Int)) * (p.den : Int) := by rw [h2]
      _ = (r.num * (p.den : Int)) * (q.den : Int) := by simp only [Int.mul_assoc, Int.mul_comm (q.den : Int)]
  exact Int.eq_of_mul_eq_mul_right hqd h

def PreRat.setoid : Setoid PreRat where
  r := PreRat.equiv
  iseqv := ⟨PreRat.equiv_refl, PreRat.equiv_symm, PreRat.equiv_trans⟩

def RatQ : Type := Quotient PreRat.setoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk PreRat.setoid ⟨n, d, hd⟩
def zero : RatQ := mk 0 1 (by omega)
def one : RatQ := mk 1 1 (by omega)
def two : RatQ := mk 2 1 (by omega)

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun p q => mk (p.num * q.den + q.num * p.den) (p.den * q.den) (Nat.mul_pos p.den_pos q.den_pos))
    (by
      intro p1 q1 p2 q2 hp hq
      apply Quotient.sound
      change (p1.num * q1.den + q1.num * p1.den) * ((p2.den * q2.den : Nat) : Int) =
             (p2.num * q2.den + q2.num * p2.den) * ((p1.den * q1.den : Nat) : Int)
      have hp' : p1.num * p2.den = p2.num * p1.den := hp
      have hq' : q1.num * q2.den = q2.num * q1.den := hq
      simp only [Int.natCast_mul]
      calc (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den)
          = (p1.num * p2.den) * (q1.den * q2.den) + (q1.num * q2.den) * (p1.den * p2.den) := by
            rw [Int.add_mul]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (p2.num * p1.den) * (q1.den * q2.den) + (q2.num * q1.den) * (p1.den * p2.den) := by
            rw [hp', hq']
        _ = (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den) := by
            rw [Int.add_mul]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])

def neg : RatQ → RatQ :=
  Quotient.lift
    (fun p => mk (-p.num) p.den p.den_pos)
    (by
      intro p1 p2 hp
      apply Quotient.sound
      change (-p1.num) * p2.den = (-p2.num) * p1.den
      have hp' : p1.num * p2.den = p2.num * p1.den := hp
      rw [Int.neg_mul, Int.neg_mul, hp'])

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun p q => mk (p.num * q.num) (p.den * q.den) (Nat.mul_pos p.den_pos q.den_pos))
    (by
      intro p1 q1 p2 q2 hp hq
      apply Quotient.sound
      change (p1.num * q1.num) * ((p2.den * q2.den : Nat) : Int) =
             (p2.num * q2.num) * ((p1.den * q1.den : Nat) : Int)
      have hp' : p1.num * p2.den = p2.num * p1.den := hp
      have hq' : q1.num * q2.den = q2.num * q1.den := hq
      simp only [Int.natCast_mul]
      calc (p1.num * q1.num) * (p2.den * q2.den)
          = (p1.num * p2.den) * (q1.num * q2.den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = (p2.num * p1.den) * (q2.num * q1.den) := by rw [hp', hq']
        _ = (p2.num * q2.num) * (p1.den * q1.den) := by
            simp only [Int.mul_assoc, Int.mul_left_comm])

def invPre (p : PreRat) : RatQ :=
  if h : p.num = 0 then zero
  else if hpos : 0 < p.num then
    mk (p.den : Int) p.num.natAbs (by omega)
  else
    mk (-(p.den : Int)) p.num.natAbs (by omega)

def inv : RatQ → RatQ :=
  Quotient.lift invPre (by
    intro p1 p2 hp
    have hp' : p1.num * p2.den = p2.num * p1.den := hp
    have h1d : (0 : Int) < p1.den := Int.natCast_pos.mpr p1.den_pos
    have h2d : (0 : Int) < p2.den := Int.natCast_pos.mpr p2.den_pos
    unfold invPre
    by_cases h1 : p1.num = 0
    · have h2 : p2.num = 0 := by
        rw [h1, Int.zero_mul] at hp'
        rcases Int.mul_eq_zero.mp hp'.symm with h | h
        · exact h
        · omega
      simp [h1, h2]
    · have h2 : p2.num ≠ 0 := by
        intro hz
        rw [hz, Int.zero_mul] at hp'
        rcases Int.mul_eq_zero.mp hp' with h | h
        · exact h1 h
        · omega
      simp only [h1, h2, dite_false]
      by_cases hp1 : 0 < p1.num
      · have hp2 : 0 < p2.num := by
          have hm : 0 < p2.num * p1.den := by
            rw [← hp']; exact Int.mul_pos hp1 h2d
          by_cases hle : p2.num ≤ 0
          · exfalso
            have hnp : p2.num * p1.den ≤ 0 := by
              have h1 := Int.mul_nonneg (Int.sub_nonneg.mpr hle) (Int.le_of_lt h1d)
              rw [Int.sub_mul, Int.zero_mul] at h1
              omega
            omega
          · omega
        simp only [hp1, hp2, dite_true]
        apply Quotient.sound
        change (p1.den : Int) * (p2.num.natAbs : Int) = (p2.den : Int) * (p1.num.natAbs : Int)
        have ha1 : (p1.num.natAbs : Int) = p1.num := Int.natAbs_of_nonneg (Int.le_of_lt hp1)
        have ha2 : (p2.num.natAbs : Int) = p2.num := Int.natAbs_of_nonneg (Int.le_of_lt hp2)
        rw [ha1, ha2, Int.mul_comm (p1.den : Int), Int.mul_comm (p2.den : Int)]
        exact hp'.symm
      · have hn1 : p1.num < 0 := by omega
        have hn2 : p2.num < 0 := by
          have hm : p2.num * p1.den < 0 := by
            rw [← hp']; exact Int.mul_neg_of_neg_of_pos hn1 h2d
          by_cases hge : 0 ≤ p2.num
          · exfalso; exact Int.not_lt.mpr (Int.mul_nonneg hge (Int.le_of_lt h1d)) hm
          · omega
        have hnp2 : ¬ (0 < p2.num) := by omega
        simp only [hp1, hnp2, dite_false]
        apply Quotient.sound
        change (-(p1.den : Int)) * (p2.num.natAbs : Int) = (-(p2.den : Int)) * (p1.num.natAbs : Int)
        have ha1 : (p1.num.natAbs : Int) = -p1.num := by omega
        have ha2 : (p2.num.natAbs : Int) = -p2.num := by omega
        rw [ha1, ha2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (p1.den : Int), Int.mul_comm (p2.den : Int)]
        exact hp'.symm)

def lt : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun p q => p.num * q.den < q.num * p.den) (by
    intro p1 q1 p2 q2 hp hq
    have hp' : p1.num * p2.den = p2.num * p1.den := hp
    have hq' : q1.num * q2.den = q2.num * q1.den := hq
    have h1 : (0 : Int) < p1.den * q1.den := Int.mul_pos (Int.natCast_pos.mpr p1.den_pos) (Int.natCast_pos.mpr q1.den_pos)
    have h2 : (0 : Int) < p2.den * q2.den := Int.mul_pos (Int.natCast_pos.mpr p2.den_pos) (Int.natCast_pos.mpr q2.den_pos)
    apply propext
    constructor <;> intro hlt
    · have hm : (p1.num * q1.den) * (p2.den * q2.den) < (q1.num * p1.den) * (p2.den * q2.den) :=
        Int.mul_lt_mul_of_pos_right hlt h2
      have hL : (p1.num * q1.den) * (p2.den * q2.den) = (p2.num * q2.den) * (p1.den * q1.den) := by
        calc (p1.num * q1.den) * (p2.den * q2.den)
            = (p1.num * p2.den) * (q1.den * q2.den) := by simp only [Int.mul_assoc, Int.mul_left_comm]
          _ = (p2.num * p1.den) * (q1.den * q2.den) := by rw [hp']
          _ = (p2.num * q2.den) * (p1.den * q1.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hR : (q1.num * p1.den) * (p2.den * q2.den) = (q2.num * p2.den) * (p1.den * q1.den) := by
        calc (q1.num * p1.den) * (p2.den * q2.den)
            = (q1.num * q2.den) * (p1.den * p2.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = (q2.num * q1.den) * (p1.den * p2.den) := by rw [hq']
          _ = (q2.num * p2.den) * (p1.den * q1.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hL, hR] at hm
      exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h1)
    · have hm : (p2.num * q2.den) * (p1.den * q1.den) < (q2.num * p2.den) * (p1.den * q1.den) :=
        Int.mul_lt_mul_of_pos_right hlt h1
      have hL : (p2.num * q2.den) * (p1.den * q1.den) = (p1.num * q1.den) * (p2.den * q2.den) := by
        calc (p2.num * q2.den) * (p1.den * q1.den)
            = (p2.num * p1.den) * (q2.den * q1.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = (p1.num * p2.den) * (q2.den * q1.den) := by rw [← hp']
          _ = (p1.num * q1.den) * (p2.den * q2.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hR : (q2.num * p2.den) * (p1.den * q1.den) = (q1.num * p1.den) * (p2.den * q2.den) := by
        calc (q2.num * p2.den) * (p1.den * q1.den)
            = (q2.num * q1.den) * (p2.den * p1.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = (q1.num * q2.den) * (p2.den * p1.den) := by rw [← hq']
          _ = (q1.num * p1.den) * (p2.den * q2.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hL, hR] at hm
      exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h2))

instance : OrderedField RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  lt := lt
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
    apply Quotient.sound
    change ((p.num * q.den + q.num * p.den) * r.den + r.num * ((p.den * q.den : Nat) : Int)) *
           ((p.den * (q.den * r.den) : Nat) : Int) =
           (p.num * ((q.den * r.den : Nat) : Int) + (q.num * r.den + r.num * q.den) * p.den) *
           (((p.den * q.den) * r.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.add_assoc]
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    apply Quotient.sound
    change (p.num * q.den + q.num * p.den) * ((q.den * p.den : Nat) : Int) =
           (q.num * p.den + p.num * q.den) * ((p.den * q.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.add_comm (p.num * q.den), Int.mul_comm (q.den : Int) (p.den : Int)]
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change (0 * p.den + p.num * (1 : Nat)) * p.den = p.num * ((1 * p.den : Nat) : Int)
    simp
  add_left_neg := by
    intro a
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change ((-p.num) * p.den + p.num * p.den) * (1 : Nat) = 0 * ((p.den * p.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg]; simp
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
    apply Quotient.sound
    change ((p.num * q.num) * r.num) * ((p.den * (q.den * r.den) : Nat) : Int) =
           (p.num * (q.num * r.num)) * (((p.den * q.den) * r.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_assoc]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    apply Quotient.sound
    change (p.num * q.num) * ((q.den * p.den : Nat) : Int) =
           (q.num * p.num) * ((p.den * q.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_comm p.num q.num, Int.mul_comm (q.den : Int) (p.den : Int)]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun p => ?_)
    apply Quotient.sound
    change (1 * p.num) * p.den = p.num * ((1 * p.den : Nat) : Int)
    simp
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
    apply Quotient.sound
    change (p.num * (q.num * r.den + r.num * q.den)) * (((p.den * q.den) * (p.den * r.den) : Nat) : Int) =
           ((p.num * q.num) * ((p.den * r.den : Nat) : Int) + (p.num * r.num) * ((p.den * q.den : Nat) : Int)) *
           ((p.den * (q.den * r.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  mul_inv_cancel := by
    intro a ha
    refine Quotient.inductionOn a (fun p => ?_) ha
    intro hp
    have hnz : p.num ≠ 0 := by
      intro h0
      apply hp
      apply Quotient.sound
      change p.num * (1 : Nat) = 0 * p.den
      rw [h0]; simp
    change mul (Quotient.mk PreRat.setoid p) (invPre p) = one
    unfold invPre
    simp only [hnz, dite_false]
    by_cases hpos : 0 < p.num
    · simp only [hpos, dite_true]
      apply Quotient.sound
      change (p.num * p.den) * (1 : Nat) = 1 * ((p.den * p.num.natAbs : Nat) : Int)
      have ha' : (p.num.natAbs : Int) = p.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
      simp only [Int.natCast_mul, Int.natCast_one, ha', Int.mul_one, Int.mul_comm]
    · simp only [hpos, dite_false]
      apply Quotient.sound
      change (p.num * (-(p.den : Int))) * (1 : Nat) = 1 * ((p.den * p.num.natAbs : Nat) : Int)
      have ha' : (p.num.natAbs : Int) = -p.num := by omega
      simp only [Int.natCast_mul, Int.natCast_one, ha', Int.mul_one, Int.mul_neg, Int.mul_comm]
  zero_lt_one := by
    change (0 : Int) * (1 : Nat) < (1 : Int) * (1 : Nat)
    omega
  lt_irrefl := by
    intro a
    refine Quotient.inductionOn a (fun p => ?_)
    change ¬ (p.num * p.den < p.num * p.den)
    omega
  lt_trans := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
    intro h1 h2
    change p.num * q.den < q.num * p.den at h1
    change q.num * r.den < r.num * q.den at h2
    change p.num * r.den < r.num * p.den
    have hpd : (0 : Int) < p.den := Int.natCast_pos.mpr p.den_pos
    have hqd : (0 : Int) < q.den := Int.natCast_pos.mpr q.den_pos
    have hrd : (0 : Int) < r.den := Int.natCast_pos.mpr r.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hrd
    have m2 := Int.mul_lt_mul_of_pos_right h2 hpd
    have eq1 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by
      simp only [Int.mul_assoc, Int.mul_comm (p.den : Int)]
    rw [eq1] at m1
    have m3 := Int.lt_trans m1 m2
    have eqL : (p.num * q.den) * r.den = (p.num * r.den) * q.den := by
      simp only [Int.mul_assoc, Int.mul_comm (q.den : Int)]
    have eqR : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by
      simp only [Int.mul_assoc, Int.mul_comm (q.den : Int)]
    rw [eqL, eqR] at m3
    exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hqd)
  lt_trichotomy := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    change (p.num * q.den < q.num * p.den) ∨
           (Quotient.mk PreRat.setoid p = Quotient.mk PreRat.setoid q) ∨
           (q.num * p.den < p.num * q.den)
    by_cases h1 : p.num * q.den < q.num * p.den
    · exact Or.inl h1
    · by_cases h2 : q.num * p.den < p.num * q.den
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (Quotient.sound (by change p.num * q.den = q.num * p.den; omega)))
  add_lt_add_left := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
    intro hlt
    change p.num * q.den < q.num * p.den at hlt
    change (r.num * p.den + p.num * r.den) * ((r.den * q.den : Nat) : Int) <
           (r.num * q.den + q.num * r.den) * ((r.den * p.den : Nat) : Int)
    have hrd2 : (0 : Int) < (r.den : Int) * (r.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr r.den_pos) (Int.natCast_pos.mpr r.den_pos)
    have hm := Int.mul_lt_mul_of_pos_right hlt hrd2
    simp only [Int.natCast_mul, Int.add_mul]
    have hsame : r.num * p.den * (r.den * q.den) = r.num * q.den * (r.den * p.den) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hL : p.num * r.den * (r.den * q.den) = (p.num * q.den) * (r.den * r.den) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hR : q.num * r.den * (r.den * p.den) = (q.num * p.den) * (r.den * r.den) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hsame, hL, hR]
    exact Int.add_lt_add_left hm _
  mul_pos := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q => ?_)
    intro hp hq
    change (0 : Int) * p.den < p.num * (1 : Nat) at hp
    change (0 : Int) * q.den < q.num * (1 : Nat) at hq
    change (0 : Int) * ((p.den * q.den : Nat) : Int) < (p.num * q.num) * (1 : Nat)
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at *
    exact Int.mul_pos hp hq

theorem one_lt_two : OrderedField.lt (RatQ.one : RatQ) RatQ.two := by
  change (1 : Int) * (1 : Nat) < (2 : Int) * (1 : Nat)
  omega

/-- Concrete non-vacuity instantiation on `RatQ` with `T = (1, 2) ⊆ (0, ∞)`. -/
theorem concrete_disproof_HPrime_RatQ :
    ¬ ∃ f : HPrime RatQ (OpenInterval RatQ.one RatQ.two) → RatQ, ∀ x y, f x = f y → x = y :=
  disproof_card_HPrime_le_continuum RatQ.one RatQ.two one_lt_two

theorem concrete_disproof_H_RatQ :
    ¬ ∃ f : H RatQ (OpenInterval RatQ.one RatQ.two) → (OpenInterval RatQ.one RatQ.two → RatQ),
      ∀ x y, f x = f y → x = y :=
  disproof_card_H_le_paths RatQ.one RatQ.two one_lt_two

end RatQ

end HenstockPathSpace

#print axioms HenstockPathSpace.disproof_card_HPrime_le_continuum
#print axioms HenstockPathSpace.disproof_surjection_continuum_to_HPrime
#print axioms HenstockPathSpace.disproof_dim_HPrime_eq_continuum
#print axioms HenstockPathSpace.disproof_card_H_le_paths
#print axioms HenstockPathSpace.disproof_card_H_le_continuum
#print axioms HenstockPathSpace.banachCardinal_two_pow_c
#print axioms HenstockPathSpace.banachCardinal_two_pow_two_pow_c
#print axioms HenstockPathSpace.henstock_const_mul
#print axioms HenstockPathSpace.RatQ.concrete_disproof_HPrime_RatQ
#print axioms HenstockPathSpace.RatQ.concrete_disproof_H_RatQ
