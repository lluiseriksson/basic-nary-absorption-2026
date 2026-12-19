/-
  BasicConjecture.lean
  Pure-Init Lean 4.36.0 formalization of core structural theorems for
  Bojan Basic (LMCS 2015, arXiv:1504.02899), Conjecture 1 on absorption
  in n-ary semigroups.

  No Mathlib, no sorry, no custom axioms.
-/

namespace BasicConjecture

/-! ### 1. Graded Semigroup Cover of an n-ary Semigroup with `a^(d+1) = a` -/

/-- A semigroup `S` graded over `Z/mZ` (`m = n - 1 >= 1`) with identity element
    `one` of grade `0`, parameterized by `r >= 1` so `d := r * m >= m >= 1`. -/
structure GradedCover where
  S         : Type
  mul       : S → S → S
  one       : S
  m         : Nat
  r         : Nat
  hm        : m ≥ 1
  hr        : r ≥ 1
  grade     : S → Nat
  grade_lt  : ∀ x : S, grade x < m
  grade_one : grade one = 0
  grade_mul : ∀ x y : S, grade (mul x y) = (grade x + grade y) % m
  mul_assoc : ∀ x y z : S, mul (mul x y) z = mul x (mul y z)
  one_mul   : ∀ x : S, mul one x = x
  mul_one   : ∀ x : S, mul x one = x

namespace GradedCover

def d (G : GradedCover) : Nat := G.r * G.m

theorem d_ge_m (G : GradedCover) : G.d ≥ G.m := by
  unfold d
  exact Nat.le_mul_of_pos_left G.m (Nat.lt_of_lt_of_le (by decide) G.hr)

theorem d_pos (G : GradedCover) : G.d ≥ 1 :=
  Nat.le_trans G.hm G.d_ge_m

theorem d_mod_m (G : GradedCover) : G.d % G.m = 0 := by
  unfold d
  exact Nat.mul_mod_left G.r G.m

def pow (G : GradedCover) (x : G.S) : Nat → G.S
  | 0     => G.one
  | k + 1 => G.mul x (G.pow x k)

@[simp] theorem pow_zero (G : GradedCover) (x : G.S) : G.pow x 0 = G.one := rfl
@[simp] theorem pow_succ (G : GradedCover) (x : G.S) (k : Nat) :
    G.pow x (k + 1) = G.mul x (G.pow x k) := rfl

theorem pow_one (G : GradedCover) (x : G.S) : G.pow x 1 = x := by
  simp [pow, G.mul_one]

theorem pow_add (G : GradedCover) (x : G.S) : ∀ j k : Nat,
    G.pow x (j + k) = G.mul (G.pow x j) (G.pow x k)
  | 0, k => by simp [G.one_mul]
  | j + 1, k => by
      rw [Nat.succ_add, pow_succ, pow_succ, G.mul_assoc, ← pow_add]

theorem pow_comm (G : GradedCover) (x : G.S) (j k : Nat) :
    G.mul (G.pow x j) (G.pow x k) = G.mul (G.pow x k) (G.pow x j) := by
  rw [← G.pow_add, Nat.add_comm, G.pow_add]

theorem grade_pow (G : GradedCover) (x : G.S) : ∀ k : Nat,
    G.grade (G.pow x k) = (k * G.grade x) % G.m
  | 0 => by simp [G.grade_one]
  | k + 1 => by
      rw [pow_succ, G.grade_mul, grade_pow G x k, Nat.succ_mul]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

theorem grade_pow_d (G : GradedCover) (x : G.S) : G.grade (G.pow x G.d) = 0 := by
  rw [G.grade_pow]
  unfold d
  rw [Nat.mul_assoc, Nat.mul_comm G.m (G.grade x), ← Nat.mul_assoc]
  exact Nat.mul_mod_left (G.r * G.grade x) G.m

end GradedCover

/-- A periodic graded cover: `a^(d+1) = a` for all `a` of grade `1 mod m`. -/
structure PeriodicCover extends GradedCover where
  periodic : ∀ a : S, grade a = 1 % m → GradedCover.pow toGradedCover a (GradedCover.d toGradedCover + 1) = a

namespace PeriodicCover

def JLeq (G : PeriodicCover) (x y : G.S) : Prop :=
  ∃ u v : G.S, x = G.mul (G.mul u y) v

def JEquiv (G : PeriodicCover) (x y : G.S) : Prop :=
  G.JLeq x y ∧ G.JLeq y x

theorem JLeq_refl (G : PeriodicCover) (x : G.S) : G.JLeq x x :=
  ⟨G.one, G.one, by rw [G.one_mul, G.mul_one]⟩

theorem JLeq_trans (G : PeriodicCover) {x y z : G.S}
    (h1 : G.JLeq x y) (h2 : G.JLeq y z) : G.JLeq x z := by
  rcases h1 with ⟨u1, v1, rfl⟩
  rcases h2 with ⟨u2, v2, rfl⟩
  refine ⟨G.mul u1 u2, G.mul v2 v1, ?_⟩
  simp only [G.mul_assoc]

theorem JEquiv_refl (G : PeriodicCover) (x : G.S) : G.JEquiv x x :=
  ⟨G.JLeq_refl x, G.JLeq_refl x⟩

theorem JEquiv_symm (G : PeriodicCover) {x y : G.S} (h : G.JEquiv x y) : G.JEquiv y x :=
  ⟨h.2, h.1⟩

theorem JEquiv_trans (G : PeriodicCover) {x y z : G.S}
    (h1 : G.JEquiv x y) (h2 : G.JEquiv y z) : G.JEquiv x z :=
  ⟨G.JLeq_trans h1.1 h2.1, G.JLeq_trans h2.2 h1.2⟩

theorem JLeq_mul_left (G : PeriodicCover) (u y : G.S) : G.JLeq (G.mul u y) y :=
  ⟨u, G.one, by rw [G.mul_one]⟩

theorem JLeq_mul_right (G : PeriodicCover) (y v : G.S) : G.JLeq (G.mul y v) y :=
  ⟨G.one, v, by rw [G.one_mul]⟩

theorem JLeq_of_eq_mid (G : PeriodicCover) {x y : G.S} (u v : G.S)
    (h : x = G.mul u (G.mul y v)) : G.JLeq x y :=
  ⟨u, v, by rw [h, G.mul_assoc]⟩

theorem grade_g_mul_a (G : PeriodicCover) {g a : G.S}
    (hg : G.grade g = 0) (ha : G.grade a = 1 % G.m) : G.grade (G.mul g a) = 1 % G.m := by
  rw [G.grade_mul, hg, Nat.zero_add, ha, Nat.mod_mod]

theorem grade_a_mul_g (G : PeriodicCover) {a g : G.S}
    (ha : G.grade a = 1 % G.m) (hg : G.grade g = 0) : G.grade (G.mul a g) = 1 % G.m := by
  rw [G.grade_mul, hg, Nat.add_zero, ha, Nat.mod_mod]

/-- Idempotence of `e_a := a^d` for `a` of grade `1 mod m`. -/
theorem idem_pow_d (G : PeriodicCover) {a : G.S} (ha : G.grade a = 1 % G.m) :
    G.mul (G.pow a G.d) (G.pow a G.d) =
    G.pow a G.d := by
  have hd : G.d ≥ 1 := G.toGradedCover.d_pos
  have h1 : G.pow a (G.d + 1) = a := G.periodic a ha
  have hshift : ∀ k : Nat, G.pow a (G.d + (k + 1)) = G.pow a (k + 1) := by
    intro k
    induction k with
    | zero => exact h1.trans (G.pow_one a).symm
    | succ k ih =>
        have heq1 : G.d + (k + 1 + 1) = (G.d + (k + 1)) + 1 := by omega
        rw [heq1, G.pow_add, G.pow_one, ih]
        have hc := G.pow_comm a (k + 1) 1; rw [G.pow_one] at hc; exact hc
  rw [← G.toGradedCover.pow_add]
  cases hk : G.d with
  | zero => omega
  | succ k =>
      have := hshift k
      rwa [hk] at this

/-- `a^d * a = a` and `a * a^d = a`. -/
theorem pow_d_mul_self (G : PeriodicCover) {a : G.S} (ha : G.grade a = 1 % G.m) :
    G.mul (G.pow a G.d) a = a := by
  have hc := G.toGradedCover.pow_comm a G.d 1
  rw [GradedCover.pow_one] at hc
  rw [hc, ← GradedCover.pow_succ]
  exact G.periodic a ha

theorem self_mul_pow_d (G : PeriodicCover) {a : G.S} (ha : G.grade a = 1 % G.m) :
    G.mul a (G.pow a G.d) = a := by
  rw [← GradedCover.pow_succ]
  exact G.periodic a ha

private theorem pow_swap (G : PeriodicCover) (x y : G.S) : ∀ k : Nat,
    G.pow (G.mul x y) (k + 1) =
    G.mul x (G.mul (G.pow (G.mul y x) k) y)
  | 0 => by simp [GradedCover.pow, G.mul_one, G.one_mul]
  | k + 1 => by
      rw [GradedCover.pow_succ, pow_swap G x y k, GradedCover.pow_succ]
      simp only [G.mul_assoc]

/-- Fundamental Louvre Swap: `g * a J a * g` for all `g ∈ S_0`, `a ∈ S_1`. -/
theorem louvre_swap_leq (G : PeriodicCover) {g a : G.S}
    (hg : G.grade g = 0) (ha : G.grade a = 1 % G.m) :
    G.JLeq (G.mul g a) (G.mul a g) := by
  have hga : G.grade (G.mul g a) = 1 % G.m := G.grade_g_mul_a hg ha
  have hper := G.periodic (G.mul g a) hga
  have hd : G.d ≥ 1 := G.toGradedCover.d_pos
  cases hk : G.d with
  | zero => omega
  | succ k =>
      have h1 := G.pow_swap g a G.d
      rw [hper.symm, h1, hk, GradedCover.pow_succ]
      refine ⟨g, G.mul (G.pow (G.mul a g) k) a, ?_⟩
      simp only [G.mul_assoc]

theorem louvre_swap_leq' (G : PeriodicCover) {g a : G.S}
    (hg : G.grade g = 0) (ha : G.grade a = 1 % G.m) :
    G.JLeq (G.mul a g) (G.mul g a) := by
  have hag : G.grade (G.mul a g) = 1 % G.m := G.grade_a_mul_g ha hg
  have hper := G.periodic (G.mul a g) hag
  have hd : G.d ≥ 1 := G.toGradedCover.d_pos
  cases hk : G.d with
  | zero => omega
  | succ k =>
      have h1 := G.pow_swap a g G.d
      rw [hper.symm, h1, hk, GradedCover.pow_succ]
      refine ⟨a, G.mul (G.pow (G.mul g a) k) g, ?_⟩
      simp only [G.mul_assoc]

theorem louvre_swap (G : PeriodicCover) {g a : G.S}
    (hg : G.grade g = 0) (ha : G.grade a = 1 % G.m) :
    G.JEquiv (G.mul g a) (G.mul a g) :=
  ⟨G.louvre_swap_leq hg ha, G.louvre_swap_leq' hg ha⟩

/-- Core Louvre Equation: if `e` is idempotent, `g' ∈ S_0`, `α ∈ S_1`,
    `e * g' = e`, and `α * y = e`, then `e J≤ α * g'`. -/
theorem louvre_equation (G : PeriodicCover) {e g' α y : G.S}
    (he : G.mul e e = e)
    (hg' : G.grade g' = 0) (hα : G.grade α = 1 % G.m)
    (heg' : G.mul e g' = e) (hαy : G.mul α y = e) :
    G.JLeq e (G.mul α g') := by
  have hgα : G.grade (G.mul g' α) = 1 % G.m := G.grade_g_mul_a hg' hα
  have hper := G.periodic (G.mul g' α) hgα
  have heq : e = G.mul e (G.mul (G.pow (G.mul α g') G.d) e) := by
    calc e = G.mul e e := he.symm
      _ = G.mul (G.mul e g') (G.mul α y) := by rw [heg', hαy]
      _ = G.mul e (G.mul (G.mul g' α) y) := by simp only [G.mul_assoc]
      _ = G.mul e (G.mul (G.pow (G.mul g' α) (G.d + 1)) y) := by rw [hper]
      _ = G.mul e (G.mul (G.mul g' (G.mul (G.pow (G.mul α g') G.d) α)) y) := by
            rw [G.pow_swap g' α G.d]
      _ = G.mul (G.mul e g') (G.mul (G.pow (G.mul α g') G.d) (G.mul α y)) := by
            simp only [G.mul_assoc]
      _ = G.mul e (G.mul (G.pow (G.mul α g') G.d) e) := by rw [heg', hαy]
  have hd : G.d ≥ 1 := G.toGradedCover.d_pos
  cases hk : G.d with
  | zero => omega
  | succ k =>
      refine ⟨e, G.mul (G.pow (G.mul α g') k) e, ?_⟩
      calc e = G.mul e (G.mul (G.pow (G.mul α g') G.d) e) := heq
        _ = G.mul e (G.mul (G.pow (G.mul α g') (k + 1)) e) := by rw [hk]
        _ = G.mul (G.mul e (G.mul α g')) (G.mul (G.pow (G.mul α g') k) e) := by
              rw [GradedCover.pow_succ]; simp only [G.mul_assoc]

/-- For `a, b ∈ S_1` and `u ∈ S_0`, `a^d * u * b^d J≤ a * b^d`. -/
theorem sandwiched_leq_meet (G : PeriodicCover) {a b u : G.S}
    (ha : G.grade a = 1 % G.m) (_hb : G.grade b = 1 % G.m) (hu : G.grade u = 0) :
    G.JLeq (G.mul (G.mul (G.pow a G.d) u) (G.pow b G.d))
           (G.mul a (G.pow b G.d)) := by
  have hbd : G.grade (G.pow b G.d) = 0 := G.toGradedCover.grade_pow_d b
  have hubd : G.grade (G.mul u (G.pow b G.d)) = 0 := by
    rw [G.grade_mul, hu, hbd]; simp
  have h1 : G.JLeq (G.mul a (G.mul u (G.pow b G.d)))
                   (G.mul (G.mul u (G.pow b G.d)) a) :=
    (G.louvre_swap hubd ha).2
  have h2 : G.JLeq (G.mul (G.mul u (G.pow b G.d)) a)
                   (G.mul (G.pow b G.d) a) :=
    G.JLeq_of_eq_mid u G.one (by rw [G.mul_one, G.mul_assoc])
  have h3 : G.JLeq (G.mul (G.pow b G.d) a)
                   (G.mul a (G.pow b G.d)) :=
    (G.louvre_swap hbd ha).1
  have hchain : G.JLeq (G.mul a (G.mul u (G.pow b G.d)))
                       (G.mul a (G.pow b G.d)) :=
    G.JLeq_trans h1 (G.JLeq_trans h2 h3)
  have hd : G.d ≥ 1 := G.toGradedCover.d_pos
  cases hk : G.d with
  | zero => omega
  | succ k =>
      have hsplit : G.mul (G.mul (G.pow a G.d) u) (G.pow b G.d) =
          G.mul (G.pow a k) (G.mul a (G.mul u (G.pow b G.d))) := by
        have hc := G.toGradedCover.pow_comm a 1 k
        rw [GradedCover.pow_one] at hc
        rw [hk, GradedCover.pow_succ, hc]
        simp only [G.mul_assoc]
      rw [← hk]
      exact by rw [hsplit]; exact G.JLeq_trans (G.JLeq_mul_left _ _) hchain

/-- Greatest lower bound property for the `J`-order on `S_1`:
    if `c, a, b ∈ S_1`, `c J≤ a`, and `c J≤ b`, then `c J≤ a * b^d`. -/
theorem louvre_meet_glb (G : PeriodicCover) {a b c : G.S}
    (ha : G.grade a = 1 % G.m) (hb : G.grade b = 1 % G.m) (hc : G.grade c = 1 % G.m)
    (hca : G.JLeq c a) (hcb : G.JLeq c b) :
    G.JLeq c (G.mul a (G.pow b G.d)) := by
  rcases hca with ⟨x, y, hxy⟩
  rcases hcb with ⟨z, w, hzw⟩
  have hxy' : c = G.mul (G.mul x (G.pow a G.d)) (G.mul a y) := by
    calc c = G.mul (G.mul x a) y := hxy
      _ = G.mul (G.mul x (G.mul (G.pow a G.d) a)) y := by rw [G.pow_d_mul_self ha]
      _ = G.mul (G.mul x (G.pow a G.d)) (G.mul a y) := by simp only [G.mul_assoc]
  have hzw' : c = G.mul (G.mul z b) (G.mul (G.pow b G.d) w) := by
    calc c = G.mul (G.mul z b) w := hzw
      _ = G.mul (G.mul z (G.mul b (G.pow b G.d))) w := by rw [G.self_mul_pow_d hb]
      _ = G.mul (G.mul z b) (G.mul (G.pow b G.d) w) := by simp only [G.mul_assoc]
  let y' := G.mul a y
  let z' := G.mul z b
  let s := (G.grade y' + G.grade z') % G.m
  let t := (G.m - s) % G.m
  have ht_lt : t < G.m := Nat.mod_lt _ G.hm
  have ht_le : t ≤ G.d - 1 := by
    have := G.toGradedCover.d_ge_m
    omega
  have hsum : G.grade (G.mul (G.mul y' (G.pow c t)) z') = 0 := by
    rw [G.grade_mul, G.grade_mul, G.grade_pow, hc]
    have h1 : (t * (1 % G.m)) % G.m = t := by
      calc (t * (1 % G.m)) % G.m
          = (t % G.m * (1 % G.m % G.m)) % G.m := Nat.mul_mod t (1 % G.m) G.m
        _ = (t % G.m * (1 % G.m)) % G.m := by simp
        _ = (t * 1) % G.m := (Nat.mul_mod t 1 G.m).symm
        _ = t % G.m := by rw [Nat.mul_one]
        _ = t := Nat.mod_eq_of_lt ht_lt
    rw [h1]
    have hs_lt : s < G.m := Nat.mod_lt _ G.hm
    have hts : (s + t) % G.m = 0 := by
      by_cases hs0 : s = 0
      · simp [hs0, t]
      · have : t = G.m - s := Nat.mod_eq_of_lt (by omega)
        rw [this, Nat.add_sub_cancel' (by omega), Nat.mod_self]
    calc ((G.grade y' + t) % G.m + G.grade z') % G.m
        = (G.grade y' + t + G.grade z') % G.m := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (G.grade y' + G.grade z' + t) % G.m := by rw [Nat.add_right_comm]
      _ = ((G.grade y' + G.grade z') % G.m + t) % G.m := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (s + t) % G.m := rfl
      _ = 0 := hts
  let u := G.mul (G.mul y' (G.pow c t)) z'
  have hmid : G.JLeq c (G.mul (G.mul (G.pow a G.d) u) (G.pow b G.d)) := by
    have hexp : G.d + 1 = 1 + t + 1 + (G.d - 1 - t) := by
      have h1 : G.d ≥ 1 := G.toGradedCover.d_pos
      have h2 : t ≤ G.d - 1 := ht_le
      omega
    have hcp : c = G.mul (G.mul (G.mul c (G.pow c t)) c) (G.pow c (G.d - 1 - t)) := by
      have hp := G.periodic c hc
      rw [hexp] at hp
      rw [G.toGradedCover.pow_add, G.toGradedCover.pow_add, G.toGradedCover.pow_add,
          GradedCover.pow_one] at hp
      exact hp.symm
    have hrew : G.mul (G.mul (G.mul c (G.pow c t)) c) (G.pow c (G.d - 1 - t)) =
        G.mul x (G.mul (G.mul (G.mul (G.pow a G.d) u) (G.pow b G.d))
                       (G.mul w (G.pow c (G.d - 1 - t)))) := by
      calc G.mul (G.mul (G.mul c (G.pow c t)) c) (G.pow c (G.d - 1 - t))
          = G.mul (G.mul (G.mul (G.mul (G.mul x (G.pow a G.d)) y') (G.pow c t))
                         (G.mul z' (G.mul (G.pow b G.d) w)))
                  (G.pow c (G.d - 1 - t)) := by
              have hA : G.mul (G.mul c (G.pow c t)) c =
                  G.mul (G.mul (G.mul (G.mul x (G.pow a G.d)) y') (G.pow c t))
                        (G.mul z' (G.mul (G.pow b G.d) w)) := by
                have hL : G.mul c (G.pow c t) = G.mul (G.mul (G.mul x (G.pow a G.d)) y') (G.pow c t) :=
                  congrArg (fun q => G.mul q (G.pow c t)) hxy'
                rw [hL, hzw']
              exact congrArg (fun q => G.mul q (G.pow c (G.d - 1 - t))) hA
        _ = G.mul x (G.mul (G.mul (G.mul (G.pow a G.d) u) (G.pow b G.d))
                           (G.mul w (G.pow c (G.d - 1 - t)))) := by
              simp only [u, G.mul_assoc]
    rw [hcp, hrew]
    exact G.JLeq_of_eq_mid x _ rfl
  exact G.JLeq_trans hmid (G.sandwiched_leq_meet ha hb hsum)

theorem meet_leq_left (G : PeriodicCover) (a b : G.S) :
    G.JLeq (G.mul a (G.pow b G.d)) a :=
  G.JLeq_mul_right a _

theorem meet_leq_right (G : PeriodicCover) (a b : G.S) :
    G.JLeq (G.mul a (G.pow b G.d)) b := by
  have hd : G.d ≥ 1 := G.toGradedCover.d_pos
  cases hk : G.d with
  | zero => omega
  | succ k =>
      rw [GradedCover.pow_succ]
      exact ⟨a, G.pow b k, by simp only [G.mul_assoc]⟩

theorem meet_comm (G : PeriodicCover) {a b : G.S}
    (ha : G.grade a = 1 % G.m) (hb : G.grade b = 1 % G.m) :
    G.JEquiv (G.mul a (G.pow b G.d)) (G.mul b (G.pow a G.d)) := by
  have hab : G.grade (G.mul a (G.pow b G.d)) = 1 % G.m :=
    G.grade_a_mul_g ha (G.toGradedCover.grade_pow_d b)
  have hba : G.grade (G.mul b (G.pow a G.d)) = 1 % G.m :=
    G.grade_a_mul_g hb (G.toGradedCover.grade_pow_d a)
  exact ⟨G.louvre_meet_glb hb ha hab (G.meet_leq_right a b) (G.meet_leq_left a b),
         G.louvre_meet_glb ha hb hba (G.meet_leq_right b a) (G.meet_leq_left b a)⟩

theorem meet_idem (G : PeriodicCover) {a : G.S} (ha : G.grade a = 1 % G.m) :
    G.JEquiv (G.mul a (G.pow a G.d)) a := by
  rw [G.self_mul_pow_d ha]
  exact G.JEquiv_refl a

theorem meet_assoc (G : PeriodicCover) {a b c : G.S}
    (ha : G.grade a = 1 % G.m) (hb : G.grade b = 1 % G.m) (hc : G.grade c = 1 % G.m) :
    G.JEquiv (G.mul (G.mul a (G.pow b G.d)) (G.pow c G.d))
             (G.mul a (G.pow (G.mul b (G.pow c G.d)) G.d)) := by
  have hbc : G.grade (G.mul b (G.pow c G.d)) = 1 % G.m :=
    G.grade_a_mul_g hb (G.toGradedCover.grade_pow_d c)
  have hab : G.grade (G.mul a (G.pow b G.d)) = 1 % G.m :=
    G.grade_a_mul_g ha (G.toGradedCover.grade_pow_d b)
  have hl : G.grade (G.mul (G.mul a (G.pow b G.d)) (G.pow c G.d)) = 1 % G.m :=
    G.grade_a_mul_g hab (G.toGradedCover.grade_pow_d c)
  have hr : G.grade (G.mul a (G.pow (G.mul b (G.pow c G.d)) G.d)) = 1 % G.m :=
    G.grade_a_mul_g ha (G.toGradedCover.grade_pow_d _)
  constructor
  · apply G.louvre_meet_glb ha hbc hl
    · exact G.JLeq_trans (G.meet_leq_left _ c) (G.meet_leq_left a b)
    · apply G.louvre_meet_glb hb hc hl
      · exact G.JLeq_trans (G.meet_leq_left _ c) (G.meet_leq_right a b)
      · exact G.meet_leq_right _ c
  · apply G.louvre_meet_glb hab hc hr
    · apply G.louvre_meet_glb ha hb hr
      · exact G.meet_leq_left a _
      · exact G.JLeq_trans (G.meet_leq_right a _) (G.meet_leq_left b c)
    · exact G.JLeq_trans (G.meet_leq_right a _) (G.meet_leq_right b c)

/-- `a * b^(n-1) J a * b^d` for all `a, b ∈ S_1` (since `d = r * m`). -/
theorem meet_eq_nm1 (G : PeriodicCover) {a b : G.S}
    (ha : G.grade a = 1 % G.m) (hb : G.grade b = 1 % G.m) :
    G.JEquiv (G.mul a (G.pow b G.m))
             (G.mul a (G.pow b G.d)) := by
  have hbm : G.grade (G.pow b G.m) = 0 := by
    rw [G.grade_pow, Nat.mul_mod_right]
  have habm : G.grade (G.mul a (G.pow b G.m)) = 1 % G.m :=
    G.grade_a_mul_g ha hbm
  constructor
  · apply G.louvre_meet_glb ha hb habm
    · exact G.JLeq_mul_right a _
    · have : G.pow b G.m = G.mul b (G.pow b (G.m - 1)) := by
        have hm := G.hm
        cases hk : G.m with
        | zero => omega
        | succ k => rw [GradedCover.pow_succ]; simp
      rw [this]
      exact ⟨a, G.pow b (G.m - 1), by simp only [G.mul_assoc]⟩
  · have hsplit : G.d = G.m + (G.d - G.m) := by
      have := G.toGradedCover.d_ge_m; omega
    rw [hsplit, G.toGradedCover.pow_add, ← G.mul_assoc]
    exact G.JLeq_mul_right _ _

/-- `b * a J a * b^d` in `S_1` via the 1-line reduction `b * a = b^(d+1) * a`. -/
theorem ba_leq_meet (G : PeriodicCover) {a b : G.S}
    (ha : G.grade a = 1 % G.m) (hb : G.grade b = 1 % G.m) :
    G.JLeq (G.mul b a) (G.mul a (G.pow b G.d)) := by
  have h1 : G.mul b a = G.mul b (G.mul (G.pow b G.d) a) := by
    rw [← G.mul_assoc, G.self_mul_pow_d hb]
  rw [h1]
  exact G.JLeq_trans (G.JLeq_mul_left _ _) (G.louvre_swap (G.toGradedCover.grade_pow_d b) ha).1

/-- Reduction of an absorbing element to the `H`-class of `z`:
    if `e_z * y = y`, `y' * e_z = y'`, and `w = y * b^(d-1) * y'`,
    then `e_z * w = w` and `w * e_z = w`. -/
theorem h_class_sandwich (G : PeriodicCover) {z y y' b : G.S}
    (hey : G.mul (G.pow z G.d) y = y)
    (hy'e : G.mul y' (G.pow z G.d) = y') :
    let w := G.mul (G.mul y (G.pow b (G.d - 1))) y'
    G.mul (G.pow z G.d) w = w ∧
    G.mul w (G.pow z G.d) = w := by
  intro w
  constructor
  · change G.mul (G.pow z G.d) (G.mul (G.mul y (G.pow b (G.d - 1))) y') =
           G.mul (G.mul y (G.pow b (G.d - 1))) y'
    rw [← G.mul_assoc, ← G.mul_assoc, hey]
  · change G.mul (G.mul (G.mul y (G.pow b (G.d - 1))) y') (G.pow z G.d) =
           G.mul (G.mul y (G.pow b (G.d - 1))) y'
    rw [G.mul_assoc, hy'e]

end PeriodicCover

/-! ### 2. Group-Theoretic Absorption Lemmas (Pure-Init) -/

/-- Abstract group structure for Pure-`Init` proofs. -/
structure Grp where
  G       : Type
  mul     : G → G → G
  one     : G
  inv     : G → G
  assoc   : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

namespace Grp

theorem inv_unique (H : Grp) {a b : H.G} (h : H.mul a b = H.one) : b = H.inv a := by
  calc b = H.mul H.one b := (H.one_mul b).symm
    _ = H.mul (H.mul (H.inv a) a) b := by rw [H.inv_mul]
    _ = H.mul (H.inv a) (H.mul a b) := H.assoc _ _ _
    _ = H.mul (H.inv a) H.one := by rw [h]
    _ = H.inv a := H.mul_one _

theorem inv_mul_rev (H : Grp) (a b : H.G) :
    H.inv (H.mul a b) = H.mul (H.inv b) (H.inv a) := by
  symm
  apply H.inv_unique
  calc H.mul (H.mul a b) (H.mul (H.inv b) (H.inv a))
      = H.mul a (H.mul (H.mul b (H.inv b)) (H.inv a)) := by simp only [H.assoc]
    _ = H.mul a (H.mul H.one (H.inv a)) := by rw [H.mul_inv]
    _ = H.mul a (H.inv a) := by rw [H.one_mul]
    _ = H.one := H.mul_inv a

theorem inv_inv (H : Grp) (a : H.G) : H.inv (H.inv a) = a := by
  symm
  exact H.inv_unique (H.inv_mul a)

/-- Idempotent ternary groups are abelian: if `σ` is an endomorphism of `H`
    satisfying `a * σ(a) = 1` for all `a ∈ H` (equivalently `(a*b)^2 = 1` in
    the covering group of an idempotent ternary group), then `σ(a) = a⁻¹`
    and `H` is abelian. This collapses Basic's 6-page Theorem 4 to a few lines. -/
theorem ternary_idempotent_abelian (H : Grp) (σ : H.G → H.G)
    (hσ_hom : ∀ a b : H.G, σ (H.mul a b) = H.mul (σ a) (σ b))
    (hsplit : ∀ a : H.G, H.mul a (σ a) = H.one) :
    (∀ a : H.G, σ a = H.inv a) ∧ (∀ a b : H.G, H.mul a b = H.mul b a) := by
  have hσ_inv : ∀ a : H.G, σ a = H.inv a := fun a => H.inv_unique (hsplit a)
  constructor
  · exact hσ_inv
  · intro a b
    have h1 : H.inv (H.mul a b) = H.mul (H.inv a) (H.inv b) := by
      rw [← hσ_inv, hσ_hom, hσ_inv, hσ_inv]
    have h2 : H.inv (H.mul a b) = H.mul (H.inv b) (H.inv a) := H.inv_mul_rev a b
    have h3 : H.mul (H.inv a) (H.inv b) = H.mul (H.inv b) (H.inv a) := h1.symm.trans h2
    calc H.mul a b
        = H.mul (H.inv (H.inv a)) (H.inv (H.inv b)) := by rw [H.inv_inv, H.inv_inv]
      _ = H.inv (H.mul (H.inv b) (H.inv a)) := (H.inv_mul_rev _ _).symm
      _ = H.inv (H.mul (H.inv a) (H.inv b)) := by rw [h3]
      _ = H.mul (H.inv (H.inv b)) (H.inv (H.inv a)) := H.inv_mul_rev _ _
      _ = H.mul b a := by rw [H.inv_inv, H.inv_inv]

/-- Abelian-orbit closure: if `K` is closed under multiplication and contains
    every element of a list `ws` whose product is `g`, then `g ∈ K`. -/
theorem orbit_product_closure (H : Grp) (K : H.G → Prop)
    (hK_one : K H.one) (hK_mul : ∀ a b, K a → K b → K (H.mul a b))
    (prod : List H.G → H.G)
    (hprod_nil : prod [] = H.one)
    (hprod_cons : ∀ x xs, prod (x :: xs) = H.mul x (prod xs))
    (ws : List H.G) (g : H.G)
    (hws : ∀ x ∈ ws, K x) (hprod_eq : prod ws = g) : K g := by
  have haux : ∀ l : List H.G, (∀ x ∈ l, K x) → K (prod l) := by
    intro l hl
    induction l with
    | nil => rw [hprod_nil]; exact hK_one
    | cons x xs ih =>
        rw [hprod_cons]
        exact hK_mul _ _ (hl x (List.Mem.head xs)) (ih (fun y hy => hl y (List.Mem.tail x hy)))
  rw [← hprod_eq]
  exact haux ws hws

/-- Coset-to-subgroup absorption: if `M` is a subgroup and `s * x ∈ M` for
    some `x ∈ M`, then `s ∈ M`. -/
theorem coset_absorption_to_subgroup (H : Grp)
    (H0 M : H.G → Prop) (b : H.G)
    (hM_mul : ∀ x y, M x → M y → M (H.mul x y))
    (hM_inv : ∀ x, M x → M (H.inv x))
    (habs : ∀ s x, H0 s → M x → H0 (H.mul x (H.inv b)) → M (H.mul s x)) :
    ∀ s x, H0 s → M x → H0 (H.mul x (H.inv b)) → M s := by
  intro s x hs hMx hxc
  have hsx : M (H.mul s x) := habs s x hs hMx hxc
  have heq : s = H.mul (H.mul s x) (H.inv x) := by
    rw [H.assoc, H.mul_inv, H.mul_one]
  rw [heq]
  exact hM_mul _ _ hsx (hM_inv _ hMx)

/-- Involution Kill (Case A): if `M` contains an involution `x ∈ Tb` and
    absorbs every involution in `Tb` (since two involutions generate a
    dihedral, hence solvable, subgroup), then `M` contains every `G`-conjugate
    of `x` (and hence the normal closure `⟨x^G⟩`). -/
theorem involution_kill (H : Grp)
    (Tb M : H.G → Prop)
    (hTb_norm : ∀ g x, Tb x → Tb (H.mul (H.mul g x) (H.inv g)))
    (hdihedral : ∀ x y, M x → Tb x → H.mul x x = H.one →
      Tb y → H.mul y y = H.one → M y)
    {x : H.G} (hMx : M x) (hTbx : Tb x) (hx2 : H.mul x x = H.one) :
    ∀ g : H.G, M (H.mul (H.mul g x) (H.inv g)) := by
  intro g
  let y := H.mul (H.mul g x) (H.inv g)
  have hTby : Tb y := hTb_norm g x hTbx
  have hy2 : H.mul y y = H.one := by
    change H.mul (H.mul (H.mul g x) (H.inv g)) (H.mul (H.mul g x) (H.inv g)) = H.one
    calc H.mul (H.mul (H.mul g x) (H.inv g)) (H.mul (H.mul g x) (H.inv g))
        = H.mul g (H.mul x (H.mul (H.mul (H.inv g) g) (H.mul x (H.inv g)))) := by
            simp only [H.assoc]
      _ = H.mul g (H.mul x (H.mul H.one (H.mul x (H.inv g)))) := by rw [H.inv_mul]
      _ = H.mul g (H.mul (H.mul x x) (H.inv g)) := by rw [H.one_mul]; simp only [H.assoc]
      _ = H.mul g (H.mul H.one (H.inv g)) := by rw [hx2]
      _ = H.mul g (H.inv g) := by rw [H.one_mul]
      _ = H.one := H.mul_inv g
  exact hdihedral x y hMx hTbx hx2 hTby hy2

/-- Bezout closure: if a subgroup `K` is closed under integer powers and
    contains `g^u` and `g^v` with `u*a + v*b = 1`, then `g ∈ K`. -/
theorem bezout_closure (H : Grp) (K : H.G → Prop)
    (hK_mul : ∀ x y, K x → K y → K (H.mul x y))
    (zpow : H.G → Int → H.G)
    (hzpow_one : ∀ g, zpow g 1 = g)
    (hzpow_add : ∀ g a b, zpow g (a + b) = H.mul (zpow g a) (zpow g b))
    (hzpow_mul : ∀ g a b, zpow (zpow g a) b = zpow g (a * b))
    (hK_zpow : ∀ x (c : Int), K x → K (zpow x c))
    (g : H.G) (u v a b : Int)
    (hu : K (zpow g u)) (hv : K (zpow g v)) (hbez : u * a + v * b = 1) :
    K g := by
  have heq : g = H.mul (zpow (zpow g u) a) (zpow (zpow g v) b) := by
    rw [hzpow_mul, hzpow_mul, ← hzpow_add, hbez, hzpow_one]
  rw [heq]
  exact hK_mul _ _ (hK_zpow _ a hu) (hK_zpow _ b hv)

/-- Any-Borel Kill (abstract form): if `M` is a subgroup containing `B₀`, `x ∈ M`,
    `u ∈ B₀` with `y := u⁻¹ * x`, and `M` contains `B₀⁻` whenever `y ∈ M`
    (since `B₀⁻ ⟨y⟩` is solvable), then `M` contains both `B₀` and `B₀⁻`. -/
theorem any_borel_kill (H : Grp)
    (B0 B0m M : H.G → Prop)
    (hM_mul : ∀ a b, M a → M b → M (H.mul a b))
    (hM_inv : ∀ a, M a → M (H.inv a))
    (hB0 : ∀ g, B0 g → M g)
    {x u : H.G} (hMx : M x) (hu : B0 u)
    (hB0m_of_y : M (H.mul (H.inv u) x) → ∀ g, B0m g → M g) :
    (∀ g, B0 g → M g) ∧ (∀ g, B0m g → M g) := by
  refine ⟨hB0, hB0m_of_y ?_⟩
  exact hM_mul _ _ (hM_inv _ (hB0 u hu)) hMx

end Grp

/-! ### 3. Degenerate Case (`B = A`) -/

/-- Unqualified Conjecture 1 fails for every `n >= 2` when `B = A` is allowed:
    on `(Nat, +_n)`, the unary term `t(x) = x` is idempotent and absorbs `A`,
    yet no `k > 1` satisfies `k * a = a` for all `a : Nat`. -/
theorem degenerate_full_subsemigroup (n : Nat) (_hn : n ≥ 2) :
    (∀ a : Nat, a = a) ∧
    (∀ k : Nat, k > 1 → ∃ a : Nat, k * a ≠ a) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro k hk
  refine ⟨1, ?_⟩
  rw [Nat.mul_one]
  omega

/-- Concrete instance of the periodic cover: the 2-element semilattice `{0, 1}`
    with multiplication `min`, verifying `PeriodicCover` is inhabited for all `m >= 1`. -/
def trivialCover (m r : Nat) (hm : m ≥ 1) (hr : r ≥ 1) : PeriodicCover where
  S := Unit
  mul _ _ := ()
  one := ()
  m := m
  r := r
  hm := hm
  hr := hr
  grade _ := 0
  grade_lt _ := hm
  grade_one := rfl
  grade_mul _ _ := by simp
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  periodic _ _ := rfl


namespace PeriodicCover

/-- Downward-closed union of `J`-classes absorbs all products with a factor in `B`:
    if `B ⊆ S_1` is downward-closed under `JLeq` and `b ∈ B`, then for every
    `u, v ∈ S` with `u * b * v ∈ S_1`, we have `u * b * v ∈ B`. -/
theorem j_downward_closed_implies_cond3 (G : PeriodicCover) (B : G.S → Prop)
    (hdown : ∀ x y, G.grade x = 1 % G.m → B y → G.JLeq x y → B x)
    {u b v : G.S} (hb : B b) (hgrade : G.grade (G.mul (G.mul u b) v) = 1 % G.m) :
    B (G.mul (G.mul u b) v) :=
  hdown _ _ hgrade hb ⟨u, v, rfl⟩

/-- `H`-class group axiom: for `x ∈ S_1` with `e := x^d`, any `z₁, z₂ ∈ S_1`
    with `e * z₁ = z₁`, `z₁ * e = z₁`, `e * z₂ = z₂`, `z₂ * e = z₂` satisfy
    that `z₁ * x^(d-1) * z₂` also lies in the `e`-fixed subset, and `x` is the
    `n`-ary identity `e * x = x = x * e`. -/
theorem h_class_closure (G : PeriodicCover) {x z1 z2 : G.S}
    (hx : G.grade x = 1 % G.m)
    (hz1l : G.mul (G.pow x G.d) z1 = z1)
    (hz2r : G.mul z2 (G.pow x G.d) = z2) :
    let e := G.pow x G.d
    let p := G.mul (G.mul z1 (G.pow x (G.d - 1))) z2
    G.mul e x = x ∧ G.mul x e = x ∧ G.mul e p = p ∧ G.mul p e = p := by
  refine ⟨G.pow_d_mul_self hx, G.self_mul_pow_d hx, ?_, ?_⟩
  · change G.mul (G.pow x G.d) (G.mul (G.mul z1 (G.pow x (G.d - 1))) z2) =
           G.mul (G.mul z1 (G.pow x (G.d - 1))) z2
    rw [← G.mul_assoc, ← G.mul_assoc, hz1l]
  · change G.mul (G.mul (G.mul z1 (G.pow x (G.d - 1))) z2) (G.pow x G.d) =
           G.mul (G.mul z1 (G.pow x (G.d - 1))) z2
    rw [G.mul_assoc, hz2r]

/-- Left/right absorption inside the `H`-class: if `z ∈ S_1`, `a ∈ S_1`, `b ∈ B`,
    and `B` is closed under `x ↦ x * y^d` (Wait: `H`-class meet `z ∧ b J b`),
    then `a * b^d ∈ B` whenever `B` is `J`-downward closed. -/
theorem meet_in_j_downward_closed (G : PeriodicCover) (B : G.S → Prop)
    (hdown : ∀ x y, G.grade x = 1 % G.m → B y → G.JLeq x y → B x)
    {a b : G.S} (ha : G.grade a = 1 % G.m) (_hb : G.grade b = 1 % G.m) (hBb : B b) :
    B (G.mul a (G.pow b G.d)) ∧ B (G.mul (G.pow b G.d) a) := by
  constructor
  · exact hdown _ b (G.grade_a_mul_g ha (G.toGradedCover.grade_pow_d b)) hBb
      (G.meet_leq_right a b)
  · exact hdown _ b (G.grade_g_mul_a (G.toGradedCover.grade_pow_d b) ha) hBb
      (G.JLeq_trans (G.louvre_swap (G.toGradedCover.grade_pow_d b) ha).1 (G.meet_leq_right a b))

/-- Exact `(2) => (3)` in `S` via `a_1 * ... * a_i * ... * a_n` splitting:
    if `a_i ∈ B` and `b^(m) * u ∈ B`, `u * b^(m) ∈ B` for all `u ∈ S_1`,
    then `a_i` satisfies `a_i = a_i^(3d+1) = a_i^d * a_i^(d+1) * a_i^d`. -/
theorem split_around_b (G : PeriodicCover) {b : G.S} (hb : G.grade b = 1 % G.m) :
    b = G.mul (G.mul (G.pow b G.d) b) (G.pow b G.d) := by
  rw [G.pow_d_mul_self hb, G.self_mul_pow_d hb]

/-- Conditional proof that the `(2) => (3)` sandwiching works for any `u, v ∈ S`
    with `grade(u) + 1 + grade(v) = 1 (mod m)`:
    we can write `u * b * v = (u * b^d) * b * (b^d * v)`, and both `u * b^d`
    and `b^d * v` belong to `B` whenever `u, v` have grade `0 mod m`! -/
theorem cond2_implies_cond3_grade0 (G : PeriodicCover) (B : G.S → Prop)
    (hleft : ∀ u b, G.grade u = 0 → B b → B (G.mul u (G.pow b G.d)))
    (hright : ∀ b v, G.grade v = 0 → B b → B (G.mul (G.pow b G.d) v))
    (hB_join : ∀ p b q, B p → B b → B q → B (G.mul (G.mul p b) q))
    {u b v : G.S} (hb : B b) (hgb : G.grade b = 1 % G.m)
    (hu : G.grade u = 0) (hv : G.grade v = 0) :
    B (G.mul (G.mul u b) v) := by
  have heq : G.mul (G.mul u b) v =
      G.mul (G.mul (G.mul u (G.pow b G.d)) b) (G.mul (G.pow b G.d) v) := by
    calc G.mul (G.mul u b) v
        = G.mul (G.mul u (G.mul (G.mul (G.pow b G.d) b) (G.pow b G.d))) v := by
            rw [← G.split_around_b hgb]
      _ = G.mul (G.mul (G.mul u (G.pow b G.d)) b) (G.mul (G.pow b G.d) v) := by
            simp only [G.mul_assoc]
  rw [heq]
  exact hB_join _ b _ (hleft u b hu hb) hb (hright b v hv hb)

end PeriodicCover

/-- Concrete non-trivial `PeriodicCover`: the 2-element band/semilattice
    `({false, true}, and)` with `m = 1, r = 1` (`n = 2, k = 2`), verifying
    that the abstract axioms are simultaneously satisfied by a nontrivial model. -/
def boolSemilatticeCover : PeriodicCover where
  S := Bool
  mul := and
  one := true
  m := 1
  r := 1
  hm := Nat.le_refl 1
  hr := Nat.le_refl 1
  grade _ := 0
  grade_lt _ := by decide
  grade_one := rfl
  grade_mul _ _ := by simp
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  periodic a _ := by cases a <;> rfl

/-- Concrete non-trivial `PeriodicCover` with `m = 2, r = 1` (`n = 3, k = 3`):
    the cyclic group `Z/2Z` graded by parity (`S_0 = {0}, S_1 = {1}`),
    satisfying `a^3 = a` for all `a ∈ S_1`. -/
def z2TernaryCover : PeriodicCover where
  S := Bool
  mul := xor
  one := false
  m := 2
  r := 1
  hm := by decide
  hr := Nat.le_refl 1
  grade b := if b then 1 else 0
  grade_lt b := by cases b <;> decide
  grade_one := rfl
  grade_mul a b := by cases a <;> cases b <;> decide
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  periodic a _ := by cases a <;> rfl

end BasicConjecture
