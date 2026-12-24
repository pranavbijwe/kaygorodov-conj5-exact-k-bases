set_option autoImplicit false


namespace Conj5

class CommRing (K : Type) extends Add K, Mul K, Neg K, Zero K, One K, Sub K where
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + 0 = a
  zero_add : ∀ a : K, 0 + a = a
  add_left_neg : ∀ a : K, -a + a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * 1 = a
  one_mul : ∀ a : K, 1 * a = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : K, (a + b) * c = a * c + b * c
  sub_eq_add_neg : ∀ a b : K, a - b = a + -b
  zero_mul : ∀ a : K, 0 * a = 0
  mul_zero : ∀ a : K, a * 0 = 0
  zero_ne_one : (0 : K) ≠ 1

class IsDomain (K : Type) extends CommRing K where
  mul_eq_zero : ∀ {a b : K}, a * b = 0 → a = 0 ∨ b = 0

namespace CommRing
variable {K : Type} [CommRing K]


theorem add_right_comm (a b c : K) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add4 (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [← add_assoc (a + b) c d]
  rw [add_assoc a b c]
  rw [add_comm b c]
  rw [← add_assoc a c b]
  rw [add_assoc (a + c) b d]

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  have h1 : a + c + -c = b + c + -c := by rw [h]
  rw [add_assoc a c (-c), add_assoc b c (-c)] at h1
  have h2 : c + -c = 0 := by rw [add_comm]; exact add_left_neg c
  rw [h2, add_zero, add_zero] at h1
  exact h1

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  rw [add_comm a b, add_comm a c] at h
  exact add_right_cancel h

theorem eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : a = -b := by
  have h1 : a + b + -b = 0 + -b := by rw [h]
  rw [add_assoc a b (-b)] at h1
  have hb : b + -b = 0 := by rw [add_comm]; exact add_left_neg b
  rw [hb, add_zero, zero_add] at h1
  exact h1

theorem add_neg_cancel (a : K) : a + -a = 0 := by
  rw [add_comm]; exact add_left_neg a

theorem add_neg_one_mul (a : K) : a + (-1) * a = 0 := by
  have h1 : (1 : K) + (-1) = 0 := by
    rw [add_comm]; exact add_left_neg 1
  calc a + (-1) * a = 1 * a + (-1) * a := by rw [one_mul]
    _ = (1 + (-1)) * a := by rw [add_mul]
    _ = 0 * a := by rw [h1]
    _ = 0 := zero_mul a

theorem mul_neg_one (a : K) : (-1) * a = -a := by
  apply eq_neg_of_add_eq_zero
  rw [add_comm]
  exact add_neg_one_mul a

theorem neg_eq_neg_one_mul (a : K) : -a = (-1) * a := (mul_neg_one a).symm

end CommRing

instance : CommRing Int where
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  zero := 0
  one := 1
  sub := (· - ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  one_mul := Int.one_mul
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg (a := a) (b := b)
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  zero_ne_one := Int.zero_ne_one

instance : IsDomain Int where
  mul_eq_zero := fun h => Int.mul_eq_zero.mp h

instance : CommRing Rat where
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  zero := 0
  one := 1
  sub := (· - ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_zero := Rat.add_zero
  zero_add := Rat.zero_add
  add_left_neg := fun a => Rat.neg_add_cancel a
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  mul_one := Rat.mul_one
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  add_mul := Rat.add_mul
  sub_eq_add_neg := fun a b => Rat.sub_eq_add_neg a b
  zero_mul := Rat.zero_mul
  mul_zero := Rat.mul_zero
  zero_ne_one := by
    intro h
    have h' := congrArg Rat.num h
    simp at h'

instance : IsDomain Rat where
  mul_eq_zero := fun h => Rat.mul_eq_zero.mp h

-- sumFin
def sumFin {K : Type} [Add K] [Zero K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + sumFin n (fun i => f i.succ)

theorem sumFin_zero {K : Type} [CommRing K] (n : Nat) :
    sumFin n (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumFin]
      rw [ih]
      exact CommRing.zero_add 0

theorem sumFin_congr {K : Type} [CommRing K] {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumFin]
      rw [ih (fun i => h i.succ)]
      rw [h 0]


theorem sumFin_eq_zero_of_zero {K : Type} [CommRing K] {n : Nat} {f : Fin n → K}
    (h : ∀ i, f i = 0) : sumFin n f = 0 := by
  rw [sumFin_congr (g := fun _ : Fin n => (0 : K)) h]
  exact sumFin_zero n

theorem sumFin_add {K : Type} [CommRing K] (n : Nat) (f g : Fin n → K) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero =>
      simp only [sumFin]
      rw [CommRing.zero_add]
  | succ n ih =>
      simp only [sumFin]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      rw [CommRing.add4]

theorem sumFin_mul_left {K : Type} [CommRing K] (n : Nat) (a : K) (f : Fin n → K) :
    sumFin n (fun i => a * f i) = a * sumFin n f := by
  induction n with
  | zero =>
      simp only [sumFin]
      rw [CommRing.mul_zero]
  | succ n ih =>
      simp only [sumFin]
      rw [ih (fun i => f i.succ)]
      rw [← CommRing.mul_add]

theorem sumFin_mul_right {K : Type} [CommRing K] (n : Nat) (a : K) (f : Fin n → K) :
    sumFin n (fun i => f i * a) = sumFin n f * a := by
  induction n with
  | zero =>
      simp only [sumFin]
      rw [CommRing.zero_mul]
  | succ n ih =>
      simp only [sumFin]
      rw [ih (fun i => f i.succ)]
      rw [← CommRing.add_mul]

theorem sumFin_single {K : Type} [CommRing K] (n : Nat) (a0 : Fin n) (x : K) :
    sumFin n (fun i => if i = a0 then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 a0
  | succ n ih =>
      simp only [sumFin]
      cases a0 using Fin.cases with
      | zero =>
          rw [ite_eq_left rfl]
          have h0 : sumFin n (fun i : Fin n => if i.succ = (0 : Fin (n+1)) then x else 0) = 0 := by
            rw [sumFin_congr (g := fun _ : Fin n => (0 : K)) (fun i => by
              rw [ite_eq_right (Fin.succ_ne_zero i)])]
            exact sumFin_zero n
          rw [h0, CommRing.add_zero]
      | succ j =>
          have hne : (0 : Fin (n+1)) ≠ j.succ := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
          rw [ite_eq_right hne, CommRing.zero_add]
          rw [sumFin_congr (f := fun i : Fin n => if i.succ = j.succ then x else 0)
                (g := fun i : Fin n => if i = j then x else 0) (fun i => by
                  by_cases h : i = j
                  · subst h; simp
                  · have h' : i.succ ≠ j.succ := fun hs => h (Fin.succ_inj.mp hs)
                    simp [h, h'])]
          exact ih j

theorem sumFin_ite_eq_arg {K : Type} [CommRing K] {n : Nat} (a0 : Fin n) (f : Fin n → K) :
    sumFin n (fun i => if i = a0 then f i else 0) = f a0 := by
  have h : (fun i : Fin n => if i = a0 then f i else 0) =
      (fun i : Fin n => if i = a0 then f a0 else 0) := by
    funext i
    by_cases hi : i = a0
    · rw [hi]
    · simp [hi]
  rw [h]
  exact sumFin_single n a0 (f a0)


theorem sumFin_delta {K : Type} [CommRing K] {m : Nat} (i : Fin m) (f : Fin m → K) :
    sumFin m (fun j => (if j = i then 1 else 0) * f j) = f i := by
  rw [sumFin_congr (g := fun j => if j = i then f j else 0)]
  · exact sumFin_ite_eq_arg i f
  · intro j
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl]
      rw [ite_eq_left rfl]
      exact CommRing.one_mul (f j)
    · rw [ite_eq_right h, ite_eq_right h]
      exact CommRing.zero_mul (f j)

theorem sumFin_delta_right {K : Type} [CommRing K] {m : Nat} (i : Fin m) (g : Fin m → K) :
    sumFin m (fun j => g j * (if i = j then 1 else 0)) = g i := by
  rw [sumFin_congr (g := fun j => if j = i then g j else 0)]
  · exact sumFin_ite_eq_arg i g
  · intro j
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl]
      rw [ite_eq_left rfl]
      exact CommRing.mul_one (g j)
    · have hi : ¬ i = j := fun hh => h hh.symm
      rw [ite_eq_right h]
      rw [ite_eq_right hi]
      exact CommRing.mul_zero (g j)

/-! ## Extra commutative-ring helper lemmas -/

namespace CommRing
variable {K : Type} [CommRing K]

theorem neg_zero : -(0 : K) = 0 := by
  rw [← add_zero (-(0 : K))]
  exact add_left_neg 0

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem neg_neg (a : K) : -(-a) = a :=
  (eq_neg_of_add_eq_zero (add_neg_cancel a)).symm

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  rw [← mul_add]
  have h : -b + b = 0 := add_left_neg b
  rw [h, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm (-a) b, mul_neg, mul_comm a b]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, sub_eq_add_neg]

theorem add_sub_cancel_right (a b : K) : a + (b - a) = b := by
  rw [sub_eq_add_neg, ← add_assoc, add_comm a b, add_assoc, add_neg_cancel, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem sub_add_eq_add_sub (a b c : K) : (a - b) + c = a + (c - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc a (-b) c, add_comm (-b) c]

end CommRing

theorem IsDomain.eq_of_mul_eq_mul_left {K : Type} [IsDomain K] {a b c : K}
    (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by
    rw [CommRing.mul_sub, h, CommRing.sub_eq_add_neg, CommRing.add_neg_cancel]
  have h2 : b - c = 0 := by
    cases IsDomain.mul_eq_zero h1 with
    | inl h0 => exact absurd h0 ha
    | inr h0 => exact h0
  rw [CommRing.sub_eq_add_neg] at h2
  have hb : b = -(-c) := CommRing.eq_neg_of_add_eq_zero h2
  rw [CommRing.neg_neg] at hb
  exact hb

/-! ## The algebras I_m and A_m -/

def vecZero {K : Type} [CommRing K] (m : Nat) : Fin m → K := fun _ => 0

def vecE {K : Type} [CommRing K] {m : Nat} (i : Fin m) : Fin m → K :=
  fun j => if j = i then 1 else 0

def smulV {K : Type} [CommRing K] {m : Nat} (a : K) (v : Fin m → K) : Fin m → K :=
  fun i => a * v i

def imMul {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (x y : Fin m → K) : Fin m → K :=
  fun i => x i * sumFin m (fun j => c i j * y j)

abbrev AlgebraA (m : Nat) (K : Type) := K × (Fin m → K)

def amMul {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (p q : AlgebraA m K) : AlgebraA m K :=
  (p.1 * q.1, imMul c p.2 q.2)

def smulA {K : Type} [CommRing K] {m : Nat} (a : K) (p : AlgebraA m K) : AlgebraA m K :=
  (a * p.1, fun i => a * p.2 i)

def hElem {K : Type} [CommRing K] (m : Nat) : AlgebraA m K := (1, vecZero m)

def hPlus {K : Type} [CommRing K] {m : Nat} (r : Fin m) : AlgebraA m K := (1, vecE r)

def coordElem {K : Type} [CommRing K] {m : Nat} (j : Fin m) : AlgebraA m K := (0, vecE j)

/-! ## Product identities in I_m and A_m -/

theorem smulV_one {K : Type} [CommRing K] {m : Nat} (v : Fin m → K) :
    smulV (1 : K) v = v := by
  funext i
  exact CommRing.one_mul (v i)

theorem smulV_zero {K : Type} [CommRing K] {m : Nat} (v : Fin m → K) :
    smulV (0 : K) v = vecZero m := by
  funext i
  exact CommRing.zero_mul (v i)

theorem imMul_zero_left {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (y : Fin m → K) : imMul c (vecZero m) y = vecZero m := by
  funext i
  unfold imMul vecZero
  exact CommRing.zero_mul _

theorem imMul_zero_right {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (x : Fin m → K) : imMul c x (vecZero m) = vecZero m := by
  funext i
  unfold imMul vecZero
  have hsum : sumFin m (fun j => c i j * (0 : K)) = 0 := by
    rw [sumFin_congr (g := fun _ : Fin m => (0 : K)) (fun j => CommRing.mul_zero (c i j))]
    exact sumFin_zero m
  rw [hsum]
  exact CommRing.mul_zero (x i)

theorem imMul_e_e {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (a b : Fin m) : imMul c (vecE a) (vecE b) = smulV (c a b) (vecE a) := by
  funext i
  unfold imMul smulV
  have hsum : sumFin m (fun j => c i j * vecE b j) = c i b := by
    rw [sumFin_congr (g := fun j => c i j * (if b = j then 1 else 0))]
    · exact sumFin_delta_right b (fun j => c i j)
    · intro j
      unfold vecE
      by_cases h : j = b
      · rw [ite_eq_left h]
        rw [ite_eq_left h.symm]
      · have hb : ¬ b = j := fun hh => h hh.symm
        rw [ite_eq_right h]
        rw [ite_eq_right hb]
  rw [hsum]
  unfold vecE
  by_cases hi : i = a
  · subst hi
    rw [ite_eq_left rfl]
    rw [CommRing.one_mul, CommRing.mul_one]
  · rw [ite_eq_right hi]
    rw [CommRing.zero_mul, CommRing.mul_zero]

theorem smulA_one {K : Type} [CommRing K] {m : Nat} (p : AlgebraA m K) :
    smulA (1 : K) p = p := by
  cases p with
  | mk a x =>
    unfold smulA
    rw [CommRing.one_mul]
    congr 1
    funext i
    exact CommRing.one_mul (x i)

theorem smulA_zero {K : Type} [CommRing K] {m : Nat} (p : AlgebraA m K) :
    smulA (0 : K) p = (0, vecZero m) := by
  cases p with
  | mk a x =>
    unfold smulA
    rw [CommRing.zero_mul]
    congr 1
    funext i
    exact CommRing.zero_mul (x i)

theorem smulA_fst {K : Type} [CommRing K] {m : Nat} (a : K) (p : AlgebraA m K) :
    (smulA a p).1 = a * p.1 := rfl

theorem smulA_snd {K : Type} [CommRing K] {m : Nat} (a : K) (p : AlgebraA m K) (i : Fin m) :
    (smulA a p).2 i = a * p.2 i := rfl

theorem amMul_h_h {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K) :
    amMul c (hElem m) (hElem m) = hElem m := by
  unfold amMul hElem
  rw [CommRing.mul_one]
  rw [imMul_zero_left]

theorem amMul_h_coord_left {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (j : Fin m) : amMul c (hElem m) (coordElem j) = (0, vecZero m) := by
  unfold amMul hElem coordElem
  rw [CommRing.mul_zero]
  rw [imMul_zero_left]

theorem amMul_coord_h_left {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (j : Fin m) : amMul c (coordElem j) (hElem m) = (0, vecZero m) := by
  unfold amMul hElem coordElem
  rw [CommRing.zero_mul]
  rw [imMul_zero_right]

theorem amMul_hPlus_hPlus {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (r : Fin m) (hr : c r r = 1) :
    amMul c (hPlus r) (hPlus r) = hPlus r := by
  unfold amMul hPlus
  rw [CommRing.mul_one]
  rw [imMul_e_e c r r]
  rw [hr]
  rw [smulV_one]

theorem smulA_pair_coord {K : Type} [CommRing K] {m : Nat} (a : K) (j : Fin m) :
    smulA a (0, vecE j) = (0, smulV a (vecE j)) := by
  unfold smulA smulV
  rw [CommRing.mul_zero]

theorem amMul_hPlus_coord {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (r j : Fin m) :
    amMul c (hPlus r) (coordElem j) = smulA (c r j) (coordElem r) := by
  unfold amMul hPlus coordElem
  rw [CommRing.mul_zero]
  rw [imMul_e_e c r j]
  rw [smulA_pair_coord]

theorem amMul_coord_hPlus {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (j r : Fin m) :
    amMul c (coordElem j) (hPlus r) = smulA (c j r) (coordElem j) := by
  unfold amMul hPlus coordElem
  rw [CommRing.zero_mul]
  rw [imMul_e_e c j r]
  rw [smulA_pair_coord]

theorem amMul_coord_coord {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (i j : Fin m) :
    amMul c (coordElem i) (coordElem j) = smulA (c i j) (coordElem i) := by
  unfold amMul coordElem
  rw [CommRing.zero_mul]
  rw [imMul_e_e c i j]
  rw [smulA_pair_coord]

/-! ## Linear independence, multiplicative bases and projective classes -/

def basisFamily {K : Type} [CommRing K] {m : Nat} (z : Fin m → K) :
    Option (Fin m) → AlgebraA m K
  | none => (1, z)
  | some j => coordElem j

theorem basisFamily_none {K : Type} [CommRing K] {m : Nat} (z : Fin m → K) :
    basisFamily z none = (1, z) := rfl

theorem basisFamily_some {K : Type} [CommRing K] {m : Nat} (z : Fin m → K) (j : Fin m) :
    basisFamily z (some j) = coordElem j := rfl

def linCombB {K : Type} [CommRing K] {m : Nat}
    (b : Option (Fin m) → AlgebraA m K) (α : Option (Fin m) → K) : AlgebraA m K :=
  (α none * (b none).1 + sumFin m (fun j => α (some j) * (b (some j)).1),
   fun k => α none * (b none).2 k +
     sumFin m (fun j => α (some j) * (b (some j)).2 k))

theorem linCombB_basisFamily_fst {K : Type} [CommRing K] {m : Nat}
    (z : Fin m → K) (α : Option (Fin m) → K) :
    (linCombB (basisFamily z) α).1 = α none := by
  unfold linCombB
  simp only [basisFamily_none, basisFamily_some]
  rw [CommRing.mul_one]
  have h0 : sumFin m (fun j => α (some j) * (coordElem j).1) = 0 := by
    have hzero : ∀ j : Fin m, α (some j) * (coordElem j).1 = 0 := by
      intro j
      unfold coordElem
      exact CommRing.mul_zero (α (some j))
    rw [sumFin_congr (g := fun _ : Fin m => (0 : K)) hzero]
    exact sumFin_zero m
  rw [h0, CommRing.add_zero]

theorem linCombB_basisFamily_snd {K : Type} [CommRing K] {m : Nat}
    (z : Fin m → K) (α : Option (Fin m) → K) (k : Fin m) :
    (linCombB (basisFamily z) α).2 k = α none * z k +
      sumFin m (fun j => α (some j) * (if k = j then 1 else 0)) := by
  unfold linCombB
  simp only [basisFamily_none, basisFamily_some]
  rfl

theorem basisFamily_linIndep {K : Type} [CommRing K] {m : Nat}
    (z : Fin m → K) (α : Option (Fin m) → K)
    (h : linCombB (basisFamily z) α = (0, vecZero m)) :
    α none = 0 ∧ ∀ j, α (some j) = 0 := by
  have ht := congrArg Prod.fst h
  rw [linCombB_basisFamily_fst] at ht
  constructor
  · exact ht
  · intro k
    have hs := congrArg (fun p : AlgebraA m K => p.2 k) h
    rw [linCombB_basisFamily_snd] at hs
    rw [ht] at hs
    rw [CommRing.zero_mul, CommRing.zero_add] at hs
    rw [sumFin_delta_right k (fun j => α (some j))] at hs
    exact hs

def IsMultBasis {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (b : Option (Fin m) → AlgebraA m K) : Prop :=
  (∀ α : Option (Fin m) → K, linCombB b α = (0, vecZero m) →
      α none = 0 ∧ ∀ j, α (some j) = 0) ∧
  (∀ i j : Option (Fin m), ∃ k : Option (Fin m), ∃ lam : K,
      amMul c (b i) (b j) = smulA lam (b k))

theorem isMultBasis_B0 {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K) :
    IsMultBasis c (basisFamily (K := K) (vecZero m)) := by
  constructor
  · intro α h
    exact basisFamily_linIndep (vecZero m) α h
  · intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        refine ⟨none, 1, ?_⟩
        change amMul c (hElem m) (hElem m) = smulA 1 (hElem m)
        rw [amMul_h_h, smulA_one]
      | some j =>
        refine ⟨none, 0, ?_⟩
        change amMul c (hElem m) (coordElem j) = smulA 0 (hElem m)
        rw [amMul_h_coord_left, smulA_zero]
    | some i =>
      cases j with
      | none =>
        refine ⟨none, 0, ?_⟩
        change amMul c (coordElem i) (hElem m) = smulA 0 (hElem m)
        rw [amMul_coord_h_left, smulA_zero]
      | some j =>
        refine ⟨some i, c i j, ?_⟩
        change amMul c (coordElem i) (coordElem j) = smulA (c i j) (coordElem i)
        exact amMul_coord_coord c i j

theorem isMultBasis_Br {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (r : Fin m) (hr : c r r = 1) :
    IsMultBasis c (basisFamily (K := K) (vecE r)) := by
  constructor
  · intro α h
    exact basisFamily_linIndep (vecE r) α h
  · intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        refine ⟨none, 1, ?_⟩
        change amMul c (hPlus r) (hPlus r) = smulA 1 (hPlus r)
        rw [amMul_hPlus_hPlus c r hr, smulA_one]
      | some j =>
        refine ⟨some r, c r j, ?_⟩
        change amMul c (hPlus r) (coordElem j) = smulA (c r j) (coordElem r)
        exact amMul_hPlus_coord c r j
    | some i =>
      cases j with
      | none =>
        refine ⟨some i, c i r, ?_⟩
        change amMul c (coordElem i) (hPlus r) = smulA (c i r) (coordElem i)
        exact amMul_coord_hPlus c i r
      | some j =>
        refine ⟨some i, c i j, ?_⟩
        change amMul c (coordElem i) (coordElem j) = smulA (c i j) (coordElem i)
        exact amMul_coord_coord c i j

def SameLine {K : Type} [CommRing K] {m : Nat} (u v : AlgebraA m K) : Prop :=
  ∃ lam mu : K, lam ≠ 0 ∧ mu ≠ 0 ∧ smulA lam u = smulA mu v

def LineCovered {K : Type} [CommRing K] {m : Nat}
    (b1 b2 : Option (Fin m) → AlgebraA m K) : Prop :=
  ∀ i : Option (Fin m), ∃ j : Option (Fin m), ∃ lam : K,
    lam ≠ 0 ∧ b1 i = smulA lam (b2 j)

def BasesEquiv {K : Type} [CommRing K] {m : Nat}
    (b1 b2 : Option (Fin m) → AlgebraA m K) : Prop :=
  LineCovered b1 b2 ∧ LineCovered b2 b1

theorem vecE_self {K : Type} [CommRing K] {m : Nat} (i : Fin m) : vecE i i = (1 : K) := by
  unfold vecE
  rw [ite_eq_left rfl]

theorem vecE_of_ne {K : Type} [CommRing K] {m : Nat} {i j : Fin m} (h : i ≠ j) :
    vecE j i = (0 : K) := by
  unfold vecE
  rw [ite_eq_right h]

theorem not_BasesEquiv_B0_Br {K : Type} [CommRing K] {m : Nat}
    (r : Fin m) :
    ¬ BasesEquiv (basisFamily (K := K) (vecZero m)) (basisFamily (K := K) (vecE r)) := by
  intro h
  obtain ⟨h1, _⟩ := h
  obtain ⟨j, lam, hlam, heq⟩ := h1 none
  cases j with
  | none =>
    simp only [basisFamily_none] at heq
    have hf := congrArg Prod.fst heq
    change (1 : K) = (smulA lam (1, vecE r)).1 at hf
    rw [smulA_fst, CommRing.mul_one] at hf
    have hs := congrArg (fun p : AlgebraA m K => p.2 r) heq
    change (vecZero m) r = (smulA lam (1, vecE r)).2 r at hs
    rw [smulA_snd] at hs
    change (0 : K) = lam * vecE r r at hs
    rw [vecE_self, CommRing.mul_one] at hs
    exact hlam hs.symm
  | some t =>
    simp only [basisFamily_none, basisFamily_some] at heq
    have hf := congrArg Prod.fst heq
    change (1 : K) = (smulA lam (coordElem t)).1 at hf
    rw [smulA_fst] at hf
    change (1 : K) = lam * (0 : K) at hf
    rw [CommRing.mul_zero] at hf
    exact CommRing.zero_ne_one hf.symm

theorem not_BasesEquiv_Br_Bs {K : Type} [CommRing K] {m : Nat}
    (r s : Fin m) (hrs : r ≠ s) :
    ¬ BasesEquiv (basisFamily (K := K) (vecE r)) (basisFamily (K := K) (vecE s)) := by
  intro h
  obtain ⟨h1, _⟩ := h
  obtain ⟨j, lam, hlam, heq⟩ := h1 none
  cases j with
  | none =>
    simp only [basisFamily_none] at heq
    have hf := congrArg Prod.fst heq
    change (1 : K) = (smulA lam (1, vecE s)).1 at hf
    rw [smulA_fst, CommRing.mul_one] at hf
    have hs := congrArg (fun p : AlgebraA m K => p.2 r) heq
    change vecE r r = (smulA lam (1, vecE s)).2 r at hs
    rw [smulA_snd] at hs
    change vecE r r = lam * vecE s r at hs
    rw [vecE_self, vecE_of_ne hrs, CommRing.mul_zero] at hs
    exact CommRing.zero_ne_one hs.symm
  | some t =>
    simp only [basisFamily_none, basisFamily_some] at heq
    have hf := congrArg Prod.fst heq
    change (1 : K) = (smulA lam (coordElem t)).1 at hf
    rw [smulA_fst] at hf
    change (1 : K) = lam * (0 : K) at hf
    rw [CommRing.mul_zero] at hf
    exact CommRing.zero_ne_one hf.symm

/-! ## Matrix-vector action and the C = I + eps E_{kl} specialization -/

def mvMul {K : Type} [CommRing K] {m : Nat} (A : Fin m → Fin m → K) (v : Fin m → K) :
    Fin m → K :=
  fun i => sumFin m (fun j => A i j * v j)

def diagMul {K : Type} [CommRing K] {m : Nat} (u v : Fin m → K) : Fin m → K :=
  fun i => u i * v i

def matId {K : Type} [CommRing K] (m : Nat) : Fin m → Fin m → K :=
  fun i j => if i = j then 1 else 0

def matE {K : Type} [CommRing K] {m : Nat} (k l : Fin m) : Fin m → Fin m → K :=
  fun i j => if i = k ∧ j = l then 1 else 0

def matC {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K) :
    Fin m → Fin m → K :=
  fun i j => (if i = j then 1 else 0) + eps * (if i = k ∧ j = l then 1 else 0)

def matCinv {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K) :
    Fin m → Fin m → K :=
  fun i j => (if i = j then 1 else 0) - eps * (if i = k ∧ j = l then 1 else 0)

def matMul {K : Type} [CommRing K] {m : Nat} (A B : Fin m → Fin m → K) :
    Fin m → Fin m → K :=
  fun i j => sumFin m (fun t => A i t * B t j)

theorem sumFin_delta_left {K : Type} [CommRing K] {m : Nat} (i : Fin m) (f : Fin m → K) :
    sumFin m (fun j => (if i = j then 1 else 0) * f j) = f i := by
  rw [sumFin_congr (g := fun j => (if j = i then 1 else 0) * f j)]
  · exact sumFin_delta i f
  · intro j
    by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · have hi : ¬ i = j := fun hh => h hh.symm
      rw [ite_eq_right h, ite_eq_right hi]

theorem mvMul_matE {K : Type} [CommRing K] {m : Nat} (k l : Fin m)
    (v : Fin m → K) (i : Fin m) :
    mvMul (matE k l) v i = if i = k then v l else 0 := by
  unfold mvMul matE
  by_cases hik : i = k
  · have hcond : ∀ j : Fin m, (if i = k ∧ j = l then (1 : K) else 0) =
        (if j = l then 1 else 0) := by
      intro j
      by_cases hjl : j = l
      · have hc : i = k ∧ j = l := ⟨hik, hjl⟩
        rw [ite_eq_left hc, ite_eq_left hjl]
      · have hc : ¬ (i = k ∧ j = l) := fun h => hjl h.2
        rw [ite_eq_right hc, ite_eq_right hjl]
    have hcond2 : ∀ j : Fin m,
        (if i = k ∧ j = l then (1 : K) else 0) * v j =
        (if j = l then 1 else 0) * v j := by
      intro j
      rw [hcond j]
    rw [sumFin_congr (g := fun j => (if j = l then (1 : K) else 0) * v j) hcond2]
    rw [sumFin_delta l v]
    rw [ite_eq_left hik]
  · have hcond : ∀ j : Fin m, (if i = k ∧ j = l then (1 : K) else 0) = 0 := by
      intro j
      have hc : ¬ (i = k ∧ j = l) := fun h => hik h.1
      rw [ite_eq_right hc]
    have hzero : sumFin m (fun j => (if i = k ∧ j = l then (1 : K) else 0) * v j) = 0 := by
      have hp : ∀ j : Fin m, (if i = k ∧ j = l then (1 : K) else 0) * v j = 0 := by
        intro j
        rw [hcond j]
        exact CommRing.zero_mul (v j)
      rw [sumFin_congr (g := fun _ : Fin m => (0 : K)) hp]
      exact sumFin_zero m
    rw [hzero]
    rw [ite_eq_right hik]

theorem mvMul_matC {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    (v : Fin m → K) :
    mvMul (matC k l eps) v =
      fun i => v i + eps * (if i = k then v l else 0) := by
  funext i
  unfold mvMul matC
  have hpt : ∀ j : Fin m,
      ((if i = j then 1 else 0) + eps * (if i = k ∧ j = l then 1 else 0)) * v j =
      ((if i = j then 1 else 0) * v j) +
        eps * ((if i = k ∧ j = l then 1 else 0) * v j) := by
    intro j
    rw [CommRing.add_mul]
    rw [CommRing.mul_assoc]
  rw [sumFin_congr hpt]
  rw [sumFin_add]
  rw [sumFin_delta_left i v]
  rw [sumFin_mul_left]
  have hE : sumFin m (fun j => (if i = k ∧ j = l then (1 : K) else 0) * v j) =
      if i = k then v l else 0 := mvMul_matE k l v i
  rw [hE]

theorem matCinv_eq_matC_neg {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K) :
    matCinv k l eps = matC k l (-eps) := by
  funext i j
  unfold matCinv matC
  rw [CommRing.sub_eq_add_neg]
  rw [CommRing.neg_mul]

theorem mvMul_matCinv {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    (v : Fin m → K) :
    mvMul (matCinv k l eps) v =
      fun i => v i - eps * (if i = k then v l else 0) := by
  rw [matCinv_eq_matC_neg]
  rw [mvMul_matC k l (-eps) v]
  funext i
  rw [CommRing.sub_eq_add_neg]
  rw [CommRing.neg_mul]

theorem matCinv_of_not_k {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    {i : Fin m} (hik : i ≠ k) (j : Fin m) :
    matCinv k l eps i j = if i = j then 1 else 0 := by
  unfold matCinv
  have hcond : ¬ (i = k ∧ j = l) := fun hc => hik hc.1
  rw [ite_eq_right hcond]
  rw [CommRing.mul_zero]
  rw [CommRing.sub_zero]

theorem matCinv_l {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    (hkl : k ≠ l) (j : Fin m) :
    matCinv k l eps l j = if l = j then 1 else 0 := by
  unfold matCinv
  have hcond : ¬ (l = k ∧ j = l) := fun hc => hkl hc.1.symm
  rw [ite_eq_right hcond]
  rw [CommRing.mul_zero]
  rw [CommRing.sub_zero]

theorem matCinv_k_l {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    (hkl : k ≠ l) : matCinv k l eps k l = -eps := by
  unfold matCinv
  have hc : k = k ∧ l = l := ⟨rfl, rfl⟩
  rw [ite_eq_left hc]
  rw [ite_eq_right hkl]
  rw [CommRing.mul_one]
  rw [CommRing.zero_sub]

theorem matCinv_k_of_ne_l {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    {j : Fin m} (hjl : j ≠ l) :
    matCinv k l eps k j = if k = j then 1 else 0 := by
  unfold matCinv
  have hcond : ¬ (k = k ∧ j = l) := fun hc => hjl hc.2
  rw [ite_eq_right hcond]
  rw [CommRing.mul_zero]
  rw [CommRing.sub_zero]

theorem matC_mul_matCinv {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (hkl : k ≠ l)
    (eps : K) : matMul (matC k l eps) (matCinv k l eps) = matId m := by
  funext i j
  unfold matMul
  change mvMul (matC k l eps) (fun t => matCinv k l eps t j) i = matId m i j
  rw [mvMul_matC]
  change matCinv k l eps i j + eps * (if i = k then matCinv k l eps l j else 0) =
    matId m i j
  by_cases hik : i = k
  · rw [hik]
    change matCinv k l eps k j + eps * (if k = k then matCinv k l eps l j else 0) =
      (if k = j then 1 else 0)
    rw [ite_eq_left rfl]
    rw [matCinv_l k l eps hkl j]
    by_cases hjl : j = l
    · rw [hjl]
      rw [matCinv_k_l k l eps hkl]
      change -eps + eps * (if l = l then (1 : K) else 0) =
        (if k = l then (1 : K) else 0)
      rw [ite_eq_left rfl]
      rw [ite_eq_right hkl]
      rw [CommRing.mul_one]
      exact CommRing.add_left_neg eps
    · rw [matCinv_k_of_ne_l k l eps hjl]
      have hlj : ¬ l = j := fun h => hjl h.symm
      rw [ite_eq_right hlj]
      rw [CommRing.mul_zero]
      rw [CommRing.add_zero]
  · rw [ite_eq_right hik]
    rw [CommRing.mul_zero, CommRing.add_zero]
    rw [matCinv_of_not_k k l eps hik j]
    change (if i = j then (1 : K) else 0) = (if i = j then (1 : K) else 0)
    rfl

theorem mvMul_matCinv_at_ne_k {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    {i : Fin m} (hik : i ≠ k) (v : Fin m → K) :
    mvMul (matCinv k l eps) v i = v i := by
  rw [mvMul_matCinv]
  change v i - eps * (if i = k then v l else 0) = v i
  rw [ite_eq_right hik]
  rw [CommRing.mul_zero, CommRing.sub_zero]

theorem mvMul_matCinv_at_k {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    (v : Fin m → K) :
    mvMul (matCinv k l eps) v k = v k - eps * v l := by
  rw [mvMul_matCinv]
  change v k - eps * (if k = k then v l else 0) = v k - eps * v l
  rw [ite_eq_left rfl]

theorem mvMul_matC_at_l {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    (hkl : k ≠ l) (w : Fin m → K) :
    mvMul (matC k l eps) w l = w l := by
  rw [mvMul_matC]
  change w l + eps * (if l = k then w l else 0) = w l
  have hlk : ¬ l = k := fun h => hkl h.symm
  rw [ite_eq_right hlk]
  rw [CommRing.mul_zero, CommRing.add_zero]

theorem mvMul_matC_at_k {K : Type} [CommRing K] {m : Nat} (k l : Fin m) (eps : K)
    (w : Fin m → K) :
    mvMul (matC k l eps) w k = w k + eps * w l := by
  rw [mvMul_matC]
  change w k + eps * (if k = k then w l else 0) = w k + eps * w l
  rw [ite_eq_left rfl]

theorem perturbation_algebra {K : Type} [CommRing K] (A B C D e : K) :
    (A - e * C) * B + e * (C * D) = A * B + e * C * (D - B) := by
  rw [CommRing.sub_mul]
  rw [CommRing.mul_assoc e C B]
  rw [CommRing.sub_add_eq_add_sub]
  have h1 : e * (C * D) - e * (C * B) = e * (C * D - C * B) :=
    (CommRing.mul_sub e (C * D) (C * B)).symm
  rw [h1]
  rw [CommRing.mul_assoc e C (D - B)]
  rw [CommRing.mul_sub C D B]

theorem perturbation_coordinates {K : Type} [CommRing K] {m : Nat}
    (k l : Fin m) (hkl : k ≠ l) (eps : K) (zA zB : Fin m → K) :
    let u := mvMul (matCinv k l eps) zA
    let w := diagMul u zB
    mvMul (matC k l eps) w l = zA l * zB l ∧
    mvMul (matC k l eps) w k = zA k * zB k + eps * zA l * (zB l - zB k) := by
  intro u w
  have hu_l : u l = zA l :=
    mvMul_matCinv_at_ne_k k l eps (fun h => hkl h.symm) zA
  have hu_k : u k = zA k - eps * zA l := mvMul_matCinv_at_k k l eps zA
  constructor
  · rw [mvMul_matC_at_l k l eps hkl w]
    change u l * zB l = zA l * zB l
    rw [hu_l]
  · rw [mvMul_matC_at_k k l eps w]
    change u k * zB k + eps * (u l * zB l) =
      zA k * zB k + eps * zA l * (zB l - zB k)
    rw [hu_k, hu_l]
    exact perturbation_algebra (zA k) (zB k) (zA l) (zB l) eps

/-! ## Spanning, consolidated N >= m+1 theorem -/

theorem basisFamily_span {K : Type} [CommRing K] {m : Nat} (z : Fin m → K) (p : AlgebraA m K) :
    ∃ α : Option (Fin m) → K, linCombB (basisFamily z) α = p := by
  let α : Option (Fin m) → K := fun o =>
    match o with
    | none => p.1
    | some j => p.2 j - p.1 * z j
  refine ⟨α, ?_⟩
  apply Prod.ext
  · rw [linCombB_basisFamily_fst]
  · funext k
    rw [linCombB_basisFamily_snd]
    rw [sumFin_delta_right k (fun j => α (some j))]
    change p.1 * z k + (p.2 k - p.1 * z k) = p.2 k
    exact CommRing.add_sub_cancel_right (p.1 * z k) (p.2 k)

theorem family_mult_bases {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (hdiag : ∀ i : Fin m, c i i = 1) :
    IsMultBasis c (basisFamily (K := K) (vecZero m)) ∧
    (∀ r : Fin m, IsMultBasis c (basisFamily (K := K) (vecE r))) :=
  ⟨isMultBasis_B0 c, fun r => isMultBasis_Br c r (hdiag r)⟩

theorem family_bases_pairwise_inequivalent {K : Type} [CommRing K] {m : Nat}
    (r : Fin m) :
    ¬ BasesEquiv (basisFamily (K := K) (vecZero m)) (basisFamily (K := K) (vecE r)) :=
  not_BasesEquiv_B0_Br r

theorem family_r_bases_distinct {K : Type} [CommRing K] {m : Nat} (r s : Fin m) (hrs : r ≠ s) :
    ¬ BasesEquiv (basisFamily (K := K) (vecE r)) (basisFamily (K := K) (vecE s)) :=
  not_BasesEquiv_Br_Bs r s hrs

/-! ## Zero-divisor witness in I_m (justifying Repair 1) -/

def fin0 (n : Nat) : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩

def fin1 (n : Nat) : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩

theorem fin0_ne_fin1 (n : Nat) : fin0 n ≠ fin1 n := by
  intro h
  have hv := congrArg Fin.val h
  exact Nat.succ_ne_zero 0 hv.symm

def vsub {K : Type} [CommRing K] {m : Nat} (x y : Fin m → K) : Fin m → K :=
  fun i => x i - y i

def zeroDivWitness {K : Type} [CommRing K] (n : Nat)
    (c : Fin (n + 2) → Fin (n + 2) → K) : Fin (n + 2) → K :=
  vsub (smulV (c (fin0 n) (fin1 n)) (vecE (fin0 n))) (vecE (fin1 n))

theorem sumFin_bool_pair {K : Type} [CommRing K] {m : Nat} {a b : Fin m}
    (fa fb : K) :
    sumFin m (fun j => (if j = a then fa else 0) + (if j = b then fb else 0)) = fa + fb := by
  rw [sumFin_add]
  rw [sumFin_single m a fa]
  rw [sumFin_single m b fb]

theorem imMul_zero_divisor {K : Type} [CommRing K] (n : Nat)
    (c : Fin (n + 2) → Fin (n + 2) → K) (h00 : c (fin0 n) (fin0 n) = 1) :
    imMul c (vecE (fin0 n)) (zeroDivWitness n c) = vecZero (n + 2) := by
  funext k
  unfold imMul vecZero
  by_cases hk : k = fin0 n
  · rw [hk]
    rw [vecE_self]
    rw [CommRing.one_mul]
    have hpt : ∀ j : Fin (n + 2),
        c (fin0 n) j * zeroDivWitness n c j =
        (if j = fin0 n then c (fin0 n) (fin1 n) else 0) +
        (if j = fin1 n then -(c (fin0 n) (fin1 n)) else 0) := by
      intro j
      unfold zeroDivWitness vsub smulV vecE
      by_cases h0 : j = fin0 n
      · have h1 : ¬ j = fin1 n := fun hh => fin0_ne_fin1 n (h0.symm.trans hh)
        rw [h0]
        rw [h00]
        rw [ite_eq_left rfl]
        rw [ite_eq_right (fin0_ne_fin1 n)]
        rw [ite_eq_left rfl]
        rw [ite_eq_right (fin0_ne_fin1 n)]
        rw [CommRing.mul_one, CommRing.sub_zero, CommRing.one_mul, CommRing.add_zero]
      · by_cases h2 : j = fin1 n
        · have h10 : ¬ fin1 n = fin0 n := fun hh => fin0_ne_fin1 n hh.symm
          rw [h2]
          rw [ite_eq_right h10]
          rw [ite_eq_left rfl]
          rw [ite_eq_right h10]
          rw [ite_eq_left rfl]
          rw [CommRing.mul_zero, CommRing.zero_sub, CommRing.mul_neg, CommRing.mul_one]
          rw [CommRing.zero_add]
        · rw [ite_eq_right h0]
          rw [ite_eq_right h2]
          rw [ite_eq_right h0]
          rw [ite_eq_right h2]
          rw [CommRing.mul_zero, CommRing.sub_zero, CommRing.mul_zero, CommRing.add_zero]
    rw [sumFin_congr hpt]
    rw [sumFin_bool_pair (a := fin0 n) (b := fin1 n)]
    exact CommRing.add_neg_cancel (c (fin0 n) (fin1 n))
  · have hk0 : vecE (fin0 n) k = (0 : K) := vecE_of_ne hk
    rw [hk0]
    exact CommRing.zero_mul _

/-! ## Concrete k = 1 case (C) -/

def emptyC (K : Type) [CommRing K] : Fin 0 → Fin 0 → K := fun i => Fin.elim0 i

theorem k1_mult_basis {K : Type} [CommRing K] :
    IsMultBasis (emptyC K) (basisFamily (K := K) (vecZero 0)) :=
  isMultBasis_B0 (emptyC K)

theorem algebraA_zero_eq_smul_h {K : Type} [CommRing K] (p : AlgebraA 0 K) :
    p = smulA p.1 (hElem 0) := by
  cases p with
  | mk a x =>
    unfold smulA hElem vecZero
    rw [CommRing.mul_one]
    congr 1
    funext i
    exact Fin.elim0 i

/-! ## Concrete k = 2 case: A_{21}^{1,0} and its two multiplicative bases -/

def cK2 (K : Type) [CommRing K] : Fin 2 → Fin 2 → K :=
  fun i j => if i = 0 then 1 else if j = 1 then 1 else 0

theorem cK2_00 {K : Type} [CommRing K] : cK2 K (0 : Fin 2) (0 : Fin 2) = 1 := by
  unfold cK2
  rw [ite_eq_left rfl]

theorem cK2_01 {K : Type} [CommRing K] : cK2 K (0 : Fin 2) (1 : Fin 2) = 1 := by
  unfold cK2
  rw [ite_eq_left rfl]

theorem cK2_10 {K : Type} [CommRing K] : cK2 K (1 : Fin 2) (0 : Fin 2) = 0 := by
  unfold cK2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [ite_eq_right h10]
  rw [ite_eq_right h01]

theorem cK2_11 {K : Type} [CommRing K] : cK2 K (1 : Fin 2) (1 : Fin 2) = 1 := by
  unfold cK2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_right h10]
  rw [ite_eq_left rfl]

abbrev e0K2 (K : Type) [CommRing K] : Fin 2 → K := vecE (K := K) (0 : Fin 2)

abbrev e1K2 (K : Type) [CommRing K] : Fin 2 → K := vecE (K := K) (1 : Fin 2)

def vK2 (K : Type) [CommRing K] : Fin 2 → K := vsub (e0K2 K) (e1K2 K)

theorem imMul_K2_e00 {K : Type} [CommRing K] :
    imMul (cK2 K) (e0K2 K) (e0K2 K) = e0K2 K := by
  rw [imMul_e_e, cK2_00, smulV_one]

theorem imMul_K2_e01 {K : Type} [CommRing K] :
    imMul (cK2 K) (e0K2 K) (e1K2 K) = e0K2 K := by
  rw [imMul_e_e, cK2_01, smulV_one]

theorem imMul_K2_e10 {K : Type} [CommRing K] :
    imMul (cK2 K) (e1K2 K) (e0K2 K) = vecZero 2 := by
  rw [imMul_e_e, cK2_10, smulV_zero]

theorem imMul_K2_e11 {K : Type} [CommRing K] :
    imMul (cK2 K) (e1K2 K) (e1K2 K) = e1K2 K := by
  rw [imMul_e_e, cK2_11, smulV_one]

theorem sumFin_sub {K : Type} [CommRing K] {m : Nat} (f g : Fin m → K) :
    sumFin m (fun i => f i - g i) = sumFin m f - sumFin m g := by
  have hneg : sumFin m (fun i => -g i) = - sumFin m g := by
    rw [← CommRing.mul_neg_one (sumFin m g)]
    rw [← sumFin_mul_left m (-1 : K) g]
    apply sumFin_congr
    intro i
    exact (CommRing.mul_neg_one (g i)).symm
  rw [show (fun i => f i - g i) = (fun i => f i + -g i) by
    funext i; exact CommRing.sub_eq_add_neg (f i) (g i)]
  rw [sumFin_add, hneg, CommRing.sub_eq_add_neg]

theorem imMul_sub_left {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (x y z : Fin m → K) :
    imMul c (vsub x y) z = vsub (imMul c x z) (imMul c y z) := by
  funext i
  unfold imMul vsub
  exact CommRing.sub_mul (x i) (y i) (sumFin m (fun j => c i j * z j))

theorem imMul_sub_right {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (x y z : Fin m → K) :
    imMul c x (vsub y z) = vsub (imMul c x y) (imMul c x z) := by
  funext i
  unfold imMul vsub
  have hpt : ∀ j : Fin m, c i j * (y j - z j) = c i j * y j - c i j * z j := by
    intro j
    exact CommRing.mul_sub (c i j) (y j) (z j)
  rw [sumFin_congr hpt]
  rw [sumFin_sub]
  exact CommRing.mul_sub (x i) (sumFin m (fun j => c i j * y j))
    (sumFin m (fun j => c i j * z j))

theorem vsub_self {K : Type} [CommRing K] {m : Nat} (x : Fin m → K) :
    vsub x x = vecZero m := by
  funext i
  unfold vsub vecZero
  rw [CommRing.sub_eq_add_neg]
  exact CommRing.add_neg_cancel (x i)

theorem vsub_zero_left_smul {K : Type} [CommRing K] {m : Nat} (y : Fin m → K) :
    vsub (vecZero m) y = smulV (-1 : K) y := by
  funext i
  unfold vsub vecZero smulV
  rw [CommRing.zero_sub]
  exact (CommRing.mul_neg_one (y i)).symm

theorem vsub_zero_zero_sub {K : Type} [CommRing K] {m : Nat} (y : Fin m → K) :
    vsub (vecZero m) (vsub (vecZero m) y) = y := by
  funext i
  unfold vsub vecZero
  rw [CommRing.zero_sub]
  rw [CommRing.zero_sub]
  exact CommRing.neg_neg (y i)

theorem imMul_K2_v_v {K : Type} [CommRing K] :
    imMul (cK2 K) (vK2 K) (vK2 K) = e1K2 K := by
  unfold vK2
  rw [imMul_sub_left]
  rw [imMul_sub_right, imMul_sub_right]
  rw [imMul_K2_e00, imMul_K2_e01, imMul_K2_e10, imMul_K2_e11]
  rw [vsub_self]
  rw [vsub_zero_zero_sub]

theorem imMul_K2_v_e1 {K : Type} [CommRing K] :
    imMul (cK2 K) (vK2 K) (e1K2 K) = vK2 K := by
  unfold vK2
  rw [imMul_sub_left]
  rw [imMul_K2_e01, imMul_K2_e11]

theorem imMul_K2_e1_v {K : Type} [CommRing K] :
    imMul (cK2 K) (e1K2 K) (vK2 K) = smulV (-1 : K) (e1K2 K) := by
  unfold vK2
  rw [imMul_sub_right]
  rw [imMul_K2_e10, imMul_K2_e11]
  exact vsub_zero_left_smul (e1K2 K)

theorem vK2_zero {K : Type} [CommRing K] : vK2 K (0 : Fin 2) = 1 := by
  unfold vK2 vsub
  change (1 : K) - (0 : K) = 1
  exact CommRing.sub_zero 1

theorem vK2_one {K : Type} [CommRing K] : vK2 K (1 : Fin 2) = -1 := by
  unfold vK2 vsub
  change (0 : K) - (1 : K) = -1
  exact CommRing.zero_sub 1

def PairIndependent2 {K : Type} [CommRing K] (u v : Fin 2 → K) : Prop :=
  ∀ α β : K, (fun k => α * u k + β * v k) = vecZero 2 → α = 0 ∧ β = 0

theorem independent_e0_e1 {K : Type} [CommRing K] :
    PairIndependent2 (e0K2 K) (e1K2 K) := by
  intro α β h
  have h0 := congrArg (fun y : Fin 2 → K => y 0) h
  have h1 := congrArg (fun y : Fin 2 → K => y 1) h
  change α * e0K2 K 0 + β * e1K2 K 0 = (0 : K) at h0
  change α * e0K2 K 1 + β * e1K2 K 1 = (0 : K) at h1
  change α * (1 : K) + β * (0 : K) = 0 at h0
  change α * (0 : K) + β * (1 : K) = 0 at h1
  rw [CommRing.mul_one, CommRing.mul_zero, CommRing.add_zero] at h0
  rw [CommRing.mul_zero, CommRing.zero_add, CommRing.mul_one] at h1
  exact ⟨h0, h1⟩

theorem independent_v_e1 {K : Type} [CommRing K] :
    PairIndependent2 (vK2 K) (e1K2 K) := by
  intro α β h
  have h0 := congrArg (fun y : Fin 2 → K => y 0) h
  have h1 := congrArg (fun y : Fin 2 → K => y 1) h
  change α * vK2 K 0 + β * e1K2 K 0 = (0 : K) at h0
  change α * vK2 K 1 + β * e1K2 K 1 = (0 : K) at h1
  change α * vK2 K 0 + β * (0 : K) = 0 at h0
  change α * vK2 K 1 + β * (1 : K) = 0 at h1
  rw [CommRing.mul_zero, CommRing.add_zero, vK2_zero, CommRing.mul_one] at h0
  rw [vK2_one, CommRing.mul_one] at h1
  rw [h0, CommRing.zero_mul, CommRing.zero_add] at h1
  exact ⟨h0, h1⟩

/-! ## Concrete inhabiting examples -/

example : CommRing Rat := inferInstance

example : CommRing Int := inferInstance

example : IsDomain Rat := inferInstance

example : IsDomain Int := inferInstance

example : IsMultBasis (emptyC Rat) (basisFamily (K := Rat) (vecZero 0)) :=
  k1_mult_basis

example : IsMultBasis (cK2 Rat) (basisFamily (K := Rat) (vecZero 2)) :=
  isMultBasis_B0 (cK2 Rat)

example : IsMultBasis (cK2 Rat) (basisFamily (K := Rat) (vecE (0 : Fin 2))) :=
  isMultBasis_Br (cK2 Rat) 0 cK2_00

example : PairIndependent2 (K := Rat) (e0K2 Rat) (e1K2 Rat) :=
  independent_e0_e1

example : PairIndependent2 (K := Rat) (vK2 Rat) (e1K2 Rat) :=
  independent_v_e1

theorem explicit_bases_card {K : Type} [CommRing K] {m : Nat} (c : Fin m → Fin m → K)
    (hdiag : ∀ i : Fin m, c i i = 1) :
    IsMultBasis c (basisFamily (K := K) (vecZero m)) ∧
    (∀ r : Fin m, IsMultBasis c (basisFamily (K := K) (vecE r))) ∧
    (∀ r : Fin m, ¬ BasesEquiv (basisFamily (K := K) (vecZero m))
      (basisFamily (K := K) (vecE r))) ∧
    (∀ r s : Fin m, r ≠ s →
      ¬ BasesEquiv (basisFamily (K := K) (vecE r)) (basisFamily (K := K) (vecE s))) :=
  ⟨isMultBasis_B0 c,
   fun r => isMultBasis_Br c r (hdiag r),
   fun r => not_BasesEquiv_B0_Br r,
   fun r s hrs => not_BasesEquiv_Br_Bs r s hrs⟩

end Conj5
