import Std

/-!
A local obstruction in linear tripartite systems (Notes 02 and 03).
The four edge positions are fixed. Each column gives their labels in one
part. All three label types are arbitrary. No finite-size bound is used.
-/
namespace BES

structure Col (α : Type) where
  a : α
  b : α
  c : α
  d : α

variable {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Count a label only at its first occurrence. -/
def width (x : Col X) : Nat :=
  1 + (if x.b = x.a then 0 else 1)
    + (if x.c = x.a ∨ x.c = x.b then 0 else 1)
    + (if x.d = x.a ∨ x.d = x.b ∨ x.d = x.c then 0 else 1)

/-- The projection of the four positions to two parts is injective. -/
def Inj (x : Col X) (y : Col Y) : Prop :=
  (x.a = x.b → y.a ≠ y.b) ∧ (x.a = x.c → y.a ≠ y.c) ∧
  (x.a = x.d → y.a ≠ y.d) ∧ (x.b = x.c → y.b ≠ y.c) ∧
  (x.b = x.d → y.b ≠ y.d) ∧ (x.c = x.d → y.c ≠ y.d)

/-- A partition into two pairs with distinct labels. -/
def Pairs (x : Col X) : Prop :=
  (x.a = x.b ∧ x.c = x.d ∧ x.a ≠ x.c) ∨
  (x.a = x.c ∧ x.b = x.d ∧ x.a ≠ x.b) ∨
  (x.a = x.d ∧ x.b = x.c ∧ x.a ≠ x.b)

/-- The remaining coordinate repeats somewhere. -/
def RepeatLabel (x : Col X) : Prop :=
  x.a = x.b ∨ x.a = x.c ∨ x.a = x.d ∨ x.b = x.c ∨ x.b = x.d ∨ x.c = x.d

/-- Under injectivity the two pairings give a full 2 by 2 rectangle.
The repeated label in the first part necessarily lies on a diagonal. -/
def Rectangle (x : Col X) (y : Col Y) (z : Col Z) : Prop :=
  RepeatLabel x ∧ Pairs y ∧ Pairs z

section
-- Lean 4.19 labels grind experimental. The kernel checks the resulting terms.
set_option grind.warning false

omit [DecidableEq X] [DecidableEq Y] in
theorem inj_swap (x : Col X) (y : Col Y) (h : Inj x y) : Inj y x := by
  unfold Inj at *
  grind (splits := 24)

theorem width_pos (x : Col X) : 1 ≤ width x := by
  unfold width
  omega

theorem repeat_iff (x : Col X) : RepeatLabel x ↔ width x ≤ 3 := by
  unfold RepeatLabel width
  grind (splits := 24)

theorem two_of_pairs (x : Col X) (p : Pairs x) : width x = 2 := by
  unfold Pairs at p
  unfold width
  grind (splits := 24)

theorem if_constant (x : Col X) (y : Col Y) (h : Inj x y)
    (hx : width x = 1) : width y = 4 := by
  unfold width at hx
  have hn : ¬ RepeatLabel y := by
    unfold RepeatLabel
    unfold Inj at h
    grind (splits := 24)
  have hy : 3 < width y := Nat.lt_of_not_ge (mt (repeat_iff y).mpr hn)
  unfold width at *
  grind (splits := 24)

/-- A 3+1 split in one column forces three different labels in the other. -/
theorem pairs_of_two (x : Col X) (y : Col Y) (h : Inj x y)
    (hx : width x = 2) (hy : width y = 2) : Pairs x := by
  have noThree : ¬ ((x.a = x.b ∧ x.b = x.c) ∨ (x.a = x.b ∧ x.b = x.d) ∨
      (x.a = x.c ∧ x.c = x.d) ∨ (x.b = x.c ∧ x.c = x.d)) := by
    unfold Inj at h
    unfold width at hy
    grind (splits := 24)
  unfold Pairs
  unfold width at hx
  grind (splits := 24)

/- If the repeated root occupies positions a and b, the other
two entries of the rectangle are the two opposite crossings. -/
omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem diagonal (x : Col X) (y : Col Y) (z : Col Z)
    (hxy : Inj x y) (hyz : Inj y z) (hzx : Inj z x)
    (rect : Rectangle x y z) (hab : x.a = x.b) :
    (y.c = y.a ∧ z.c = z.b ∧ y.d = y.b ∧ z.d = z.a) ∨
    (y.c = y.b ∧ z.c = z.a ∧ y.d = y.a ∧ z.d = z.b) := by
  obtain ⟨_, py, pz⟩ := rect
  unfold Pairs at py pz
  unfold Inj at hxy hyz hzx
  grind (splits := 24)

end

theorem obstruction (x : Col X) (y : Col Y) (z : Col Z)
    (hxy : Inj x y) (hyz : Inj y z) (hzx : Inj z x) :
    width x + width y + width z ≤ 7 ↔
      Rectangle x y z ∨ Rectangle y z x ∨ Rectangle z x y := by
  have hyx := inj_swap x y hxy
  have hzy := inj_swap y z hyz
  have hxz := inj_swap z x hzx
  constructor
  · intro h
    have lx : 2 ≤ width x := by
      have := width_pos x
      by_cases t : width x = 1
      · have := if_constant x y hxy t
        have := if_constant x z hxz t
        omega
      · omega
    have ly : 2 ≤ width y := by
      have := width_pos y
      by_cases t : width y = 1
      · have := if_constant y x hyx t
        have := if_constant y z hyz t
        omega
      · omega
    have lz : 2 ≤ width z := by
      have := width_pos z
      by_cases t : width z = 1
      · have := if_constant z x hzx t
        have := if_constant z y hzy t
        omega
      · omega
    have shape : (width y = 2 ∧ width z = 2) ∨
        (width z = 2 ∧ width x = 2) ∨ (width x = 2 ∧ width y = 2) := by omega
    rcases shape with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨(repeat_iff x).mpr (by omega), pairs_of_two y z hyz a b,
        pairs_of_two z y hzy b a⟩
    · exact .inr (.inl ⟨(repeat_iff y).mpr (by omega), pairs_of_two z x hzx a b,
        pairs_of_two x z hxz b a⟩)
    · exact .inr (.inr ⟨(repeat_iff z).mpr (by omega), pairs_of_two x y hxy a b,
        pairs_of_two y x hyx b a⟩)
  · rintro (⟨r,p,q⟩ | ⟨r,p,q⟩ | ⟨r,p,q⟩) <;>
      have := (repeat_iff _).mp r <;>
      have := two_of_pairs _ p <;>
      have := two_of_pairs _ q <;> omega

/-- Eliminate the loose triangle count from the two double counts. -/
theorem crossing_budget (P U Z T B : Nat)
    (h : P = U + 3*T) (k : 4*P + Z = B + 3*T) :
    3*P + U + Z = B := by omega

/-- Clear denominators in Note 02 (5) after substituting the multiplicities. -/
theorem defect_count (dx dy dz fx fy fz p w : Nat)
    (hx : dx = 2*fx + 4*p) (hy : dy = 2*fy + 4*p)
    (hz : dz = 2*fz + 4*p) (hw : w = 4*p) :
    2*(dx+dy+dz) = 4*(fx+fy+fz+p) + 5*w := by omega

end BES
