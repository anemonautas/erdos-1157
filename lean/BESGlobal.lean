import BES

/-!
Global form of the crossing criterion (Notes 01–03).

A tripartite system is a predicate `H : X → Y → Z → Prop`; no finiteness is
needed for the criterion. Four triples are encoded by three columns, reusing
`Col`, `width`, `Inj`, `Rectangle` and `obstruction` from `BES`.
-/
namespace BES

variable {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

section Defs
variable (H : X → Y → Z → Prop)

/-- Two triples of `H` that agree in two coordinates are equal. -/
def Linear : Prop :=
  ∀ x x' y y' z z', H x y z → H x' y' z' →
    ((x = x' ∧ y = y') ∨ (y = y' ∧ z = z') ∨ (z = z' ∧ x = x')) →
      x = x' ∧ y = y' ∧ z = z'

/-- The four triples encoded by the columns lie in `H`. -/
def InH (x : Col X) (y : Col Y) (z : Col Z) : Prop :=
  H x.a y.a z.a ∧ H x.b y.b z.b ∧ H x.c y.c z.c ∧ H x.d y.d z.d

/-- Two positions carry the same triple. -/
def Same (x : Col X) (y : Col Y) (z : Col Z) : Prop :=
  (x.a = x.b ∧ y.a = y.b ∧ z.a = z.b) ∨ (x.a = x.c ∧ y.a = y.c ∧ z.a = z.c) ∨
  (x.a = x.d ∧ y.a = y.d ∧ z.a = z.d) ∨ (x.b = x.c ∧ y.b = y.c ∧ z.b = z.c) ∨
  (x.b = x.d ∧ y.b = y.d ∧ z.b = z.d) ∨ (x.c = x.d ∧ y.c = y.d ∧ z.c = z.d)

/-- Four distinct triples cover at least eight vertices. -/
def Admissible : Prop :=
  ∀ (x : Col X) (y : Col Y) (z : Col Z), InH H x y z → ¬ Same x y z →
    8 ≤ width x + width y + width z

/-- Crossing criterion at roots in `X`: two distinct edges of a link do not
have both crossings in the shadow. -/
def CrossX : Prop :=
  ∀ x y₁ z₁ y₂ z₂, H x y₁ z₁ → H x y₂ z₂ → (y₁ ≠ y₂ ∨ z₁ ≠ z₂) →
    ¬ ((∃ u, H u y₁ z₂) ∧ (∃ v, H v y₂ z₁))

/-- Crossing criterion at roots in `Y`. -/
def CrossY : Prop :=
  ∀ y x₁ z₁ x₂ z₂, H x₁ y z₁ → H x₂ y z₂ → (x₁ ≠ x₂ ∨ z₁ ≠ z₂) →
    ¬ ((∃ w, H x₁ w z₂) ∧ (∃ w, H x₂ w z₁))

/-- Crossing criterion at roots in `Z`. -/
def CrossZ : Prop :=
  ∀ z x₁ y₁ x₂ y₂, H x₁ y₁ z → H x₂ y₂ z → (x₁ ≠ x₂ ∨ y₁ ≠ y₂) →
    ¬ ((∃ w, H x₁ y₂ w) ∧ (∃ w, H x₂ y₁ w))

end Defs

variable {H : X → Y → Z → Prop}

section
set_option grind.warning false

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
/-- Linearity turns four distinct triples into the hypotheses of `obstruction`. -/
theorem inj_of_linear (hL : Linear H) (x : Col X) (y : Col Y) (z : Col Z)
    (hin : InH H x y z) (hs : ¬ Same x y z) :
    Inj x y ∧ Inj y z ∧ Inj z x := by
  obtain ⟨ha, hb, hc, hd⟩ := hin
  have lab := hL _ _ _ _ _ _ ha hb
  have lac := hL _ _ _ _ _ _ ha hc
  have lad := hL _ _ _ _ _ _ ha hd
  have lbc := hL _ _ _ _ _ _ hb hc
  have lbd := hL _ _ _ _ _ _ hb hd
  have lcd := hL _ _ _ _ _ _ hc hd
  unfold Same at hs
  unfold Inj
  grind (splits := 32)

/-! ### Forward direction: two occupied crossings give a forbidden quadruple. -/

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
/-- Two distinct edges of the same link differ in both coordinates. -/
theorem link_distinct (hL : Linear H) {x : X} {y₁ y₂ : Y} {z₁ z₂ : Z}
    (h₁ : H x y₁ z₁) (h₂ : H x y₂ z₂) (hne : y₁ ≠ y₂ ∨ z₁ ≠ z₂) :
    y₁ ≠ y₂ ∧ z₁ ≠ z₂ := by
  have := hL _ _ _ _ _ _ h₁ h₂
  grind

theorem crossX_of_admissible (hL : Linear H) (hA : Admissible H) : CrossX H := by
  intro x y₁ z₁ y₂ z₂ h₁ h₂ hne ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  obtain ⟨hy, hz⟩ := link_distinct hL h₁ h₂ hne
  have key := hA ⟨x, x, u, v⟩ ⟨y₁, y₂, y₁, y₂⟩ ⟨z₁, z₂, z₂, z₁⟩
    ⟨h₁, h₂, hu, hv⟩ (by unfold Same; grind)
  have wx : width (⟨x, x, u, v⟩ : Col X) ≤ 3 :=
    (repeat_iff _).mp (by unfold RepeatLabel; exact .inl rfl)
  have wy := two_of_pairs (⟨y₁, y₂, y₁, y₂⟩ : Col Y)
    (by unfold Pairs; exact .inr (.inl ⟨rfl, rfl, hy⟩))
  have wz := two_of_pairs (⟨z₁, z₂, z₂, z₁⟩ : Col Z)
    (by unfold Pairs; exact .inr (.inr ⟨rfl, rfl, hz⟩))
  omega

theorem crossY_of_admissible (hL : Linear H) (hA : Admissible H) : CrossY H := by
  intro y x₁ z₁ x₂ z₂ h₁ h₂ hne ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
  have l := hL _ _ _ _ _ _ h₁ h₂
  have hx : x₁ ≠ x₂ := by grind
  have hz : z₁ ≠ z₂ := by grind
  have key := hA ⟨x₁, x₂, x₁, x₂⟩ ⟨y, y, w, w'⟩ ⟨z₁, z₂, z₂, z₁⟩
    ⟨h₁, h₂, hw, hw'⟩ (by unfold Same; grind)
  have wy : width (⟨y, y, w, w'⟩ : Col Y) ≤ 3 :=
    (repeat_iff _).mp (by unfold RepeatLabel; exact .inl rfl)
  have wx := two_of_pairs (⟨x₁, x₂, x₁, x₂⟩ : Col X)
    (by unfold Pairs; exact .inr (.inl ⟨rfl, rfl, hx⟩))
  have wz := two_of_pairs (⟨z₁, z₂, z₂, z₁⟩ : Col Z)
    (by unfold Pairs; exact .inr (.inr ⟨rfl, rfl, hz⟩))
  omega

theorem crossZ_of_admissible (hL : Linear H) (hA : Admissible H) : CrossZ H := by
  intro z x₁ y₁ x₂ y₂ h₁ h₂ hne ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
  have l := hL _ _ _ _ _ _ h₁ h₂
  have hx : x₁ ≠ x₂ := by grind
  have hy : y₁ ≠ y₂ := by grind
  have key := hA ⟨x₁, x₂, x₁, x₂⟩ ⟨y₁, y₂, y₂, y₁⟩ ⟨z, z, w, w'⟩
    ⟨h₁, h₂, hw, hw'⟩ (by unfold Same; grind)
  have wz : width (⟨z, z, w, w'⟩ : Col Z) ≤ 3 :=
    (repeat_iff _).mp (by unfold RepeatLabel; exact .inl rfl)
  have wx := two_of_pairs (⟨x₁, x₂, x₁, x₂⟩ : Col X)
    (by unfold Pairs; exact .inr (.inl ⟨rfl, rfl, hx⟩))
  have wy := two_of_pairs (⟨y₁, y₂, y₂, y₁⟩ : Col Y)
    (by unfold Pairs; exact .inr (.inr ⟨rfl, rfl, hy⟩))
  omega

/-! ### Backward direction: a rectangle violates the criterion at its root. -/

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem not_crossX_of_rect (hL : Linear H) (x : Col X) (y : Col Y) (z : Col Z)
    (hin : InH H x y z) (hs : ¬ Same x y z) (hr : Rectangle x y z) :
    ¬ CrossX H := by
  intro hC
  have hCC : ∀ x x' y₁ z₁ y₂ z₂ u v, x = x' → H x y₁ z₁ → H x' y₂ z₂ →
      y₁ ≠ y₂ → H u y₁ z₂ → H v y₂ z₁ → False := by
    intro x x' y₁ z₁ y₂ z₂ u v e h₁ h₂ hne hu hv
    subst e; exact hC _ _ _ _ _ h₁ h₂ (.inl hne) ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  obtain ⟨hxy, hyz, hzx⟩ := inj_of_linear hL x y z hin hs
  obtain ⟨ha, hb, hc, hd⟩ := hin
  obtain ⟨r, py, pz⟩ := hr
  unfold RepeatLabel at r
  unfold Pairs at py pz
  unfold Inj at hxy hyz hzx
  have i1 := hCC x.a x.b y.a z.a y.b z.b x.c x.d
  have i2 := hCC x.a x.b y.a z.a y.b z.b x.d x.c
  have i3 := hCC x.a x.c y.a z.a y.c z.c x.b x.d
  have i4 := hCC x.a x.c y.a z.a y.c z.c x.d x.b
  have i5 := hCC x.a x.d y.a z.a y.d z.d x.b x.c
  have i6 := hCC x.a x.d y.a z.a y.d z.d x.c x.b
  have i7 := hCC x.b x.a y.b z.b y.a z.a x.c x.d
  have i8 := hCC x.b x.a y.b z.b y.a z.a x.d x.c
  have i9 := hCC x.b x.c y.b z.b y.c z.c x.a x.d
  have i10 := hCC x.b x.c y.b z.b y.c z.c x.d x.a
  have i11 := hCC x.b x.d y.b z.b y.d z.d x.a x.c
  have i12 := hCC x.b x.d y.b z.b y.d z.d x.c x.a
  have i13 := hCC x.c x.a y.c z.c y.a z.a x.b x.d
  have i14 := hCC x.c x.a y.c z.c y.a z.a x.d x.b
  have i15 := hCC x.c x.b y.c z.c y.b z.b x.a x.d
  have i16 := hCC x.c x.b y.c z.c y.b z.b x.d x.a
  have i17 := hCC x.c x.d y.c z.c y.d z.d x.a x.b
  have i18 := hCC x.c x.d y.c z.c y.d z.d x.b x.a
  have i19 := hCC x.d x.a y.d z.d y.a z.a x.b x.c
  have i20 := hCC x.d x.a y.d z.d y.a z.a x.c x.b
  have i21 := hCC x.d x.b y.d z.d y.b z.b x.a x.c
  have i22 := hCC x.d x.b y.d z.d y.b z.b x.c x.a
  have i23 := hCC x.d x.c y.d z.d y.c z.c x.a x.b
  have i24 := hCC x.d x.c y.d z.d y.c z.c x.b x.a
  clear hCC hC
  grind (splits := 40)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem not_crossY_of_rect (hL : Linear H) (x : Col X) (y : Col Y) (z : Col Z)
    (hin : InH H x y z) (hs : ¬ Same x y z) (hr : Rectangle y z x) :
    ¬ CrossY H := by
  intro hC
  have hCC : ∀ y y' x₁ z₁ x₂ z₂ w w', y = y' → H x₁ y z₁ → H x₂ y' z₂ →
      x₁ ≠ x₂ → H x₁ w z₂ → H x₂ w' z₁ → False := by
    intro y y' x₁ z₁ x₂ z₂ w w' e h₁ h₂ hne hw hw'
    subst e; exact hC _ _ _ _ _ h₁ h₂ (.inl hne) ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
  obtain ⟨hxy, hyz, hzx⟩ := inj_of_linear hL x y z hin hs
  obtain ⟨ha, hb, hc, hd⟩ := hin
  obtain ⟨r, p, q⟩ := hr
  unfold RepeatLabel at r
  unfold Pairs at p q
  unfold Inj at hxy hyz hzx
  have i1 := hCC y.a y.b x.a z.a x.b z.b y.c y.d
  have i2 := hCC y.a y.b x.a z.a x.b z.b y.d y.c
  have i3 := hCC y.a y.c x.a z.a x.c z.c y.b y.d
  have i4 := hCC y.a y.c x.a z.a x.c z.c y.d y.b
  have i5 := hCC y.a y.d x.a z.a x.d z.d y.b y.c
  have i6 := hCC y.a y.d x.a z.a x.d z.d y.c y.b
  have i7 := hCC y.b y.a x.b z.b x.a z.a y.c y.d
  have i8 := hCC y.b y.a x.b z.b x.a z.a y.d y.c
  have i9 := hCC y.b y.c x.b z.b x.c z.c y.a y.d
  have i10 := hCC y.b y.c x.b z.b x.c z.c y.d y.a
  have i11 := hCC y.b y.d x.b z.b x.d z.d y.a y.c
  have i12 := hCC y.b y.d x.b z.b x.d z.d y.c y.a
  have i13 := hCC y.c y.a x.c z.c x.a z.a y.b y.d
  have i14 := hCC y.c y.a x.c z.c x.a z.a y.d y.b
  have i15 := hCC y.c y.b x.c z.c x.b z.b y.a y.d
  have i16 := hCC y.c y.b x.c z.c x.b z.b y.d y.a
  have i17 := hCC y.c y.d x.c z.c x.d z.d y.a y.b
  have i18 := hCC y.c y.d x.c z.c x.d z.d y.b y.a
  have i19 := hCC y.d y.a x.d z.d x.a z.a y.b y.c
  have i20 := hCC y.d y.a x.d z.d x.a z.a y.c y.b
  have i21 := hCC y.d y.b x.d z.d x.b z.b y.a y.c
  have i22 := hCC y.d y.b x.d z.d x.b z.b y.c y.a
  have i23 := hCC y.d y.c x.d z.d x.c z.c y.a y.b
  have i24 := hCC y.d y.c x.d z.d x.c z.c y.b y.a
  clear hCC hC
  grind (splits := 40)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem not_crossZ_of_rect (hL : Linear H) (x : Col X) (y : Col Y) (z : Col Z)
    (hin : InH H x y z) (hs : ¬ Same x y z) (hr : Rectangle z x y) :
    ¬ CrossZ H := by
  intro hC
  have hCC : ∀ z z' x₁ y₁ x₂ y₂ w w', z = z' → H x₁ y₁ z → H x₂ y₂ z' →
      x₁ ≠ x₂ → H x₁ y₂ w → H x₂ y₁ w' → False := by
    intro z z' x₁ y₁ x₂ y₂ w w' e h₁ h₂ hne hw hw'
    subst e; exact hC _ _ _ _ _ h₁ h₂ (.inl hne) ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
  obtain ⟨hxy, hyz, hzx⟩ := inj_of_linear hL x y z hin hs
  obtain ⟨ha, hb, hc, hd⟩ := hin
  obtain ⟨r, p, q⟩ := hr
  unfold RepeatLabel at r
  unfold Pairs at p q
  unfold Inj at hxy hyz hzx
  have i1 := hCC z.a z.b x.a y.a x.b y.b z.c z.d
  have i2 := hCC z.a z.b x.a y.a x.b y.b z.d z.c
  have i3 := hCC z.a z.c x.a y.a x.c y.c z.b z.d
  have i4 := hCC z.a z.c x.a y.a x.c y.c z.d z.b
  have i5 := hCC z.a z.d x.a y.a x.d y.d z.b z.c
  have i6 := hCC z.a z.d x.a y.a x.d y.d z.c z.b
  have i7 := hCC z.b z.a x.b y.b x.a y.a z.c z.d
  have i8 := hCC z.b z.a x.b y.b x.a y.a z.d z.c
  have i9 := hCC z.b z.c x.b y.b x.c y.c z.a z.d
  have i10 := hCC z.b z.c x.b y.b x.c y.c z.d z.a
  have i11 := hCC z.b z.d x.b y.b x.d y.d z.a z.c
  have i12 := hCC z.b z.d x.b y.b x.d y.d z.c z.a
  have i13 := hCC z.c z.a x.c y.c x.a y.a z.b z.d
  have i14 := hCC z.c z.a x.c y.c x.a y.a z.d z.b
  have i15 := hCC z.c z.b x.c y.c x.b y.b z.a z.d
  have i16 := hCC z.c z.b x.c y.c x.b y.b z.d z.a
  have i17 := hCC z.c z.d x.c y.c x.d y.d z.a z.b
  have i18 := hCC z.c z.d x.c y.c x.d y.d z.b z.a
  have i19 := hCC z.d z.a x.d y.d x.a y.a z.b z.c
  have i20 := hCC z.d z.a x.d y.d x.a y.a z.c z.b
  have i21 := hCC z.d z.b x.d y.d x.b y.b z.a z.c
  have i22 := hCC z.d z.b x.d y.d x.b y.b z.c z.a
  have i23 := hCC z.d z.c x.d y.d x.c y.c z.a z.b
  have i24 := hCC z.d z.c x.d y.d x.c y.c z.b z.a
  clear hCC hC
  grind (splits := 40)

/-- **Crossing criterion.** A linear tripartite system is admissible if and
only if the crossing criterion holds at roots of all three classes. -/
theorem admissible_iff_cross (hL : Linear H) :
    Admissible H ↔ CrossX H ∧ CrossY H ∧ CrossZ H := by
  constructor
  · intro hA
    exact ⟨crossX_of_admissible hL hA, crossY_of_admissible hL hA,
      crossZ_of_admissible hL hA⟩
  · rintro ⟨hX, hY, hZ⟩ x y z hin hs
    apply Nat.le_of_not_gt
    intro hlt
    obtain ⟨hxy, hyz, hzx⟩ := inj_of_linear hL x y z hin hs
    rcases (obstruction x y z hxy hyz hzx).mp (by omega) with r | r | r
    · exact not_crossX_of_rect hL x y z hin hs r hX
    · exact not_crossY_of_rect hL x y z hin hs r hY
    · exact not_crossZ_of_rect hL x y z hin hs r hZ

end

end BES
