axiom sane : Person → Prop
axiom logic : Person → Prop
axiom jury : Person → Prop
axiom son : Person → Prop

-- sane(p) → logic(p)
axiom Ax1_1 : ∀ p : Person, sane p → logic p
-- ¬ sane(p) → ¬ jury(p)
axiom Ax1_2 : ∀ p : Person, ¬ sane p → ¬ jury p
-- son(p) → ¬ logic(p)
axiom Ax1_3 : ∀ p : Person, son p → ¬ logic p

theorem NoLogicToNoSane:
  ∀ p : Person, ¬ logic p → ¬ sane p := by
  intro p h_not_logic hsane
  have hlogic : logic p := Ax1_1 p hsane
  contradiction

theorem NoneSonJury:
 ∀ p : Person, son p → ¬ jury p := by
  intro p hson hjury
  have h_not_logic : ¬ logic p := Ax1_3 p hson
  have h_not_sane: ¬ sane p := NoLogicToNoSane p h_not_logic
  have h_not_jury : ¬ jury p := Ax1_2 p h_not_sane
  contradiction
