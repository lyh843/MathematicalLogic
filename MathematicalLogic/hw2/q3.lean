axiom interesting : Poem → Prop
axiom popular : Poem → Prop
axiom modern : Poem → Prop
axiom affected : Poem → Prop
axiom soap : Poem → Prop
axiom yours : Poem → Prop

-- interesting → popular
axiom Ax3_1 : ∀ p : Poem, interesting p → popular p
-- modern → affected
axiom Ax3_2 : ∀ p : Poem, modern p → affected p
-- your → soap
axiom Ax3_3 : ∀ p : Poem, yours p → soap p
-- affected → ¬ popular
axiom Ax3_4 : ∀ p : Poem, affected p → ¬ popular p
-- ¬ modern → ¬ soap
axiom Ax3_5 : ∀ p : Poem, ¬ modern p → ¬ soap p

theorem SoapToModern:
  ∀ p : Poem, soap p → modern p := by
  intro p hsoap
  apply Classical.byContradiction
  intro h_not_modern
  have h_not_soap := Ax3_5 p h_not_modern
  contradiction

theorem NotPopularToNotInteresting:
  ∀ p : Poem, ¬ popular p → ¬ interesting p := by
  intro p h_not_popular hinteresting
  have : popular p := Ax3_1 p hinteresting
  contradiction

theorem YoursIsNotInteresting:
  ∀ p : Poem, yours p → ¬ interesting p := by
  intro p hyours hinteresting
  have : soap p := Ax3_3 p hyours
  have : modern p := SoapToModern p this
  have : affected p := Ax3_2 p this
  have : ¬ popular p := Ax3_4 p this
  have : ¬ interesting p := NotPopularToNotInteresting p this
  contradiction
