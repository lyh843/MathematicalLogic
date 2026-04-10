axiom noticed : Thing → Prop
axiom mermaid : Thing → Prop
axiom log : Thing → Prop
axiom worth : Thing → Prop
axiom i : Thing → Prop

-- ¬ noticed p → ¬ mermaid p
axiom Ax2_1 : ∀ p : Thing, ¬ noticed p → ¬ mermaid p
-- log p → worth p
axiom Ax2_2 : ∀ p : Thing, log p → worth p
-- i p → ¬ worth p
axiom Ax2_3 : ∀ p : Thing, i p → ¬ worth p
-- noticed p → log p
axiom Ax2_4 : ∀ p : Thing, noticed p → log p

theorem NotWorthToNotLog:
  ∀ p : Thing, ¬ worth p → ¬ log p :=by
  intro p h_not_worth hlog
  have : worth p := Ax2_2 p hlog
  contradiction

theorem NotLogToNotNoticed:
  ∀ p : Thing, ¬ log p → ¬ noticed p := by
  intro p h_not_log hnoticed
  have : log p := Ax2_4 p hnoticed
  contradiction

theorem IToNotMermaid:
  ∀ p : Thing, i p → ¬ mermaid p := by
  intro p hi hmermaid
  have : ¬ worth p := Ax2_3 p hi
  have : ¬ log p := NotWorthToNotLog p this
  have : ¬ noticed p := NotLogToNotNoticed p this
  have : ¬ mermaid p := Ax2_1 p this
  contradiction
