-- T1
variable {Person : Type}
axiom sane : Person → Prop
axiom logic : Person → Prop
axiom jury : Person → Prop
axiom son : Person → Prop

-- sane(p) → logic(p)
axiom Ax1 : ∀ p : Person, sane p → logic p
-- ¬ sane(p) → ¬ jury(p)
axiom Ax2 : ∀ p : Person, ¬ sane p → ¬ jury p
-- son(p) → ¬ logic(p)
axiom Ax3 : ∀ p : Person, son p → ¬ logic p

theorem NoLogicToNoSane:
  ∀ p : Person, ¬ logic p → ¬ sane p := by
  intro p h_not_logic hsane
  have hlogic : logic p := Ax1 p hsane
  contradiction

theorem NoneSonJury:
 ∀ p : Person, son p → ¬ jury p := by
  intro p hson hjury
  have h_not_logic : ¬ logic p := Ax3 p hson
  have h_not_sane: ¬ sane p := NoLogicToNoSane p h_not_logic
  have h_not_jury : ¬ jury p := Ax2 p h_not_sane
  contradiction

-- T2
variable {Thing : Type}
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

-- T3
variable {Poem : Type}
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
