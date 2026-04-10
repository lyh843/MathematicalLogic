axiom baby : Person → Prop
axiom illogical : Person → Prop
axiom despised : Person → Prop
axiom manage : Person → Prop

-- baby(p) → illogical(p)
-- manage(p) → ¬ despised(p)
-- illogical(p) → despised(p)
axiom Ax1 : ∀ p : Person, baby p → illogical p
axiom Ax2 : ∀ p : Person, manage p → ¬despised p
axiom Ax3 : ∀ p : Person, illogical p → despised p

theorem BabiesCannotManageCrocodiles:
  ∀ p : Person, baby p → ¬ manage p := by
  intro p hbaby hmanage
  have : illogical p := Ax1 p hbaby
  have : despised p := Ax3 p this
  have : ¬ despised p := Ax2 p hmanage
  contradiction
