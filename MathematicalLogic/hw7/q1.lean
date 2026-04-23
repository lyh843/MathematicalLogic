-- 可以使用的三条公理
axiom A1 (α β γ : Prop) : (α → (β → γ)) → ((α → β) → (α → γ))
axiom A2 (α β : Prop)   : α → (β → α)
axiom A3 (α β : Prop)   : (¬α → ¬β) → (β → α)

-- 在该部分中，请不要使用 deduction theorem.
-- 如有需要，可以直接使用如下三个引理
axiom dne (α : Prop) : ¬¬α → α
axiom dni (α : Prop) : α → ¬¬α
axiom contra_lemma (α β : Prop) : (α → β) → (¬¬α → ¬¬β)

-- theorem prob1 (α β γ : Prop) : (α → (β → γ)) → (β → (α → γ)) := by
--   have h1 := A1 (α → β → γ) (β → α → β) (β → α → γ)
--   have h2 := A2 ((α → β) → (α → γ)) (β → α → β)
--   have h3 := A1 α β γ
--   have h4 := A1 (β → α → β) β (α → γ)

--   let term1 := h1 (h2 h3)


