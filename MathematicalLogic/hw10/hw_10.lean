section hilbert

-- 请使用一阶Hilbert系统的公理与推理规则（modus ponens和generalization）完成本次作业中的证明。
-- 本次作业中也可以使用演绎定理和存在消去。
-- Hilbert 系统公理
--命题逻辑公理模式：
axiom ax1 (A B : Prop) : A → (B → A)
axiom ax2 (A B C : Prop) : (A → (B → C)) → ((A → B) → (A → C))
axiom ax3 (A B : Prop) : (¬A → ¬B) → (B → A)
--一阶逻辑中的量词公理与规则：
axiom forall_inst (α : Type) (P : α → Prop) (t : α) : (∀ x, P x) → P t
axiom exists_intro (α : Type) (P : α → Prop) (t : α) : P t → ∃ x, P x

--1. (∀x, P x) → ∃x, P x
theorem ex1 (α : Type) (P : α → Prop) (t : α) : (∀ x, P x) → ∃ x, P x := by
  intro hforall
  have h1 := forall_inst α P t
  have h2 := h1 hforall
  have h3 := exists_intro α P t
  exact h3 h2

--2. (∀x, P x → Q) → (P t → Q)
theorem ex2 (α : Type) (P : α → Prop) (Q : Prop) (t : α) : (∀ x, P x → Q) → (P t → Q) := by
  have h1 := forall_inst α (fun x => P x → Q) t
  exact h1

--3. (∀x, P x → Q x) → ((∀x, P x) → ∀x, Q x)
theorem ex3 (α : Type) (P Q : α → Prop) : (∀ x, P x → Q x) → ((∀ x, P x) → ∀ x, Q x) := by
  intro h1 h2 x
  have h3 := h2 x
  have h4 := h1 x
  exact h4 h3

--4. (∀x, P x → Q x) → ((∃x, P x) → ∃x, Q x)
theorem ex4 (α : Type) (P Q : α → Prop) : (∀ x, P x → Q x) → ((∃ x, P x) → ∃ x, Q x) := by
  intro h1 h2
  sorry


--5. (∀x, P x → Q) → ((∃x, P x) → Q)
--其中 x 不在 Q 中自由出现。
theorem ex5 (α : Type) (P : α → Prop) (Q : Prop) : (∀ x, P x → Q) → ((∃ x, P x) → Q) := by
  sorry


--辅助引理. ¬¬A → A
theorem ex_dne (A : Prop) : ¬¬A → A := by
  sorry


--6. ¬(∃x, ¬P x) → ∀x, P x
theorem ex6 (α : Type) (P : α → Prop) : ¬(∃ x, ¬P x) → ∀ x, P x := by
  sorry


--7. ¬(∀x, P x) → ∃x, ¬P x
theorem ex7 (α : Type) (P : α → Prop) : ¬(∀ x, P x) → ∃ x, ¬P x := by
  sorry


--8. (∃x, ∀y, R x y) → ∀y, ∃x, R x y
theorem ex8 (α β : Type) (R : α → β → Prop) : (∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y := by
  sorry


--9. (∀x, A → P x) → (A → ∀x, P x)
--其中 x 不在 A 中自由出现。
--提示：这题体现 generalization 的副条件；在假设 A 下概括 x 是合法的，
--因为 A 不依赖于 x。
theorem ex9 (α : Type) (A : Prop) (P : α → Prop) : (∀ x, A → P x) → (A → ∀ x, P x) := by
  sorry


--10. 尝试证明下面的命题。
theorem ex10_bad_generalization (P Q : Bool → Prop) (x : Bool) (hp : P x) (hpq : P x → Q x) : ∀ x, Q x := by
  sorry


end hilbert
