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
  rcases h2 with ⟨ x, hx ⟩
  have h3 := h1 x hx
  have h4 := exists_intro α Q x
  exact h4 h3

--5. (∀x, P x → Q) → ((∃x, P x) → Q)
--其中 x 不在 Q 中自由出现。
theorem ex5 (α : Type) (P : α → Prop) (Q : Prop) : (∀ x, P x → Q) → ((∃ x, P x) → Q) := by
  intro h1 h2
  rcases h2 with ⟨ x, hx ⟩
  have h3 := h1 x hx
  exact h3

--辅助引理. ¬¬A → A
theorem ex_dne (A : Prop) : ¬¬A → A := by
  have h1 : ¬A → ¬¬¬A := by
    intro hna
    intro hnna
    exact hnna hna
  have h2 := ax3 A (¬¬A)
  exact h2 h1

--6. ¬(∃x, ¬P x) → ∀x, P x
theorem ex6 (α : Type) (P : α → Prop) : ¬(∃ x, ¬P x) → ∀ x, P x := by
  intro h1 x
  have h2 : ¬¬P x := by
    intro hnpx
    have h3 := exists_intro α (fun y => ¬P y) x
    have h4 := h3 hnpx
    exact h1 h4
  exact ex_dne (P x) h2

--7. ¬(∀x, P x) → ∃x, ¬P x
theorem ex7 (α : Type) (P : α → Prop) : ¬(∀ x, P x) → ∃ x, ¬P x := by
  have h1 : ¬(∃x, ¬P x)  → ¬¬(∀x, P x) := by
    intro h2
    intro h3
    have h4 := ex6 α P
    have h5 := h4 h2
    exact h3 h5
  have h6 := ax3 (∃x, ¬P x) ¬(∀x, P x)
  have h7 := h6 h1
  exact h7

--8. (∃x, ∀y, R x y) → ∀y, ∃x, R x y
theorem ex8 (α β : Type) (R : α → β → Prop) : (∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y := by
  intro h1 y
  have h2 : (∃x, ∀y, R x y) → (∃x, R x y) := by
    intro h3
    rcases h3 with ⟨x, hx⟩
    have h4 := forall_inst β (fun y => R x y) y
    have h5 := h4 hx
    have h6 := exists_intro α (fun x => R x y) x
    exact h6 h5
  exact h2 h1

--9. (∀x, A → P x) → (A → ∀x, P x)
--其中 x 不在 A 中自由出现。
--提示：这题体现 generalization 的副条件；在假设 A 下概括 x 是合法的，
--因为 A 不依赖于 x。
theorem ex9 (α : Type) (A : Prop) (P : α → Prop) : (∀ x, A → P x) → (A → ∀ x, P x) := by
  intro h1 h2 x
  have h3 := h1 x h2
  exact h3

--10. 尝试证明下面的命题。
theorem ex10_bad_generalization (P Q : Bool → Prop) (x : Bool) (hp : P x) (hpq : P x → Q x) : ∀ x, Q x := by
  sorry
-- 本题是给定一个 x, 有 P x 和 P x → Q x
-- 那么只能证 在这个 x 下，Q x 是成立的
-- 不能推广到 ∀ x, Q x
end hilbert
