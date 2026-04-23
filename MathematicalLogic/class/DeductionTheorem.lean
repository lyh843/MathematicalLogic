import Mathlib.Data.Set.Lattice

namespace MathematicalLogic

open Set

/-- A Hilbert system with axioms A1, A2, A3 and modus ponens. -/
inductive Derives (Γ : Set Prop) : Prop → Prop
  | hyp {φ : Prop} : φ ∈ Γ → Derives Γ φ
  | A1 (φ ψ χ : Prop) : Derives Γ ((φ → (ψ → χ)) → ((φ → ψ) → (φ → χ)))
  | A2 (φ ψ : Prop) : Derives Γ (φ → (ψ → φ))
  | A3 (φ ψ : Prop) : Derives Γ ((¬φ → ¬ψ) → (ψ → φ))
  | mp {φ ψ : Prop} : Derives Γ (φ → ψ) → Derives Γ φ → Derives Γ ψ

notation:50 Γ " ⊢ " φ => Derives Γ φ

namespace Derives

variable {Γ Δ : Set Prop} {α β γ δ : Prop}

lemma mono (h : Γ ⊆ Δ) : (Γ ⊢ α) → (Δ ⊢ α) := by
  intro hα
  induction hα with
  | hyp hmem => exact Derives.hyp (h hmem)
  | A1 φ ψ χ => exact Derives.A1 φ ψ χ
  | A2 φ ψ => exact Derives.A2 φ ψ
  | A3 φ ψ => exact Derives.A3 φ ψ
  | mp h₁ h₂ ih₁ ih₂ => exact Derives.mp ih₁ ih₂

lemma self_imp (α : Prop) : Γ ⊢ (α → α) := by
  have h1 : Γ ⊢ (α → ((α → α) → α)) → ((α → (α → α)) → (α → α)) := Derives.A1 α (α → α) α
  have h2 : Γ ⊢ α → ((α → α) → α) := Derives.A2 α (α → α)
  have h3 : Γ ⊢ α → (α → α) := Derives.A2 α α
  exact Derives.mp (Derives.mp h1 h2) h3

lemma deduction_of_insert {Γ : Set Prop} {α β : Prop} (hβ : insert α Γ ⊢ β) : Γ ⊢ (α → β) := by
  refine Derives.recOn (motive := fun φ (_ : insert α Γ ⊢ φ) => Γ ⊢ (α → φ)) hβ ?_ ?_ ?_ ?_ ?_
  · intro φ hmem
    rcases hmem with rfl | hmem
    · simpa using (self_imp φ (Γ := Γ))
    · exact Derives.mp (Derives.A2 φ α) (Derives.hyp hmem)
  · intro φ ψ χ
    exact
      Derives.mp
        (Derives.A2 ((φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))) α)
        (Derives.A1 φ ψ χ)
  · intro φ ψ
    exact
      Derives.mp
        (Derives.A2 (φ → (ψ → φ)) α)
        (Derives.A2 φ ψ)
  · intro φ ψ
    exact
      Derives.mp
        (Derives.A2 ((¬φ → ¬ψ) → (ψ → φ)) α)
        (Derives.A3 φ ψ)
  · intro φ ψ hφψ hφ ihφψ ihφ
    exact Derives.mp (Derives.mp (Derives.A1 α φ ψ) ihφψ) ihφ

lemma insert_of_deduction (h : Γ ⊢ (α → β)) : insert α Γ ⊢ β := by
  have h' : insert α Γ ⊢ (α → β) :=
    mono (by intro φ hφ; exact Or.inr hφ) h
  exact Derives.mp h' (Derives.hyp (by simp))

theorem deduction_theorem : (insert α Γ ⊢ β) ↔ (Γ ⊢ (α → β)) := by
  constructor
  · exact deduction_of_insert
  · exact insert_of_deduction

theorem deduction_theorem_union_singleton :
    ((Γ ∪ {α}) ⊢ β) ↔ (Γ ⊢ (α → β)) := by
  have hset : Γ ∪ ({α} : Set Prop) = insert α Γ := by
    ext φ
    simp
  simpa [hset] using (deduction_theorem (Γ := Γ) (α := α) (β := β))

end Derives

end MathematicalLogic
