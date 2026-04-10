import Mathlib
namespace Exercise3

inductive WFF
  | p_atm : String → WFF
  | p_not : WFF → WFF
  | p_and : WFF → WFF → WFF
  | p_or  : WFF → WFF → WFF
  | nand  : WFF → WFF → WFF
  | nor   : WFF → WFF → WFF
  deriving Repr, DecidableEq

open WFF

def eval (env : String → Prop) : WFF → Prop
  | p_atm p     => env p
  | p_not φ     => ¬ eval env φ
  | p_and φ ψ   => eval env φ ∧ eval env ψ
  | p_or φ ψ    => eval env φ ∨ eval env ψ
  | nand φ ψ    => ¬ (eval env φ ∧ eval env ψ)
  | nor φ ψ     => ¬ (eval env φ ∨ eval env ψ)

-- 定义自身完备性：一个二元运算 f 是自身完备的，当且仅当它可以仅用 f 构造公式表示 ¬、∧、∨
inductive gen_by (f : WFF → WFF → WFF) : WFF → Prop
| atm (p : String) : gen_by f (p_atm p)
| op (φ ψ : WFF) : gen_by f φ → gen_by f ψ → gen_by f (f φ ψ)

def p : WFF := p_atm "p"
def q : WFF := p_atm "q"

def represents_not (f : WFF → WFF → WFF) : Prop :=
  ∃ φn, gen_by f φn ∧ ∀ env, eval env φn ↔ ¬ eval env p

def represents_and (f : WFF → WFF → WFF) : Prop :=
  ∃ φa, gen_by f φa ∧ ∀ env, eval env φa ↔ (eval env p ∧ eval env q)

def represents_or (f : WFF → WFF → WFF) : Prop :=
  ∃ φo, gen_by f φo ∧ ∀ env, eval env φo ↔ (eval env p ∨ eval env q)

def is_self_complete (f : WFF → WFF → WFF) : Prop :=
  represents_not f ∧ represents_and f ∧ represents_or f

-- 证明：| (NAND) 和 ↓ (NOR) 都是自身完备的
theorem nand_self_complete :
  is_self_complete (λ α β => nand α β) := by
  unfold is_self_complete represents_and represents_not represents_or
  constructor
  · use nand p p
    constructor
    repeat constructor
    intro env
    tauto
  constructor
  · use nand (nand p q) (nand p q)
    constructor
    repeat constructor
    intro env
    simp [eval]
  · use nand (nand p p) (nand q q)
    constructor
    repeat constructor
    intro env
    simp [eval]
    tauto

theorem nor_self_complete :
  is_self_complete (λ α β => nor α β) := by
  sorry

end Exercise3
