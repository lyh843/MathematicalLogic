import Mathlib
-- 题目 1
namespace Exercise1

-- 原子命题符号集合 S
inductive SentSym
  | p | q | r
  deriving Repr, DecidableEq

open SentSym

-- 真值表：使用 Prop 作为真值类型，包含所有原子命题符号的真值赋值
variable (env : SentSym → Prop)

-- WFF 定义（符号版本）
inductive WFF
  | p_atm : SentSym → WFF
  | p_not : WFF → WFF
  | p_and : WFF → WFF → WFF
  | p_or  : WFF → WFF → WFF
  | p_imp : WFF → WFF → WFF
  | p_iff : WFF → WFF → WFF
  deriving Repr, DecidableEq

open WFF

-- v̄ 是 env 的扩展，递归定义 v̄(φ)：WFF φ 在 env 下的真值
def vbar : WFF → Prop
  | p_atm s     => env s
  | p_not φ     => ¬ vbar φ
  | p_and φ ψ   => vbar φ ∧ vbar ψ
  | p_or φ ψ    => vbar φ ∨ vbar ψ
  | p_imp φ ψ   => vbar φ → vbar ψ
  | p_iff φ ψ   => vbar φ ↔ vbar ψ

structure isExtension (v : WFF → Prop) (env : SentSym → Prop) : Prop where
  p_atm : ∀ s : SentSym, v (p_atm s) ↔ env s
  p_not : ∀ φ : WFF, v (p_not φ) ↔ ¬ v φ
  p_and : ∀ φ ψ : WFF, v (p_and φ ψ) ↔ v φ ∧ v ψ
  p_or : ∀ φ ψ : WFF, v (p_or φ ψ) ↔ v φ ∨ v ψ
  p_imp : ∀ φ ψ : WFF, v (p_imp φ ψ) ↔ v φ → v ψ
  p_iff : ∀ φ ψ : WFF, v (p_iff φ ψ) ↔ (v φ ↔ v ψ)

-- 证明：对任意 env，它的扩展是唯一的，即：若 v̄1 和 v̄2 都是 env 的扩展，则对任意 φ，v̄1(φ) ↔ v̄2(φ)
theorem vbar_equiv (vbar1 vbar2 : WFF → Prop)
  (h1 : isExtension vbar1 env)
  (h2 : isExtension vbar2 env):
  ∀ φ : WFF, vbar1 φ ↔ vbar2 φ := by
  intro φ
  induction φ
  case p_atm s =>
    rw [h1.p_atm, h2.p_atm]
  case p_not φ ih_φ =>
    rw [h1.p_not, h2.p_not]
    simp [ih_φ]
  case p_and φ ψ ih_φ ih_ψ =>
    rw [h1.p_and, h2.p_and]
    simp [ih_φ, ih_ψ]
  case p_or φ ψ ih_φ ih_ψ =>
    rw [h1.p_or, h2.p_or]
    simp [ih_φ, ih_ψ]
  case p_imp φ ψ ih_φ ih_ψ =>
    rw [h1.p_imp, h2.p_imp]
    simp [ih_φ, ih_ψ]
  case p_iff φ ψ ih_φ ih_ψ =>
    rw [h1.p_iff, h2.p_iff]
    simp [ih_φ, ih_ψ]

end Exercise1

-- 题目 2

namespace Exercise2

inductive WFF
  | p_atm : String → WFF
  | p_not : WFF → WFF
  | p_and : WFF → WFF → WFF
  | p_or  : WFF → WFF → WFF
  | p_imp : WFF → WFF → WFF
  | p_iff : WFF → WFF → WFF
  deriving Repr, DecidableEq

open WFF

-- 对任意WFF α，定义其对偶 α*，把所有原子命题符号替换为它们的否定，把 ∧ 替换为 ∨，∨ 替换为 ∧
def dual : WFF → WFF
  | p_atm p     => p_not (p_atm p)
  | p_not φ     => p_not (dual φ)
  | p_and φ ψ   => p_or (dual φ) (dual ψ)
  | p_or φ ψ    => p_and (dual φ) (dual ψ)
  | p_imp φ ψ   => p_and (p_not (dual φ)) (dual ψ)
  | p_iff φ ψ   => p_not (p_iff (dual φ) (dual ψ))

-- 定义 WFF 的真值函数 eval
def eval (env : String → Prop) : WFF → Prop
  | p_atm p     => env p
  | p_not φ     => ¬ eval env φ
  | p_and φ ψ   => eval env φ ∧ eval env ψ
  | p_or φ ψ    => eval env φ ∨ eval env ψ
  | p_imp φ ψ   => eval env φ → eval env ψ
  | p_iff φ ψ   => eval env φ ↔ eval env ψ

-- 证明：对任意 WFF α，α* 和 ¬α 等价，即在任意真值表下真值相等
theorem dual_equiv (α : WFF) :
  ∀ env : String → Prop,
    eval env (dual α) ↔ ¬ eval env α := by
  intro env
  induction α
  case p_atm s =>
    simp [dual, eval]
  case p_not φ ih_φ =>
    simp [dual, eval, ih_φ]
  case p_and φ ψ ih_φ ih_ψ =>
    simp [dual, eval, ih_φ, ih_ψ]
    tauto
  case p_or φ ψ ih_φ ih_ψ =>
    simp [dual, eval, ih_φ, ih_ψ]
  case p_imp φ ψ ih_φ ih_ψ =>
    simp [dual, eval, ih_φ, ih_ψ]
  case p_iff φ ψ ih_φ ih_ψ =>
    simp [dual, eval, ih_φ, ih_ψ]
    tauto

end Exercise2

-- 题目 3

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
inductive generate_by (f: WFF → WFF → WFF) : WFF → Prop
| atm (s : String) : generate_by f (p_atm s)
| op (φ ψ : WFF) : generate_by f φ → generate_by f ψ → generate_by f (f φ ψ)

def represent_not (f : WFF → WFF → WFF) : Prop :=
  ∀ s : String, ∃ op : WFF, generate_by f op ∧ ∀ env, (eval env op) ↔ ¬ eval env (p_atm s)

def represent_and (f : WFF → WFF → WFF) : Prop :=
  ∀ p : WFF, ∀ q : WFF, generate_by f p → generate_by f q → ∃ op : WFF, generate_by f op ∧
  ∀ env, (eval env op) ↔ ((eval env p) ∧ (eval env q))

def represent_or (f : WFF → WFF → WFF) : Prop :=
  ∀ p : WFF, ∀ q : WFF, generate_by f p → generate_by f q → ∃ op : WFF, generate_by f op ∧
  ∀ env, (eval env op) ↔ ((eval env p) ∨ (eval env q))

def is_self_complete (f : WFF → WFF → WFF) : Prop :=
  represent_not f ∧ represent_and f ∧ represent_or f

-- 证明：| (NAND) 和 ↓ (NOR) 都是自身完备的
theorem nand_self_complete :
  is_self_complete (λ α β => nand α β) := by
  unfold is_self_complete represent_not represent_and represent_or
  constructor
  · intro s
    use nand (p_atm s) (p_atm s)
    simp [eval]
    repeat constructor
  constructor
  · intro p q hp hq
    use nand (nand p q) (nand p q)
    simp [eval]
    repeat constructor
    simp [hp]
    simp [hq]
    apply generate_by.op
    simp [hp]
    simp [hq]
  · intro p q hp hq
    use nand (nand p p) (nand q q)
    simp [eval]
    repeat constructor
    simp [hp]
    simp [hp]
    apply generate_by.op
    simp [hq]
    simp [hq]
    tauto

theorem nor_self_complete :
  is_self_complete (λ α β => nor α β) := by
  unfold is_self_complete represent_and represent_not represent_or
  constructor
  · intro s
    use nor (p_atm s) (p_atm s)
    simp [eval]
    repeat constructor
  constructor
  · intro p q hp hq
    use nor (nor p p) (nor q q)
    simp [eval]
    repeat constructor
    simp [hp]
    simp [hp]
    apply generate_by.op
    simp [hq]
    simp [hq]
  · intro p q hp hq
    use nor (nor p q) (nor p q)
    simp [eval]
    repeat constructor
    simp [hp]
    simp [hq]
    apply generate_by.op
    simp [hp]
    simp [hq]
    tauto

end Exercise3

-- 题目 4

namespace Exercise4

inductive WFF
  | p_atm : String → WFF -- 原子命题
  | p_not : WFF → WFF -- ¬
  | maj   : WFF → WFF → WFF → WFF -- 三元多数运算 #（多数投票）
  deriving Repr, DecidableEq

open WFF

-- 定义公式在给定环境下的语义
def eval (env : String → Prop) : WFF → Prop
  | p_atm p       => env p
  | p_not φ       => ¬ eval env φ
  | maj φ ψ θ     => (eval env φ ∧ eval env ψ) ∨ (eval env φ ∧ eval env θ) ∨ (eval env ψ ∧ eval env θ)

-- 证明：{¬, #} 不完备，即：存在一个WFF α，无法仅用 ¬ 和 # 构造出与 α 等价的 WFF
-- 定义 对偶环境
def dual_env (env : String → Prop) : String → Prop :=
  λ p => ¬ env p

lemma eval_self_dual (φ : WFF) (env : String → Prop) :
  eval (dual_env env) φ ↔ ¬ eval env φ := by
  induction φ
  case p_atm s =>
    simp [eval, dual_env]
  case p_not φ hφ =>
    simp [eval]
    tauto
  case maj φ ψ θ hφ hψ hθ =>
    simp [eval]
    tauto


theorem neg_maj_not_complete :
  ∃ f : (String → Prop) → Prop, ¬ ∃ β : WFF, ∀ env : String → Prop, eval env β ↔ f env  := by -- 你需要补充完整命题
  use fun f => True
  intro ⟨β, hβ⟩

  let env_false : String → Prop := fun _ => False

  have h_true_env : eval env_false β := (hβ env_false).mpr ⟨ ⟩
  have h_true_env_dual : eval (dual_env env_false) β := (hβ (dual_env env_false)).mpr ⟨ ⟩

  have h_dual := eval_self_dual β env_false

  simp [h_true_env, h_true_env_dual] at h_dual

end Exercise4
