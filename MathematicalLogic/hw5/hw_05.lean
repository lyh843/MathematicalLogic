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

-- 证明：对任意 env，它的扩展是唯一的，即：若 v̄1 和 v̄2 都是 env 的扩展，则对任意 φ，v̄1(φ) ↔ v̄2(φ)
theorem vbar_equiv (vbar1 vbar2 : WFF → Prop)
  (h1 : ∀ s : SentSym, vbar1 (p_atm s) = env s)
  (h2 : ∀ s : SentSym, vbar2 (p_atm s) = env s)
  (h3 : ∀ φ : WFF, vbar1 (p_not φ) = ¬ vbar1 φ)
  (h4 : ∀ φ : WFF, vbar2 (p_not φ) = ¬ vbar2 φ)
  (h5 : ∀ φ ψ : WFF, vbar1 (p_and φ ψ) = (vbar1 φ ∧ vbar1 ψ))
  (h6 : ∀ φ ψ : WFF, vbar2 (p_and φ ψ) = (vbar2 φ ∧ vbar2 ψ))
  (h7 : ∀ φ ψ : WFF, vbar1 (p_or φ ψ) = (vbar1 φ ∨ vbar1 ψ))
  (h8 : ∀ φ ψ : WFF, vbar2 (p_or φ ψ) = (vbar2 φ ∨ vbar2 ψ))
  (h9 : ∀ φ ψ : WFF, vbar1 (p_imp φ ψ) = (vbar1 φ → vbar1 ψ))
  (h10 : ∀ φ ψ : WFF, vbar2 (p_imp φ ψ) = (vbar2 φ → vbar2 ψ))
  (h11 : ∀ φ ψ : WFF, vbar1 (p_iff φ ψ) = (vbar1 φ ↔ vbar1 ψ))
  (h12 : ∀ φ ψ : WFF, vbar2 (p_iff φ ψ) = (vbar2 φ ↔ vbar2 ψ)) :
  ∀ φ : WFF, vbar1 φ ↔ vbar2 φ := by
  intro φ
  induction φ
  case p_atm _ =>
    simp[h1, h2]
  case p_not φ ih_φ =>
    simp[h3, h4]
    simp[ih_φ]
  case p_and φ ψ ih_φ ih_ψ =>
    simp[h5, h6]
    simp[ih_φ, ih_ψ]
  case p_or φ ψ ih_φ ih_ψ =>
    simp[h7, h8]
    simp[ih_φ, ih_ψ]
  case p_imp φ ψ ih_φ ih_ψ =>
    simp[h9, h10]
    simp[ih_φ, ih_ψ]
  case p_iff φ ψ ih_φ ih_ψ =>
    simp[h11, h12]
    simp[ih_φ, ih_ψ]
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
  -- φ ↔ ψ => ((¬ φ) ∨ ψ ) ∧ ((¬ ψ) ∨ φ)
  | p_iff φ ψ   => p_iff (p_not (dual φ)) (dual ψ)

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
    eval env (dual α) ↔ ¬ eval env α := by  -- φ ↔ ψ => ((¬ φ) ∨ ψ ) ∧ ((¬ ψ) ∨ φ)
  intro env
  induction α with
  | p_atm p =>
    simp[dual, eval]
  | p_not φ ih_φ =>
    rewrite [dual]
    simp[eval]
    simp[ih_φ]
  | p_and φ ψ ih_φ ih_ψ =>
    simp [dual]
    simp only [eval]
    simp only [ih_φ, ih_ψ]
    rw [not_and_or]
  | p_or φ ψ ih_φ ih_ψ =>
    simp [dual]
    simp [eval]
    simp [ih_φ, ih_ψ]
  | p_imp φ ψ ih_φ ih_ψ =>
    simp [eval]
    simp [dual]
    simp [eval]
    rw [ih_φ, ih_ψ]
    simp
  | p_iff φ ψ ih_φ ih_ψ =>
    simp [dual]
    simp [eval]
    rw [ih_φ, ih_ψ]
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
    simp [eval]
    tauto
  constructor
  · use nand (nand p q) (nand p q)
    simp [eval]
    repeat constructor
  · use nand (nand p p) (nand q q)
    simp [eval]
    repeat constructor
    tauto

theorem nor_self_complete :
  is_self_complete (λ α β => nor α β) := by
  unfold is_self_complete represents_and represents_not represents_or
  constructor
  · use nor p p
    simp [eval]
    tauto
  constructor
  · use nor (nor p p) (nor q q)
    simp [eval]
    repeat constructor
  · use nor (nor p q) (nor p q)
    simp [eval]
    repeat constructor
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
  | maj φ ψ θ     => (eval env φ ∧ eval env ψ) ∨ (eval env ψ ∧ eval env θ) ∨ (eval env φ ∧ eval env θ)

-- 证明：{¬, #} 不完备，即：存在一个WFF α，无法仅用 ¬ 和 # 构造出与 α 等价的 WFF
def dual_env (env : String → Prop) : String → Prop := λ p => ¬ env p

/-- 核心引理：所有由 {¬, maj} 构成的公式都是自对偶的。
    利用 tauto! 自动处理多数运算的逻辑变换。 -/
lemma eval_self_dual (φ : WFF) (env : String → Prop) :
  eval (dual_env env) φ ↔ ¬ eval env φ := by
  induction φ with
  | p_atm p => simp [eval, dual_env]
  | p_not φ ih => simp [eval, ih]
  | maj φ ψ θ ih1 ih2 ih3 =>
    simp only [eval, ih1, ih2, ih3]
    tauto

/-- 证明不完备性：
    我们证明“恒真函数” (λ _ => True) 无法由 {¬, maj} 构造。 -/
theorem neg_maj_not_complete :
  ∃ (target : (String → Prop) → Prop), ¬ ∃ β : WFF, ∀ env, eval env β ↔ target env := by
  -- 选择恒真函数作为目标（它不是自对偶的）
  use (fun _ => True)
  intro ⟨β, h_equiv⟩

  -- 取一个特定的环境，例如所有原子命题都为假的环境
  let env_false : String → Prop := λ _ => False

  -- 根据假设，β 应该在任何环境下都为 True
  have h_true_env : eval env_false β := (h_equiv env_false).mpr ⟨⟩
  have h_true_dual : eval (dual_env env_false) β := (h_equiv (dual_env env_false)).mpr ⟨⟩

  -- 利用自对偶性引理推导出矛盾
  have h_dual := eval_self_dual β env_false

  -- 将 h_true_env 和 h_true_dual 代入 h_dual
  simp [h_true_env, h_true_dual] at h_dual

end Exercise4
