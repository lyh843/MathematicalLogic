-- 递归定义 WFF
inductive WFF : Type
  | p_atm : String → WFF
  | p_not : WFF → WFF
  | p_and : WFF → WFF → WFF
  | p_or : WFF → WFF → WFF
  | p_imp : WFF → WFF → WFF
  | p_iff : WFF → WFF → WFF

open WFF

def WFF_to_String : WFF → String
  | p_atm s  => s
  | p_not φ => "(¬" ++ WFF_to_String φ ++ ")"
  | p_and φ ψ => "(" ++ WFF_to_String φ ++ "∧" ++ WFF_to_String ψ ++ ")"
  | p_or φ ψ => "(" ++ WFF_to_String φ ++ "∨" ++ WFF_to_String ψ ++ ")"
  | p_imp φ ψ => "(" ++ WFF_to_String φ ++ "→" ++ WFF_to_String ψ ++ ")"
  | p_iff φ ψ => "(" ++ WFF_to_String φ ++ "↔" ++ WFF_to_String ψ ++ ")"




  -- rfl 两边按定义是一致的
  -- ⊢ 可证
  -- unfold 展开式子
  -- rewrite [IH_not] 根据 IH_not 把某个东西进行替换

  -- rcases x with ⟨ φ₁, ψ₁ ⟩
  -- rcases y with ⟨ φ₁, ψ₁ ⟩
  -- dsimp [E_and] at h ⊢
  -- dsimp 表示根据定义来展开进行化简
  -- injection h with h₁ h₂
  -- subst h₁
  -- subst h₂
  -- rfl
