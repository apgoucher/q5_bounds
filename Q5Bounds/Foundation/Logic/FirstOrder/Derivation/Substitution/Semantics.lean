-- Adapted for Q5Bounds from YesMetaZFC. See Foundation/NOTICE.
import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Substitution.Basic
import Q5Bounds.Foundation.Logic.Semantics

/-!
# 类型化替换的语义

替换在语义上只做一件事：把目标环境沿变量到项的映射拉回源上下文。该表述同时
覆盖 bound/free 替换、fresh 变量实例化及量词下的提升，不再需要单点更新、自然数
深度或 `openAt` 插入关系。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w x

namespace Env

/-- 在 free 上下文头部压入一个值。 -/
def pushFree {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier sort) :
    Env M bound (sort :: free) where
  boundVal := env.boundVal
  freeVal := Assignment.push value env.freeVal

/-- 将目标环境沿一个类型化替换拉回源上下文。恒等替换保持根级快路径。 -/
def pullback {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (env : Env M targetBound targetFree) :
    Substitution σ sourceBound sourceFree targetBound targetFree →
      Env M sourceBound sourceFree
  | .id => env
  | .map boundSubstitution freeSubstitution =>
      { boundVal := fun entry => (boundSubstitution entry).eval env
        freeVal := fun entry => (freeSubstitution entry).eval env }

end Env

mutual

/-- 项穿过新 binder 后，在压入环境中的解释保持不变。 -/
theorem Term.eval_weakenBound {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {introduced sort : σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier introduced)
    (term : Term σ bound free sort) :
    (term.weakenBound introduced).eval (env.pushBound value) =
      term.eval env := by
  cases term with
  | bvar entry =>
      rfl
  | fvar entry =>
      rfl
  | app function arguments =>
      exact congrArg (M.funcInterp function)
        (Arguments.eval_weakenBound env value arguments)

/-- 异质参数列穿过新 binder 后的解释保持不变。 -/
theorem Arguments.eval_weakenBound {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {introduced : σ.SortSymbol}
    {sorts : List σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier introduced)
    (arguments : Arguments σ bound free sorts) :
    (arguments.weakenBound introduced).eval (env.pushBound value) =
      arguments.eval env := by
  cases arguments with
  | nil =>
      rfl
  | cons term rest =>
      change Values.cons
          ((term.weakenBound introduced).eval (env.pushBound value))
          ((rest.weakenBound introduced).eval (env.pushBound value)) =
        Values.cons (term.eval env) (rest.eval env)
      rw [Term.eval_weakenBound, Arguments.eval_weakenBound]

/-- 项穿过新 free 变量后，在压入环境中的解释保持不变。 -/
theorem Term.eval_weakenFree {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {introduced sort : σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier introduced)
    (term : Term σ bound free sort) :
    (term.weakenFree introduced).eval (env.pushFree value) =
      term.eval env := by
  cases term with
  | bvar entry =>
      rfl
  | fvar entry =>
      rfl
  | app function arguments =>
      exact congrArg (M.funcInterp function)
        (Arguments.eval_weakenFree env value arguments)

/-- 异质参数列穿过新 free 变量后的解释保持不变。 -/
theorem Arguments.eval_weakenFree {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {introduced : σ.SortSymbol}
    {sorts : List σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier introduced)
    (arguments : Arguments σ bound free sorts) :
    (arguments.weakenFree introduced).eval (env.pushFree value) =
      arguments.eval env := by
  cases arguments with
  | nil =>
      rfl
  | cons term rest =>
      change Values.cons
          ((term.weakenFree introduced).eval (env.pushFree value))
          ((rest.weakenFree introduced).eval (env.pushFree value)) =
        Values.cons (term.eval env) (rest.eval env)
      rw [Term.eval_weakenFree, Arguments.eval_weakenFree]

/-- 项替换后的解释等于在拉回环境中解释原项。 -/
theorem Term.eval_substitute {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (env : Env M targetBound targetFree)
    (substitution :
      Substitution σ sourceBound sourceFree targetBound targetFree)
    {sort : σ.SortSymbol} (term : Term σ sourceBound sourceFree sort) :
    (term.substitute substitution).eval env =
      term.eval (env.pullback substitution) := by
  cases substitution with
  | id =>
      rfl
  | map boundSubstitution freeSubstitution =>
      cases term with
      | bvar entry =>
          rfl
      | fvar entry =>
          rfl
      | app function arguments =>
          exact congrArg (M.funcInterp function)
            (Arguments.eval_substitute env
              (.map boundSubstitution freeSubstitution) arguments)

/-- 参数列替换后的解释等于在拉回环境中解释原参数列。 -/
theorem Arguments.eval_substitute {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (env : Env M targetBound targetFree)
    (substitution :
      Substitution σ sourceBound sourceFree targetBound targetFree)
    {sorts : List σ.SortSymbol}
    (arguments : Arguments σ sourceBound sourceFree sorts) :
    (arguments.substitute substitution).eval env =
      arguments.eval (env.pullback substitution) := by
  cases substitution with
  | id =>
      rfl
  | map boundSubstitution freeSubstitution =>
      cases arguments with
      | nil =>
          rfl
      | cons term rest =>
          let substitution :
              Substitution σ sourceBound sourceFree targetBound targetFree :=
            .map boundSubstitution freeSubstitution
          change Values.cons
              ((term.substitute substitution).eval env)
              ((rest.substitute substitution).eval env) =
            Values.cons
              (term.eval (env.pullback substitution))
              (rest.eval (env.pullback substitution))
          rw [Term.eval_substitute, Arguments.eval_substitute]

end

namespace Env

/-- 环境拉回与 binder 提升交换。 -/
theorem pullback_liftBound {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (env : Env M targetBound targetFree)
    (substitution :
      Substitution σ sourceBound sourceFree targetBound targetFree)
    (introduced : σ.SortSymbol) (value : M.Carrier introduced) :
    (env.pushBound value).pullback
        (substitution.liftBound introduced) =
      (env.pullback substitution).pushBound value := by
  cases substitution with
  | id =>
      rfl
  | map boundSubstitution freeSubstitution =>
      rw [Env.mk.injEq]
      constructor
      · funext sort entry
        cases entry with
        | here =>
            rfl
        | there previous =>
            exact Term.eval_weakenBound env value
              (boundSubstitution previous)
      · funext sort entry
        exact Term.eval_weakenBound env value
          (freeSubstitution entry)

/-- 顶部 free 实例化的拉回环境就是压入见证值。 -/
@[simp] theorem pullback_instantiateTop
    {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (replacement : Term σ bound free sort) :
    env.pullback (Substitution.instantiateTop replacement) =
      env.pushBound (replacement.eval env) := by
  rw [Env.mk.injEq]
  constructor
  · funext target entry
    cases entry with
    | here =>
        rfl
    | there previous =>
        rfl
  · rfl

/-- fresh 变量抽象为 binder 后的拉回环境恢复原 fresh 环境。 -/
@[simp] theorem pullback_abstractFreeTop
    {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier sort) :
    (env.pushBound value).pullback
        (Substitution.abstractFreeTop :
          Substitution σ bound (sort :: free)
            (sort :: bound) free) =
      env.pushFree value := by
  rw [Env.mk.injEq]
  constructor
  · funext target entry
    rfl
  · funext target entry
    cases entry with
    | here =>
        rfl
    | there previous =>
        rfl

end Env

namespace Formula

/-- 公式替换后的满足关系等价于在拉回环境中满足原公式。 -/
theorem satisfies_substitute {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {sourceBound sourceFree targetBound targetFree : SortContext σ}
    (env : Env M targetBound targetFree)
    (substitution :
      Substitution σ sourceBound sourceFree targetBound targetFree)
    (formula : Formula σ sourceBound sourceFree) :
    satisfies env (formula.substitute substitution) ↔
      satisfies (env.pullback substitution) formula := by
  induction formula generalizing targetBound targetFree with
  | falsum =>
      cases substitution <;> rfl
  | truth =>
      cases substitution <;> rfl
  | rel relation arguments =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change M.relInterp relation
              ((arguments.substitute τ).eval env) ↔
            M.relInterp relation
              (arguments.eval (env.pullback τ))
          rw [Arguments.eval_substitute]
  | equal left right =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change
            (left.substitute τ).eval env =
                (right.substitute τ).eval env ↔
              left.eval (env.pullback τ) =
                right.eval (env.pullback τ)
          rw [Term.eval_substitute, Term.eval_substitute]
  | neg body ih =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change (¬ satisfies env (body.substitute τ)) ↔
            ¬ satisfies (env.pullback τ) body
          exact not_congr (ih env τ)
  | conj left right ihLeft ihRight =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change
            (satisfies env (left.substitute τ) ∧
              satisfies env (right.substitute τ)) ↔
            (satisfies (env.pullback τ) left ∧
              satisfies (env.pullback τ) right)
          exact and_congr (ihLeft env τ) (ihRight env τ)
  | disj left right ihLeft ihRight =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change
            (satisfies env (left.substitute τ) ∨
              satisfies env (right.substitute τ)) ↔
            (satisfies (env.pullback τ) left ∨
              satisfies (env.pullback τ) right)
          exact or_congr (ihLeft env τ) (ihRight env τ)
  | imp left right ihLeft ihRight =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change
            (satisfies env (left.substitute τ) →
              satisfies env (right.substitute τ)) ↔
            (satisfies (env.pullback τ) left →
              satisfies (env.pullback τ) right)
          exact imp_congr (ihLeft env τ) (ihRight env τ)
  | iff left right ihLeft ihRight =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change
            (satisfies env (left.substitute τ) ↔
              satisfies env (right.substitute τ)) ↔
            (satisfies (env.pullback τ) left ↔
              satisfies (env.pullback τ) right)
          exact iff_congr (ihLeft env τ) (ihRight env τ)
  | forallE sort body ih =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change
            (∀ value, satisfies (env.pushBound value)
              (body.substitute (τ.liftBound sort))) ↔
            ∀ value,
              satisfies ((env.pullback τ).pushBound value) body
          constructor
          · intro hFormula value
            have hBody :=
              (ih (env.pushBound value)
                (τ.liftBound sort)).mp (hFormula value)
            simpa [Env.pullback_liftBound] using hBody
          · intro hFormula value
            have hBody : satisfies
                ((env.pullback
                  τ).pushBound value)
                body :=
              hFormula value
            have hPulled : satisfies
                ((env.pushBound value).pullback
                  (τ.liftBound sort)) body := by
              simpa [Env.pullback_liftBound] using hBody
            exact
              (ih (env.pushBound value)
                (τ.liftBound sort)).mpr hPulled
  | existsE sort body ih =>
      cases substitution with
      | id =>
          rfl
      | map boundSubstitution freeSubstitution =>
          let τ := Substitution.map boundSubstitution freeSubstitution
          change
            (∃ value, satisfies (env.pushBound value)
              (body.substitute (τ.liftBound sort))) ↔
            ∃ value,
              satisfies ((env.pullback τ).pushBound value) body
          constructor
          · rintro ⟨value, hBody⟩
            refine ⟨value, ?_⟩
            have hPulled :=
              (ih (env.pushBound value)
                (τ.liftBound sort)).mp hBody
            simpa [Env.pullback_liftBound] using hPulled
          · rintro ⟨value, hBody⟩
            refine ⟨value, ?_⟩
            have hPulled : satisfies
                ((env.pushBound value).pullback
                  (τ.liftBound sort)) body := by
              simpa [Env.pullback_liftBound] using hBody
            exact
              (ih (env.pushBound value)
                (τ.liftBound sort)).mpr hPulled

/-- free 替换语义是统一替换语义的直接特例。 -/
theorem satisfies_substituteFree {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound sourceFree targetFree : SortContext σ}
    (env : Env M bound targetFree)
    (substitution :
      VariableSubstitution σ sourceFree bound targetFree)
    (formula : Formula σ bound sourceFree) :
    satisfies env (formula.substituteFree substitution) ↔
      satisfies (env.pullback (Substitution.free_map substitution)) formula := by
  simpa [Formula.substituteFree] using
    satisfies_substitute env (Substitution.free_map substitution) formula

/-- binder 顶部实例化的语义等于把见证值压入 bound 环境。 -/
theorem satisfies_instantiateTop {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (replacement : Term σ bound free sort)
    (body : Formula σ (sort :: bound) free) :
    satisfies env (body.instantiateTop replacement) ↔
      satisfies (env.pushBound (replacement.eval env)) body := by
  simpa [Formula.instantiateTop] using
    satisfies_substitute env
      (Substitution.instantiateTop replacement) body

/-- fresh 变量抽象为 binder 后保持满足关系。 -/
theorem satisfies_abstractFreeTop {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (value : M.Carrier sort)
    (body : Formula σ bound (sort :: free)) :
    satisfies (env.pushBound value) body.abstractFreeTop ↔
      satisfies (env.pushFree value) body := by
  simpa [Formula.abstractFreeTop] using
    satisfies_substitute (env.pushBound value)
      (Substitution.abstractFreeTop :
        Substitution σ bound (sort :: free) (sort :: bound) free) body

/-- 全称量化 fresh 顶部变量的直接语义。 -/
theorem satisfies_forallFreeTop {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (body : Formula σ bound (sort :: free)) :
    satisfies env (body.forallFreeTop sort) ↔
      ∀ value, satisfies (env.pushFree value) body := by
  simp [Formula.forallFreeTop, satisfies, satisfies_abstractFreeTop]

/-- 存在量化 fresh 顶部变量的直接语义。 -/
theorem satisfies_existsFreeTop {σ : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} σ}
    {bound free : SortContext σ} {sort : σ.SortSymbol}
    (env : Env M bound free) (body : Formula σ bound (sort :: free)) :
    satisfies env (body.existsFreeTop sort) ↔
      ∃ value, satisfies (env.pushFree value) body := by
  simp [Formula.existsFreeTop, satisfies, satisfies_abstractFreeTop]

end Formula
end FirstOrder
end Logic
end YesMetaZFC
