-- Adapted for Q5Bounds from YesMetaZFC. See Foundation/NOTICE.
import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Substitution.Basic

/-!
# 结构化自由变量新鲜性

新鲜变量不再通过扫描自然数编号获得。给 free 上下文头部加入一个排序后：

* `Term.newestFree` 是新引入的规范变量；
* 旧项与旧公式通过 `weakenFree` 嵌入扩展上下文。

因此本层没有支持上界、最大编号或“选择足够大编号”的证明。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder

universe u v w

namespace FreshVariable

/-- 在 free 上下文头部引入的规范新变量。 -/
def newest {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol) :
    OpenTerm σ (sort :: free) sort :=
  Term.newestFree sort

end FreshVariable

namespace Formula

/-! ## 最外层 binder 的规范打开 -/

/--
把闭合于最外层 binder 的公式体直接打开为 free 上下文顶部的规范新变量。该实现把
bound 实例化与旧 free 变量嵌入合并为一次公式遍历。
-/
def openBoundTop {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    OpenFormula σ (sort :: free) :=
  body.substituteMapped
    (VariableSubstitution.instantiateTop
      (FreshVariable.newest (σ := σ) (free := free) sort))
      (VariableSubstitution.of_renaming (σ := σ) (bound := [])
      (VariableRenaming.weaken sort))

/-- 规范打开后的顶部 free 变量重新抽象时严格恢复原量词体。 -/
@[simp] theorem abstractFreeTop_openBoundTop
    {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    (body.openBoundTop sort).abstractFreeTop = body := by
  change
    (body.substituteMapped
      (VariableSubstitution.instantiateTop
        (FreshVariable.newest (σ := σ) (free := free) sort))
      (VariableSubstitution.of_renaming (σ := σ) (bound := [])
        (VariableRenaming.weaken sort))).substituteMapped
          (VariableSubstitution.abstractBound (σ := σ) sort)
          (VariableSubstitution.abstractFreeTop (σ := σ)) = body
  rw [Formula.substituteMapped_comp]
  have hBound :
      (fun {resultSort} (entry : Variable [sort] resultSort) =>
        (VariableSubstitution.instantiateTop
          (FreshVariable.newest (σ := σ) (free := free) sort)
          entry).substituteMapped
            (VariableSubstitution.abstractBound (σ := σ) sort)
            (VariableSubstitution.abstractFreeTop (σ := σ))) =
        (VariableSubstitution.boundId :
          VariableSubstitution σ [sort] [sort] free) := by
    funext resultSort entry
    cases entry with
    | here => rfl
    | there previous => exact nomatch previous
  have hFree :
      (fun {resultSort} (entry : Variable free resultSort) =>
        (VariableSubstitution.of_renaming (σ := σ) (bound := [])
          (VariableRenaming.weaken sort) entry).substituteMapped
            (VariableSubstitution.abstractBound (σ := σ) sort)
            (VariableSubstitution.abstractFreeTop (σ := σ))) =
        (VariableSubstitution.freeId :
          VariableSubstitution σ free [sort] free) := by
    funext resultSort entry
    cases entry <;> rfl
  calc
    body.substituteMapped
        (fun entry =>
          (VariableSubstitution.instantiateTop
            (FreshVariable.newest (σ := σ) (free := free) sort)
            entry).substituteMapped
              (VariableSubstitution.abstractBound (σ := σ) sort)
              (VariableSubstitution.abstractFreeTop (σ := σ)))
        (fun entry =>
          (VariableSubstitution.of_renaming (σ := σ) (bound := [])
            (VariableRenaming.weaken sort) entry).substituteMapped
              (VariableSubstitution.abstractBound (σ := σ) sort)
              (VariableSubstitution.abstractFreeTop (σ := σ))) =
      body.substituteMapped VariableSubstitution.boundId
        VariableSubstitution.freeId := by
      rw [hBound, hFree]
    _ = body := Formula.substituteMapped_id body

/-- 规范打开后重新全称封闭，严格恢复原全称式。 -/
@[simp] theorem forallFreeTop_openBoundTop
    {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    (body.openBoundTop sort).forallFreeTop sort =
      (.forallE sort body : OpenFormula σ free) := by
  simp [Formula.forallFreeTop]

/-- 规范打开后重新存在封闭，严格恢复原存在式。 -/
@[simp] theorem existsFreeTop_openBoundTop
    {σ : Signature.{u, v, w}}
    {free : SortContext σ} (sort : σ.SortSymbol)
    (body : Formula σ [sort] free) :
    (body.openBoundTop sort).existsFreeTop sort =
      (.existsE sort body : OpenFormula σ free) := by
  simp [Formula.existsFreeTop]

end Formula
end FirstOrder
end Logic
end YesMetaZFC
