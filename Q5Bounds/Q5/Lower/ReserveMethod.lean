import Q5Bounds.Q5.Lower.ReserveLaws
import Q5Bounds.Q5.Lower.ReserveNested

/-! # Invoking the two membership methods of a nested declaration -/

namespace Q5Bounds.Q5.Lower

open LaverWA0 MoveLive
open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

open FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Tuple Within rename env)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveLiveNest (IsSmallAt nested guardAt)
open MoveReserve (through)

variable {A : BinaryFamily} {m V d R r : Nat} {s : Base m V}
  {E : Evidence m V} {Q : Obj m → Obj m → Prop}
  {p : Position m} {F : Ctx} {D : Desc F} {σ : Tuple m F}
  {owner x : Obj m} {body next : Op} {xs : List Cell}

/-- Issue the nested name and give the continuation its two guarded
methods for every future argument and every route of the retained rows. -/
theorem NestPlan.invokeMethods (D : Desc F) (σ : Tuple m F)
    (plan : NestPlan A d (formulaRank D) p s) (wide : formulaRank D + 5 ≤ V)
    (hit : guardAt V owner = some p) (mark : IsSmallAt V x owner)
    (caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j))
    (run : ∀ (w : Base m V) (fs : List Nat) (y : Obj m),
      Reserve A d w → Rows A fs s w V →
      IsSmallAt V (rename A fs x) y → IsSmallAt V y (rename A fs owner) →
      Within (w.coords 0) y →
      (∀ gs (t : Base m V), Rows A gs w t V → ∀ z : Obj m, Within (t.coords 0) z →
        Methods A Q t z (rename A gs y)
          (payload D ((env A m F).act gs ((env A m F).act fs σ)) z)) →
      Checked A Q E w next xs) :
    Checked A Q E s (.declare next) xs := by
  obtain ⟨w,a,fs,funded,drop,rows,key,lo,hi,good,agree⟩ := plan.invoke D σ hit mark caps
  refine Checked.advance drop (run w fs _ funded rows lo hi good ?_)
  intro gs t move z live
  have atSite : Within (t.coords 0) (rename A gs (nested p s.coords D σ)) :=
    move.live (X := MoveEntryOwner.obj A m) (x := nested p s.coords D σ) good
  rw [MoveLiveNest.rename_nested] at atSite ⊢
  have valid := key.keep move
  have eq := (congrArg (fun τ : Tuple m F => @MoveEntryPort.Space.act A m (env A m F) gs τ)
    agree).trans (MoveLiveNest.env_rebase A gs a σ).symm
  exact Eq.mpr (congrArg (fun τ : Tuple m F => Methods A Q t z
    (nested (through A gs p) (MoveEntryDecoder.moved A gs s.coords) D
      ((env A m F).act gs σ)) (payload D τ z)) eq)
    (methods Q wide valid atSite live)

end Q5Bounds.Q5.Lower
