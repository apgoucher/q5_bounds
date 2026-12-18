import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeCases

/-! # Opening a link without changing the chosen operand

The direct cases expose the comparison with register 8. In the nested
cases the pair witnesses provide the values for registers 9 and 10.
The tag-31 branch always compares the right component with the child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf K ap extra get pad bind carry fit room)
open MP.Witness (link linkSmall)
open MP.Witness.Reach (same)
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem nativeEdge (E : Order.EqEnv Γ) (h : Pf Γ (Native.edge k v y) 0)
    (size : price Q + 64 ≤ Strong.K)
    (direct : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      (Pf Δ (Native.tag (f k) 29) 0 ∨ Pf Δ (Native.tag (f k) 30) 0) →
      Pf Δ (.eq (f v) (f y)) 0 → Pf Δ (rename f Q) d)
    (nested : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a b, Pf Δ (number a) 0 → Pf Δ (number b) 0 → Pf Δ (Native.pair (f v) a b) 0 →
      ((Pf Δ (Native.tag (f k) 28) 0 ∧ (Pf Δ (.eq a (f y)) 0 ∨ Pf Δ (.eq b (f y)) 0)) ∨
        (Pf Δ (Native.tag (f k) 31) 0 ∧ Pf Δ (.eq b (f y)) 0)) → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+3000) := by
  have small := Native.edgeSize k v y
  rw [Native.edgeEq] at h small
  obtain ⟨s,t⟩ := Native.orSize small
  refine pad (Native.casesAt (d:=d+436) h small size ?_ ?_) (by omega)
  · let P := Native.simple k v y
    let f := Force.addContext Γ P
    refine pad (Native.unpackSimple (d:=d) (E.push P) (get List.mem_cons_self) s size ?_) (by omega)
    intro Δ g tag eq
    have b := direct (Force.comp f g) tag eq
    change Pf Δ (rename id Q) d at b
    rwa [renameId] at b
  · let P := Native.fork k v y
    let f := Force.addContext Γ P
    have t' := Native.inside t
    have t'' := Native.inside t'
    refine Native.take (d:=d+340) (get List.mem_cons_self) t size ?_
    intro Δ g na q
    refine Native.take (d:=d+244) q t' (Native.lifted size) ?_
    intro Θ j nb r
    refine Native.fields (d:=d+196) r t'' ?_
    intro Λ u pair sides
    let e := Force.comp f (Force.comp g (Force.comp j u))
    refine Native.unpackSide (d:=d) (E.map e) sides (Native.andSize t'').2
      (Native.lifted (Native.lifted size)) ?_
    intro Ω w chosen
    have a := carry (Force.comp j (Force.comp u w)) na
    have b := carry (Force.comp u w) nb
    have p := carry w pair
    rw [Line.rename_number] at a b
    rw [renameId] at p
    rw [Line.rename_comp]
    have r' := nested (Force.comp e w) 1 0 a b p chosen
    exact r'

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
